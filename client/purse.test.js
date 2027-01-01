import test from "node:test";
import assert from "node:assert/strict";
import { decodeAbiParameters, hashTypedData, recoverAddress } from "viem";
import { generatePrivateKey, privateKeyToAccount } from "viem/accounts";
import { PurseScheme } from "./purse.js";

const purse = "0x74c1B5389DADDcA808346E141979c4a03BD4910B";
const dollar = "0x036CbD53842c5426634e7929541eC2318f3dCF7e";
const shop = "0x1A56f39401128717Ae819E35c0Fc52c0295Ed83d";
const agent = privateKeyToAccount(generatePrivateKey());
const bill = (more) => ({
  network: "eip155:84532",
  asset: dollar,
  amount: "50000",
  payTo: shop,
  maxTimeoutSeconds: 60,
  extra: { name: "USDC", version: "2" },
  ...more,
});
/** A chain with one purse on it. `used` holds the numbers USDC has taken today. */
const setUp = ({ payments = 3, most = 100_000n, used = new Set() } = {}) => {
  const client = {
    readContract: async ({ functionName, args }) =>
      ({
        dollar: () => dollar,
        payments: () => payments,
        most: () => most,
        authorizationState: () => used.has(Number(BigInt(args[1]) & 0xffffffffn)),
      })[functionName](),
  };
  const scheme = new PurseScheme({ purse, agent, client });
  return async (more) => {
    const { payload } = await scheme.createPaymentPayload(2, bill(more));
    return { ...payload, number: Number(BigInt(payload.authorization.nonce) & 0xffffffffn) };
  };
};

test("payments made at once get numbers of their own", async () => {
  const pay = setUp({ payments: 50 });
  const numbers = (await Promise.all(Array.from({ length: 50 }, () => pay()))).map((p) => p.number);
  assert.deepEqual(numbers.sort((a, b) => a - b), [...Array(50).keys()]);
  await assert.rejects(pay(), /no payments left/);
});

test("numbers used out of order are stepped over", async () => {
  const pay = setUp({ payments: 25, used: new Set([0, 2, 20, 23]) });
  const numbers = [];
  for (let i = 0; i < 21; i++) numbers.push((await pay()).number);
  assert.deepEqual(numbers.slice(0, 3), [1, 3, 4]);
  assert.equal(new Set(numbers).size, 21);
  assert.ok(!numbers.some((n) => [0, 2, 20, 23].includes(n)));
  await assert.rejects(pay(), /no payments left/);
});

test("a signature nobody used gives its number back", async (t) => {
  t.mock.timers.enable({ apis: ["Date"], now: Date.UTC(2027, 0, 1, 12) });
  const used = new Set();
  const pay = setUp({ payments: 2, used });
  assert.equal((await pay()).number, 0);
  assert.equal((await pay()).number, 1);
  await assert.rejects(pay(), /no payments left/);
  used.add(0);
  t.mock.timers.tick(121_000);
  assert.equal((await pay()).number, 1);
  t.mock.timers.tick(86_400_000);
  assert.equal((await pay()).number, 1);
});

test("bills the purse wouldn't pay are refused before signing", async () => {
  const pay = setUp();
  await assert.rejects(pay({ amount: "100001" }), /at most 100000/);
  await assert.rejects(pay({ asset: shop }), /token this purse doesn't hold/);
  await assert.rejects(pay({ extra: { assetTransferMethod: "permit2" } }), /signed transfer/);
  await assert.rejects(setUp({ payments: 0, most: 0n })(), /at most 0/);
});

test("the signature is the agent's, over the payment it carries", async () => {
  const { signature, authorization } = await setUp()();
  const uint = { type: "uint256" }, word = { type: "bytes32" };
  const [to, value, after, before, nonce, v, r, s] = decodeAbiParameters(
    [{ type: "address" }, uint, uint, uint, word, { type: "uint8" }, word, word],
    signature,
  );
  assert.deepEqual([to, String(value), String(after), String(before), nonce], [
    authorization.to, authorization.value, authorization.validAfter, authorization.validBefore, authorization.nonce,
  ]);
  const hash = hashTypedData({
    domain: { name: "USDC", version: "2", chainId: 84532, verifyingContract: dollar },
    types: {
      TransferWithAuthorization: [
        { name: "from", type: "address" }, { name: "to", type: "address" }, { name: "value", type: "uint256" },
        { name: "validAfter", type: "uint256" }, { name: "validBefore", type: "uint256" }, { name: "nonce", type: "bytes32" },
      ],
    },
    primaryType: "TransferWithAuthorization",
    message: { from: purse, to, value, validAfter: after, validBefore: before, nonce },
  });
  assert.equal(await recoverAddress({ hash, signature: { r, s, v: BigInt(v) } }), agent.address);
});

test("a durable order reservation can veto a retry before signing", async () => {
  let saved;
  let signatures = 0;
  const scheme = new PurseScheme({
    purse,
    client: {
      chain: { id: 84532 },
      readContract: async ({ functionName }) =>
        ({ dollar, most: 100000n, payments: 3, authorizationState: false })[functionName],
    },
    agent: { signTypedData: async data => { signatures++; return agent.signTypedData(data); } },
    beforeSign: async order => {
      if (saved) throw new Error("duplicate order");
      saved = JSON.parse(JSON.stringify(order));
    },
  });
  await assert.rejects(scheme.createPaymentPayload(2, bill({ network: "eip155:1" })), /network/);
  const first = await scheme.createPaymentPayload(2, bill());
  assert.equal(saved.nonce, first.payload.authorization.nonce);
  assert.equal(saved.to, shop);
  assert.equal(saved.value, "50000");
  assert.equal(saved.signature, undefined);
  await assert.rejects(scheme.createPaymentPayload(2, bill()), /duplicate order/);
  assert.equal(signatures, 1);
});
