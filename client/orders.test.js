import test from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, rmSync, statSync } from "node:fs";
import { join } from "node:path";
import { tmpdir } from "node:os";
import { encodeEventTopics, parseAbi, toHex } from "viem";
import { Orders } from "creance/orders";
import { CREA, PurseScheme } from "creance";
import { replay } from "./recovery.js";
import { USDC, paymentStatus } from "./check.js";

const from = "0x1111111111111111111111111111111111111111";
const to = "0x2222222222222222222222222222222222222222";
const word = n => toHex(n, { size: 32 });
const nonce = word(1);
const transaction = word(2);
const quote = { asset: CREA, from, to, network: "eip155:84532", value: "20" };
const order = { ...quote, nonce };
const abi = parseAbi([
  "event AuthorizationUsed(address indexed from, bytes32 indexed nonce)",
  "event Transfer(address indexed from, address indexed to, uint256 value)",
]);
const client = {
  getChainId: async () => 84532,
  getBlock: async () => ({ number: 9n }),
  readContract: async () => true,
  getTransactionReceipt: async ({ hash }) => ({
    blockNumber: 8n, status: "success", logs: [
      { address: CREA, data: "0x", topics: encodeEventTopics({ abi, eventName: "AuthorizationUsed", args: { from, nonce } }) },
      { address: CREA, data: word(hash === transaction ? 20 : 21), topics: encodeEventTopics({ abi, eventName: "Transfer", args: { from, to } }) },
    ],
  }),
};
function storage(t) {
  const dir = mkdtempSync(join(tmpdir(), "orders-"));
  const file = join(dir, "orders.db");
  const db = new Orders(file);
  t.after(() => { db.close(); rmSync(dir, { recursive: true, force: true }); });
  assert.equal(statSync(file).mode & 0o077, 0);
  return db;
}

test("only one worker submits, restart recovers a lost response", { timeout: 15000 }, async () => {
  assert.equal(await replay(client, order, transaction), "Report 17");
});

test("test USDC recovery requires the right token and exact amount", async () => {
  const usdc = { ...order, asset: USDC, value: "50000" };
  const api = {
    ...client,
    async getTransactionReceipt(args) {
      const receipt = await client.getTransactionReceipt(args);
      for (const log of receipt.logs) log.address = USDC;
      receipt.logs[1].data = word(50000);
      return receipt;
    },
  };
  assert.equal(await replay(api, usdc, transaction), "Report 17");
  const status = payment => paymentStatus(api, { ...payment, transaction });
  assert.equal(await status({ ...usdc, value: "50001" }), "mismatch");
  assert.equal(await status({ ...usdc, asset: CREA }), "mismatch");
});

test("reject changed quotes, duplicate jobs with fresh nonces and nonce reuse across jobs", t => {
  const db = storage(t);
  for (const change of [{ value: "21" }, { from: to }, { to: from }, { network: "eip155:1" }]) {
    assert.throws(() => db.reserve("a", quote, { ...order, ...change }), /quote/);
  }
  assert.throws(() => db.get("a"), /Unknown/);
  db.reserve("a", quote, order);
  assert.throws(() => db.reserve("a", quote, { ...order, nonce: word(3) }), /already reserved/);
  assert.throws(() => db.reserve("b", quote, order), /already reserved/);
});

test("RPC failure or wrong receipt leaves the job on hold, confirmed receipt is immutable", async t => {
  const db = storage(t);
  db.reserve("a", quote, order);
  await assert.rejects(db.reconcile({ getChainId: async () => { throw new Error("offline"); } }, "a"), /offline/);
  assert.equal(await db.reconcile(client, "a", word(3)), "mismatch");
  assert.equal(db.get("a").transaction, undefined);
  assert.throws(() => db.reserve("a", quote, order), /already reserved/);
  assert.equal(await db.reconcile(client, "a", transaction), "paid");
  assert.equal(await db.reconcile(client, "a", word(3)), "mismatch");
  assert.equal(db.get("a").transaction, transaction);
});

test("purse commits the order before reaching the signer and blocks the next attempt", async t => {
  const db = storage(t);
  const asset = USDC;
  const approved = { ...quote, asset };
  const scheme = new PurseScheme({
    purse: from,
    client: { readContract: async ({ functionName }) =>
      ({ dollar: asset, payments: 2, most: 50n, authorizationState: false })[functionName] },
    beforeSign: data => db.reserve("a", approved, data),
    agent: { signTypedData() { assert.equal(db.get("a").value, "20"); throw new Error("signing disabled"); } },
  });
  const bill = { asset, payTo: to, network: quote.network, amount: "20", maxTimeoutSeconds: 60 };
  await assert.rejects(scheme.createPaymentPayload(2, bill), /signing disabled/);
  await assert.rejects(scheme.createPaymentPayload(2, bill), /already reserved/);
});
