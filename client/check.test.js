import test from "node:test";
import assert from "node:assert/strict";
import { zeroAddress } from "viem";
import { CREA, creaBudget, paymentStatus } from "./purse.js";
const agent = "0x1111111111111111111111111111111111111111";
const bill = { asset: CREA, from: agent, to: "0x2222222222222222222222222222222222222222", value: "20", nonce: "0x" + "01".repeat(32) };
const chain = {
  getChainId: async () => 84532,
  getBlock: async () => ({ number: 23n, timestamp: 86400n }),
  readContract: async ({ functionName, blockNumber }) => {
    assert.equal(blockNumber, 23n);
    return { lineOf: [agent, 50n, 1n, 40n, 1n], balanceOf: 35n, authorizationState: false }[functionName];
  },
};
test("respect the smaller of balance and line, including outstanding orders", async () => {
  assert.equal((await creaBudget(chain, agent, 3n)).available, 7n);
  assert.equal((await creaBudget(chain, agent, 11n)).available, 0n);
  const tomorrow = { ...chain, getBlock: async () => ({ number: 23n, timestamp: 172800n }) };
  assert.equal((await creaBudget(tomorrow, agent)).available, 35n);
  await assert.rejects(creaBudget(chain, agent, -1n), /reservation/);
  await assert.rejects(creaBudget({ ...chain, readContract: async () => [zeroAddress] }, agent), /keeper/);
});
test("missing evidence never means paid", async () => {
  assert.equal(await paymentStatus(chain, bill), "unconfirmed");
  const used = { ...chain, readContract: async () => true };
  assert.equal(await paymentStatus(used, bill), "consumed");
  const unfinalized = { ...used, getTransactionReceipt: async () => ({ blockNumber: 24n }) };
  assert.equal(await paymentStatus(unfinalized, { ...bill, transaction: bill.nonce }), "unconfirmed");
  await assert.rejects(paymentStatus(chain, { ...bill, asset: agent }), /Invalid/);
  await assert.rejects(paymentStatus({ ...chain, getChainId: async () => 8453 }, bill), /Sepolia/);
});
