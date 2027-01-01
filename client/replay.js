// A read-only replay of the public shop demonstration. No account or wallet.
import assert from "node:assert/strict";
import { createPublicClient, http, decodeEventLog, parseAbi } from "viem";
import { baseSepolia } from "viem/chains";
import { CREA, paymentStatus } from "./check.js";

const client = createPublicClient({ chain: baseSepolia, transport: http() });
const abi = parseAbi([
  "event AuthorizationUsed(address indexed from, bytes32 indexed nonce)",
  "event Transfer(address indexed from, address indexed to, uint256 value)",
  "event LineSet(address indexed agent, address indexed keeper, uint256 limit)",
]);
async function events(hash) {
  const receipt = await client.getTransactionReceipt({ hash });
  assert.equal(receipt.status, "success");
  return receipt.logs.map(log => ({ asset: log.address, ...decodeEventLog({ abi, ...log }) }));
}
let agent;
for (const [transaction, value] of [
  ["0x3866eaa1bfa8a706741099c8314590e8a6c1f43a28ed3323858454ea4bb13045", 50000n],
  ["0xd6e7773dd5ab640635aed5896d9078e957b7ab09564c2b321c6592aca6220577", 200000000000000n],
  ["0xea06afe583d5c7bfddf37228d3ea9bd896bdae24df4d7d652585facf3130fe92", 200000000000000n],
]) {
  // Only a demo reconstructs the order from logs. In production retain it before submitting.
  const [use, transfer] = await events(transaction);
  const { from, nonce } = use.args;
  const order = { asset: use.asset, from, nonce, value, to: transfer.args.to };
  assert.equal(await paymentStatus(client, order), "consumed");
  assert.equal(await paymentStatus(client, { ...order, transaction }), "paid");
  assert.equal(await paymentStatus(client, { ...order, transaction, value: value + 1n }), "mismatch");
  console.log(transaction, "consumed → paid, incorrect amount rejected");
  agent = from;
}
const [line, returned] = await events("0x971cadb2f502256836dc5b76d7795537f3cebf8baddbe76b4793fd09b062fa67");
assert.equal(line.asset.toLowerCase(), CREA.toLowerCase());
assert.equal(returned.asset, line.asset);
assert.equal(line.args.agent, agent);
assert.equal(line.args.limit, 0n);
assert.equal(returned.args.from, agent);
assert.equal(returned.args.to, line.args.keeper);
assert.equal(returned.args.value, 600000000000000n);
console.log("Keeper stopped spending and recovered 60 test CREA.");
