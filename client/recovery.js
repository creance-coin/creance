// Read-only replay. The shop withholds its answer after confirming a historical payment.
import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { Worker, isMainThread, parentPort, workerData } from "node:worker_threads";
import { once } from "node:events";
import { createPublicClient, decodeEventLog, http, parseAbi } from "viem";
import { baseSepolia } from "viem/chains";
import { CREA, USDC, paymentStatus } from "./check.js";
import { Orders } from "./orders.js";

const id = "report-17";
if (!isMainThread) {
  const { file, gate, quote, order } = workerData;
  const db = new Orders(file);
  parentPort.postMessage("ready");
  Atomics.wait(gate, 0, 0);
  try {
    db.reserve(id, quote, order);
    parentPort.postMessage("submitted");
  } catch (error) {
    if (!error.message.includes("already reserved")) throw error;
    parentPort.postMessage("blocked");
  }
  // Both clients stay alive until the shop drops the connection.
  parentPort.on("message", () => { throw new Error("Unexpected response."); });
}

export async function replay(client, order, transaction, log = () => {}) {
  const dir = mkdtempSync(join(tmpdir(), "creance-"));
  const file = join(dir, "orders.db");
  const gate = new Int32Array(new SharedArrayBuffer(4));
  const { nonce, ...quote } = order;
  const workers = [1, 2].map(() => new Worker(new URL(import.meta.url), {
    workerData: { gate, file, order, quote },
  }));
  let db;
  try {
    await Promise.all(workers.map(worker => once(worker, "message")));
    const attempts = Promise.all(workers.map(worker => once(worker, "message")));
    Atomics.store(gate, 0, 1);
    Atomics.notify(gate, 0);
    assert.deepEqual((await attempts).flat().sort(), ["blocked", "submitted"]);
    log("Order report-17: one simulated submission, one duplicate blocked.");
    // Shop side only. The payment result never reaches the two workers.
    assert.equal(await paymentStatus(client, { ...order, transaction }), "paid");
    const shop = new Map([[id, { transaction, report: "Report 17" }]]);
    await Promise.all(workers.map(worker => worker.terminate()));
    log("Shop verified the payment. Both workers stopped before receiving the reply.");
    db = new Orders(file);
    assert.equal(db.get(id).transaction, undefined);
    assert.throws(() => db.reserve(id, quote, order), /already reserved/);
    assert.equal(await db.reconcile(client, id), "consumed");
    log("Restart: duplicate blocked. A used authorization alone cannot confirm payment.");
    const saved = shop.get(id);
    assert.equal(await db.reconcile(client, id, saved.transaction), "paid");
    db.close();
    db = new Orders(file);
    assert.equal(await db.reconcile(null, id), "paid");
    assert.equal(db.get(id).transaction, transaction);
    log("Original receipt matched. Reopened the database and verified the saved payment.");
    return saved.report;
  } finally {
    await Promise.all(workers.map(worker => worker.terminate()));
    db?.close();
    rmSync(dir, { recursive: true, force: true });
  }
}

if (isMainThread && process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const client = createPublicClient({ chain: baseSepolia, transport: http() });
  const usdc = process.argv.includes("--usdc");
  const hash = usdc
    ? "0x3866eaa1bfa8a706741099c8314590e8a6c1f43a28ed3323858454ea4bb13045"
    : "0xd6e7773dd5ab640635aed5896d9078e957b7ab09564c2b321c6592aca6220577";
  console.log("Base Sepolia, read only:", usdc ? "0.05 test USDC" : "20 test CREA");
  console.log(hash);
  const { logs } = await client.getTransactionReceipt({ hash });
  // Reconstruct the public fixture only. Real orders use an independently approved quote.
  const abi = parseAbi([
    "event AuthorizationUsed(address indexed from, bytes32 indexed nonce)",
    "event Transfer(address indexed from, address indexed to, uint256 value)",
  ]);
  const [use, transfer] = logs.map(log => decodeEventLog({ abi, ...log }).args);
  const order = { network: "eip155:84532", asset: usdc ? USDC : CREA, from: use.from, nonce: use.nonce,
    to: transfer.to, value: usdc ? "50000" : "200000000000000" };
  const report = await replay(client, order, hash, console.log);
  console.log("Recovered", report, "without another payment.");
}
