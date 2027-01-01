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
import { CREA, paymentStatus } from "./check.js";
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

export async function replay(client, order, transaction) {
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
    // Shop side only. The payment result never reaches the two workers.
    assert.equal(await paymentStatus(client, { ...order, transaction }), "paid");
    const shop = new Map([[id, { transaction, report: "Report 17" }]]);
    await Promise.all(workers.map(worker => worker.terminate()));
    db = new Orders(file);
    assert.equal(db.get(id).transaction, undefined);
    assert.throws(() => db.reserve(id, quote, order), /already reserved/);
    assert.equal(await db.reconcile(client, id), "consumed");
    const saved = shop.get(id);
    assert.equal(await db.reconcile(client, id, saved.transaction), "paid");
    db.close();
    db = new Orders(file);
    assert.equal(await db.reconcile(null, id), "paid");
    assert.equal(db.get(id).transaction, transaction);
    return saved.report;
  } finally {
    await Promise.all(workers.map(worker => worker.terminate()));
    db?.close();
    rmSync(dir, { recursive: true, force: true });
  }
}

if (isMainThread && process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const client = createPublicClient({ chain: baseSepolia, transport: http() });
  const hash = "0xd6e7773dd5ab640635aed5896d9078e957b7ab09564c2b321c6592aca6220577";
  const { logs } = await client.getTransactionReceipt({ hash });
  // Reconstruct the public fixture only. Real orders use an independently approved quote.
  const abi = parseAbi([
    "event AuthorizationUsed(address indexed from, bytes32 indexed nonce)",
    "event Transfer(address indexed from, address indexed to, uint256 value)",
  ]);
  const [use, transfer] = logs.map(log => decodeEventLog({ abi, ...log }).args);
  const order = { network: "eip155:84532", asset: CREA, from: use.from, nonce: use.nonce,
    to: transfer.to, value: "200000000000000" };
  const report = await replay(client, order, hash);
  console.log("Two workers, one submission in the replay. Response lost. Recovered", report);
}
