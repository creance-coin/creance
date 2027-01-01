// Node only. All cooperating workers must open the same local file.
import { DatabaseSync } from "node:sqlite";
import { closeSync, openSync, constants } from "node:fs";
import { isAbsolute } from "node:path";
import { isAddressEqual } from "viem";
import { paymentStatus, validateOrder } from "./check.js";

export class Orders {
  #db;

  constructor(file) {
    if (!isAbsolute(file)) throw new Error("Use an absolute database path in a private directory.");
    closeSync(openSync(file, constants.O_CREAT | constants.O_RDWR | constants.O_NOFOLLOW, 0o600));
    this.#db = new DatabaseSync(file);
    this.#db.exec(`
      PRAGMA busy_timeout = 5000;
      PRAGMA synchronous = FULL;
      CREATE TABLE IF NOT EXISTS orders (
        id TEXT PRIMARY KEY NOT NULL,
        asset TEXT NOT NULL, payer TEXT NOT NULL, payee TEXT NOT NULL,
        amount TEXT NOT NULL, nonce TEXT NOT NULL, receipt TEXT,
        UNIQUE(asset, payer, nonce)
      ) STRICT;
    `);
  }

  // Commit before the wallet signs. A second process can never win the same job.
  reserve(id, quote, order) {
    if (typeof id !== "string" || !id.trim()) throw new Error("Missing job ID.");
    validateOrder(order);
    const { network, asset, from, to, value, nonce } = order;
    if (network !== "eip155:84532" || quote.network !== network ||
        !["string", "bigint"].includes(typeof quote.value) || String(quote.value) !== String(value) ||
        !isAddressEqual(asset, quote.asset) || !isAddressEqual(from, quote.from) || !isAddressEqual(to, quote.to)) {
      throw new Error("Payment differs from the approved quote.");
    }
    const result = this.#db.prepare(`
      INSERT INTO orders (id, asset, payer, payee, amount, nonce)
      VALUES (?, ?, ?, ?, ?, ?) ON CONFLICT DO NOTHING
    `).run(id, asset.toLowerCase(), from.toLowerCase(), to.toLowerCase(), String(value), nonce.toLowerCase());
    if (!result.changes) throw new Error("Job or authorization already reserved.");
  }

  get(id) {
    const row = this.#db.prepare("SELECT * FROM orders WHERE id = ?").get(id);
    if (!row) throw new Error("Unknown job.");
    return { network: "eip155:84532", asset: row.asset, from: row.payer, to: row.payee,
      value: row.amount, nonce: row.nonce, transaction: row.receipt ?? undefined };
  }

  async reconcile(client, id, transaction) {
    const order = this.get(id);
    if (order.transaction) {
      if (transaction !== undefined && transaction.toLowerCase() !== order.transaction) return "mismatch";
      return "paid";
    }
    const status = await paymentStatus(client, { ...order, transaction });
    if (status !== "paid") return status;
    const hash = transaction.toLowerCase();
    this.#db.prepare("UPDATE orders SET receipt = ? WHERE id = ? AND receipt IS NULL").run(hash, id);
    return this.get(id).transaction === hash ? "paid" : "mismatch";
  }

  close() {
    this.#db.close();
  }
}
