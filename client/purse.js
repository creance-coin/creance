import { encodeAbiParameters, isAddressEqual, parseAbi, parseSignature, toHex } from "viem";

const purseAbi = parseAbi([
  "function dollar() view returns (address)",
  "function payments() view returns (uint32)",
  "function most() view returns (uint192)",
]);
const dollarAbi = parseAbi([
  "function authorizationState(address authorizer, bytes32 nonce) view returns (bool)",
]);
const types = {
  TransferWithAuthorization: [
    { name: "from", type: "address" },
    { name: "to", type: "address" },
    { name: "value", type: "uint256" },
    { name: "validAfter", type: "uint256" },
    { name: "validBefore", type: "uint256" },
    { name: "nonce", type: "bytes32" },
  ],
};
const payment = [
  {
    type: "tuple",
    components: [
      { name: "to", type: "address" },
      { name: "value", type: "uint256" },
      { name: "validAfter", type: "uint256" },
      { name: "validBefore", type: "uint256" },
      { name: "nonce", type: "bytes32" },
      { name: "v", type: "uint8" },
      { name: "r", type: "bytes32" },
      { name: "s", type: "bytes32" },
    ],
  },
];

const nonceOf = (day, i) => toHex((day << 32n) | i, { size: 32 });

/**
 * Pays x402 bills out of a purse. Register it with an x402 client where the
 * usual "exact" scheme would go.
 */
export class PurseScheme {
  scheme = "exact";
  #day = 0n;
  /** Today's numbers that are used or signed for, and when each signature runs out. */
  #taken = new Map();

  /**
   * @param {object} options
   * @param {`0x${string}`} options.purse the purse's address
   * @param {import("viem").LocalAccount} options.agent the agent's key
   * @param {import("viem").PublicClient} options.client a connection to the purse's chain
   * @param {Function} [options.beforeSign] reserve this order durably or throw before signing
   */
  constructor({ purse, agent, client, beforeSign }) {
    Object.assign(this, { purse, agent, client, beforeSign });
  }

  /** The lowest number still free today, once we know the purse will make the payment. */
  async #number(dollar, value, until) {
    const now = Math.floor(Date.now() / 1000);
    const day = BigInt(Math.floor(now / 86_400));
    if (this.#day !== day) {
      this.#day = day;
      this.#taken = new Map();
    }
    const taken = this.#taken;
    const purse = { address: this.purse, abi: purseAbi };
    const [holds, payments, most] = await Promise.all([
      this.client.readContract({ ...purse, functionName: "dollar" }),
      this.client.readContract({ ...purse, functionName: "payments" }),
      this.client.readContract({ ...purse, functionName: "most" }),
    ]);
    if (!isAddressEqual(holds, dollar)) throw new Error("The bill is in a token this purse doesn't hold.");
    if (value > most) throw new Error(`The bill is ${value} and the purse pays at most ${most}.`);
    const used = (i) =>
      this.client.readContract({
        address: dollar,
        abi: dollarAbi,
        functionName: "authorizationState",
        args: [this.purse, nonceOf(day, BigInt(i))],
      });
    const free = (i) => !(taken.get(i) > now);
    for (let from = 0; from < payments; from += 20) {
      const some = Array.from({ length: Math.min(20, payments - from) }, (_, k) => from + k).filter(free);
      const spent = await Promise.all(some.map(used));
      some.forEach((i, k) => spent[k] && taken.set(i, Infinity));
      // Another payment may have signed for one of these while we were looking.
      const next = some.find(free);
      if (next === undefined) continue;
      // A signature that nobody uses frees its number again a minute after it runs out.
      taken.set(next, until + 60);
      return nonceOf(day, BigInt(next));
    }
    throw new Error("The purse has no payments left today.");
  }

  async createPaymentPayload(x402Version, bill) {
    const { name, version, assetTransferMethod = "eip3009" } = bill.extra ?? {};
    if (assetTransferMethod !== "eip3009") throw new Error("A purse pays by signed transfer only.");
    if (this.client.chain && bill.network !== `eip155:${this.client.chain.id}`) throw new Error("Wrong payment network.");
    if (!Number.isSafeInteger(bill.maxTimeoutSeconds) || bill.maxTimeoutSeconds <= 0) throw new Error("Invalid timeout.");
    const value = BigInt(bill.amount);
    if (value <= 0n) throw new Error("Invalid amount.");
    const until = Math.floor(Date.now() / 1000) + bill.maxTimeoutSeconds;
    const { asset, payTo, network } = bill;
    const nonce = await this.#number(asset, value, until);
    const authorization = {
      from: this.purse,
      to: payTo,
      value,
      validAfter: 0n,
      validBefore: BigInt(until),
      nonce,
    };
    // Give the application a copy, never a signature or the mutable signing payload.
    await this.beforeSign?.({ network, asset, from: this.purse, to: payTo, value: String(value), nonce, validBefore: String(until) });
    const { r, s, yParity } = parseSignature(
      await this.agent.signTypedData({
        domain: {
          name,
          version,
          chainId: Number(network.split(":")[1]),
          verifyingContract: asset,
        },
        types,
        primaryType: "TransferWithAuthorization",
        message: authorization,
      }),
    );
    return {
      x402Version,
      payload: {
        signature: encodeAbiParameters(payment, [{ ...authorization, v: 27 + yParity, r, s }]),
        authorization: {
          ...authorization,
          value: String(value),
          validAfter: "0",
          validBefore: String(authorization.validBefore),
        },
      },
    };
  }
}

export { CREA, creaBudget, paymentStatus } from "./check.js";
