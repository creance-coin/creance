import { decodeEventLog, isAddress, isAddressEqual, parseAbi, zeroAddress } from "viem";

export const CREA = "0xc4eA4a30AF09D42037aDAbdF4d64143C6eB70643";
export const USDC = "0x036CbD53842c5426634e7929541eC2318f3dCF7e";
const abi = parseAbi([
  "function balanceOf(address) view returns (uint256)",
  "function lineOf(address) view returns (address,uint256,uint256,uint256,uint256)",
  "function authorizationState(address,bytes32) view returns (bool)",
  "event AuthorizationUsed(address indexed from, bytes32 indexed nonce)",
  "event Transfer(address indexed from, address indexed to, uint256 value)",
]);
async function snapshot(client, blockTag) {
  if (await client.getChainId() !== 84532) throw new Error("Expected Base Sepolia.");
  return client.getBlock({ blockTag });
}

// Units are wei. Reserve outstanding authorizations until they settle or expire.
export async function creaBudget(client, agent, reserved = 0n) {
  if (typeof reserved !== "bigint" || reserved < 0n) throw new Error("Invalid reservation.");
  const { number, timestamp } = await snapshot(client, "latest");
  const read = (functionName) => client.readContract({
    address: CREA, abi, functionName, args: [agent], blockNumber: number,
  });
  const [balance, [keeper, limit, day, spent]] = await Promise.all([read("balanceOf"), read("lineOf")]);
  if (keeper === zeroAddress) throw new Error("Agent has no keeper.");
  const left = limit - (timestamp / 86400n > day ? 0n : spent);
  const free = (left < balance ? left : balance) - reserved;
  return { block: number, keeper, balance, left, available: free > 0n ? free : 0n };
}

// Compare against the original local order. Never infer a payment from a used nonce alone.
export function validateOrder({ asset, from, to, value, nonce, transaction }) {
  const word = /^0x[0-9a-fA-F]{64}$/;
  if (![asset, from, to].every(a => isAddress(a) && a !== zeroAddress) ||
      ![CREA, USDC].some(a => isAddressEqual(a, asset)) ||
      !word.test(nonce) || (transaction !== undefined && !word.test(transaction)) ||
      !/^[1-9][0-9]*$/.test(String(value)) || typeof value === "number") {
    throw new Error("Invalid Base Sepolia payment.");
  }
}

export async function paymentStatus(client, order) {
  validateOrder(order);
  const { asset, from, to, value, nonce, transaction } = order;
  const { number } = await snapshot(client, "finalized");
  const used = await client.readContract({
    address: asset, abi, functionName: "authorizationState", args: [from, nonce], blockNumber: number,
  });
  if (!used) return "unconfirmed";
  if (!transaction) return "consumed";
  const receipt = await client.getTransactionReceipt({ hash: transaction });
  if (receipt.blockNumber > number) return "unconfirmed";
  if (receipt.status !== "success") return "mismatch";
  const logs = receipt.logs.filter(log => isAddressEqual(log.address, asset));
  for (let i = 0; i + 1 < logs.length; i++) {
    const use = decodeEventLog({ abi, ...logs[i] });
    if (use.eventName !== "AuthorizationUsed" || !isAddressEqual(use.args.from, from) ||
        use.args.nonce.toLowerCase() !== nonce.toLowerCase()) continue;
    const move = decodeEventLog({ abi, ...logs[i + 1] });
    if (move.eventName === "Transfer" && isAddressEqual(move.args.from, from) &&
        isAddressEqual(move.args.to, to) && move.args.value === BigInt(value)) return "paid";
  }
  return "mismatch";
}
