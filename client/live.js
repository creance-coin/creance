// A whole life on the Base Sepolia test network: a shop, an agent and a keeper, paying for real.
import express from "express";
import { paymentMiddleware, x402ResourceServer } from "@x402/express";
import { ExactEvmScheme as Selling } from "@x402/evm/exact/server";
import { ExactEvmScheme as Buying } from "@x402/evm/exact/client";
import { HTTPFacilitatorClient } from "@x402/core/server";
import { x402Client, wrapFetchWithPayment, decodePaymentResponseHeader } from "@x402/fetch";
import { createPublicClient, createWalletClient, http, parseAbi, parseSignature } from "viem";
import { baseSepolia } from "viem/chains";
import { privateKeyToAccount } from "viem/accounts";
import { PurseScheme } from "./purse.js";

const COIN = "0xc4eA4a30AF09D42037aDAbdF4d64143C6eB70643";
const PURSES = "0xc4EAdc7690753b91568690A3669E3e4787c1c05D";
const USDC = "0x036CbD53842c5426634e7929541eC2318f3dCF7e";
const network = "eip155:84532";
const [keeper, agent, shop] = ["KEEPER", "AGENT", "SHOP"].map((w) => privateKeyToAccount(process.env[`${w}_KEY`]));
const transport = http("https://sepolia.base.org");
const chain = createPublicClient({ chain: baseSepolia, transport, pollingInterval: 1000 });
const wallet = createWalletClient({ chain: baseSepolia, transport, account: keeper });
const abi = parseAbi([
  "function open(address dollar, address agent, uint32 payments, uint192 most, bytes32 salt) returns (address)",
  "function line(uint32 payments, uint192 most)",
  "function line(address agent, uint256 perDay) returns (bool)",
  "function recall(address)",
  "function transfer(address to, uint256 value) returns (bool)",
  "function balanceOf(address) view returns (uint256)",
  "function tie(address agent, uint256 perDay, uint8 v, bytes32 r, bytes32 s) returns (bool)",
  "function depositTo(address account) payable returns (bool)",
  "function lineOf(address agent) view returns (address keeper, uint256 perDay, uint256 day, uint256 spent, uint256 turn)",
]);
// The purse holds its own limits, so the client's are off. The coin isn't one x402 knows, so it's named.
const purseClient = (purse) =>
  x402Client.fromConfig({
    schemes: [{ network, client: new PurseScheme({ purse, agent, client: chain }) }],
    spendControls: false,
  });
// An agent that ignores the line and signs whatever it's asked to. `from` is the first number it tries.
const cheat = (purse, from) =>
  x402Client.fromConfig({
    schemes: [
      {
        network,
        client: new PurseScheme({
          purse,
          agent,
          client: {
            readContract: async ({ functionName, args }) =>
              ({
                dollar: () => USDC,
                payments: () => 1000,
                most: () => 2n ** 30n,
                authorizationState: () => (BigInt(args[1]) & 0xffffffffn) < from,
              })[functionName](),
          },
        }),
      },
    ],
    spendControls: false,
  });
const coinClient = () =>
  x402Client.fromConfig({
    schemes: [{ network, client: new Buying(agent) }],
    spendControls: { allowedAssets: [{ network, asset: COIN }] },
  });
const say = (what, ...rest) => console.log(what.padEnd(34), ...rest);
async function send(what, address, functionName, args, value) {
  const { request, result } = await chain.simulateContract({ account: keeper, address, abi, functionName, args, value });
  const hash = await wallet.writeContract(request);
  const { status } = await chain.waitForTransactionReceipt({ hash });
  say(what, status, hash);
  await new Promise((r) => setTimeout(r, 2500));
  return result;
}
const balance = (token, who) => chain.readContract({ address: token, abi, functionName: "balanceOf", args: [who] });

const app = express();
const offer = (price) => ({ accepts: [{ scheme: "exact", price, network, payTo: shop.address }] });
app.use(
  paymentMiddleware(
    {
      "GET /dollars": offer("$0.05"),
      "GET /dear": offer("$0.50"),
      "GET /crea": offer({ asset: COIN, amount: "200000000000000", extra: { name: "Creance", version: "1" } }),
    },
    new x402ResourceServer(new HTTPFacilitatorClient({ url: "https://x402.org/facilitator" })).register(network, new Selling()),
  ),
);
app.get("/:what", (req, res) => res.json({ sold: req.params.what }));
const server = app.listen(4021);
await new Promise((r) => setTimeout(r, 1500));

async function buy(client, what) {
  try {
    const res = await wrapFetchWithPayment(fetch, client)(`http://localhost:4021/${what}`);
    const h = res.headers.get("PAYMENT-RESPONSE");
    const paid = h && decodePaymentResponseHeader(h);
    say(`buy ${what}`, res.status, paid?.transaction || paid?.errorReason || (await res.text()).slice(0, 200));
    const bill = res.headers.get("PAYMENT-REQUIRED");
    if (!res.ok && bill) say("  because", JSON.parse(atob(bill)).error);
  } catch (e) {
    say(`buy ${what}`, "refused:", e.message);
  }
  await new Promise((r) => setTimeout(r, 2500));
}

const part = process.argv[2];
if (part !== "crea") {
  const salt = `0x${Date.now().toString(16).padStart(64, "0")}`;
  const purse = await send("keeper opens a purse", PURSES, "open", [USDC, agent.address, 3, 100_000n, salt]);
  say("purse", purse);
  await send("keeper puts in 1 USDC", USDC, "transfer", [purse, 1_000_000n]);
  const client = purseClient(purse);
  await buy(cheat(purse, 0n), "dear");
  await buy(cheat(purse, 3n), "dollars");
  await buy(client, "dollars");
  await buy(client, "dear");
  await buy(purseClient(purse), "dollars");
  await buy(client, "dollars");
  await buy(client, "dollars");
  say("left in the purse", await balance(USDC, purse));
  await send("keeper recalls", purse, "recall", [USDC]);
  say("left in the purse", await balance(USDC, purse));
  await send("keeper sends 0.10 by mistake", USDC, "transfer", [purse, 100_000n]);
  await buy(purseClient(purse), "dollars");
  await send("keeper takes it back", purse, "recall", [USDC]);
}
if (part !== "dollars") {
  const [k] = await chain.readContract({ address: COIN, abi, functionName: "lineOf", args: [agent.address] });
  if (BigInt(k) === 0n) {
    const { r, s, yParity } = parseSignature(
      await agent.signTypedData({
        domain: { name: "Creance", version: "1", chainId: 84532, verifyingContract: COIN },
        types: { Tie: [{ name: "agent", type: "address" }, { name: "keeper", type: "address" }] },
        primaryType: "Tie",
        message: { agent: agent.address, keeper: keeper.address },
      }),
    );
    await send("keeper ties the agent", COIN, "tie", [agent.address, 500_000_000_000_000n, 27 + yParity, r, s]);
  } else await send("keeper sets the line", COIN, "line", [agent.address, 500_000_000_000_000n]);
  await send("keeper deposits for the agent", COIN, "depositTo", [agent.address], 1_000_000_000_000_000n);
  const client = coinClient();
  await buy(client, "crea");
  await buy(client, "crea");
  await buy(client, "crea");
  say("agent holds", await balance(COIN, agent.address));
  await send("keeper recalls", COIN, "recall", [agent.address]);
  say("agent holds", await balance(COIN, agent.address));
  say("coins and ether", await chain.getBalance({ address: COIN }));
}
server.close();
process.exit(0);
