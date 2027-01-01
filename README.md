# Creance

Creance lets an AI agent pay for things with money you can take back. You choose how much it can pay out in a day, and a contract on the chain refuses anything past that, even if someone steals the agent's key.

There are two ways to hold the money:

- **A purse** holds USDC. You set how many payments the agent can make in a day and the most each can be.
- **The coin, CREA,** holds ether. Put ether in and get coins. Hand them back and get the same ether out. You set the most an agent can pay out in a day.

Creance isn't an investment. Each coin is worth the ether behind it, and nobody should expect it to go up in value.

**It runs on a test network only, with test money. No outside auditor has reviewed it.** The coin's code has a machine-checked proof that every coin has its ether and that an agent's limit holds. The purse has tests and no proof. [What each one covers](#what-has-been-checked).

You can open a purse at [creance-coin.github.io](https://creance-coin.github.io/keeper.html).

## See it work

On December 31, 2026 an agent with a purse went shopping on Base Sepolia. The shop was set up for this test with the standard packages of [x402](https://github.com/x402-foundation/x402), a common way for web servers to bill agents. [`client/live.js`](client/live.js) ran it all, cheating included.

| What happened | Amount | Outcome |
| --- | ---: | --- |
| A purse opens: three payments a day, 10 cents at most | | [Opened](https://sepolia.basescan.org/tx/0x2b59748deecc4394dd629a497dd13ae671c6a129e84570d43690222dc6c979d3) |
| Money goes in | $1.00 | [Received](https://sepolia.basescan.org/tx/0xa33eab33000baa2ba7200c5398cb9e628ff0d1d16f322c4b1c36647b90148296) |
| The agent signs a payment that's too big | $0.50 | Refused |
| The agent signs payment number four | $0.05 | Refused |
| The agent pays the shop, three times | $0.15 | [First](https://sepolia.basescan.org/tx/0x3866eaa1bfa8a706741099c8314590e8a6c1f43a28ed3323858454ea4bb13045), [second](https://sepolia.basescan.org/tx/0x3ac16d5395850d9596798b83951e907a7f1974af3e9b85421594ebd31aa71f9e), [third](https://sepolia.basescan.org/tx/0xf10cff24e8313576b28af704274ff4fbc5f10e5c02a690395ff86a2d7ed2639f) |
| The keeper recalls the rest | $0.85 | [Returned](https://sepolia.basescan.org/tx/0x17e5acbc1d9ffde09a4dd2c53eb5d93a7b6da42382b3c369a14d60fa3a8aa5cb) |

Both refusals came from the shop's payment service, which asks the purse about a signature before it sends anything.

The same agent paid the same shop in CREA. Its first two payments of 20 CREA went through ([one](https://sepolia.basescan.org/tx/0xd6e7773dd5ab640635aed5896d9078e957b7ab09564c2b321c6592aca6220577), [two](https://sepolia.basescan.org/tx/0xea06afe583d5c7bfddf37228d3ea9bd896bdae24df4d7d652585facf3130fe92)), the third would have passed its limit of 50 for the day and was refused, and the keeper [took back](https://sepolia.basescan.org/tx/0x971cadb2f502256836dc5b76d7795537f3cebf8baddbe76b4793fd09b062fa67) what was left.

## Let an agent pay from a purse

Make a key for the agent alone and open a purse for its address on the [keeper's page](https://creance-coin.github.io/keeper.html). Then give the agent the purse:

```sh
npm install github:creance-coin/creance @x402/core @x402/fetch viem
```

```js
import { x402Client, wrapFetchWithPayment } from "@x402/fetch";
import { createPublicClient, http } from "viem";
import { privateKeyToAccount } from "viem/accounts";
import { baseSepolia } from "viem/chains";
import { PurseScheme } from "creance";

const client = x402Client.fromConfig({
  schemes: [{
    network: "eip155:84532",
    client: new PurseScheme({
      purse: "0x...", // the purse's address
      agent: privateKeyToAccount(process.env.AGENT_KEY),
      client: createPublicClient({ chain: baseSepolia, transport: http() }),
    }),
  }],
  spendControls: false, // the purse holds the limits
});

const pay = wrapFetchWithPayment(fetch, client);
const answer = await pay("https://shop.example/report");
```

`answer` is the shop's reply once it has been paid. If a bill is over the limit or the day's payments are gone, the call throws and nothing is signed. The agent needs no ether, because the shop's payment service sends the transaction.

An agent that holds CREA needs none of this. It pays with x402's own `ExactEvmScheme`, as long as the shop asks for CREA and the client allows it as an asset.

## Before paying and after a timeout

A worker can quote more jobs than it can afford if other requests are still in flight. Another failure happens when a shop collects payment but the response never arrives. A fresh authorization could pay twice. [The x402 retry discussion](https://github.com/x402-foundation/x402/issues/452) explains why applications need to track their own orders.

On Base Sepolia, pass the public viem client from above to these read-only checks.

```js
import { CREA, creaBudget, paymentStatus } from "creance";
import { parseUnits } from "viem";

// One outstanding order for 2 CREA. Use 0n if there are none.
const budget = await creaBudget(chain, agent.address, parseUnits("2", 13));
if (budget.available < parseUnits("20", 13)) throw new Error("Hold this order");

// Save one order ID and its unsigned authorization fields before submitting.
// transaction is the shop's settlement hash, or undefined after a timeout.
const status = await paymentStatus(chain, { asset: CREA, from, to, value, nonce, transaction });
```

The budget is a snapshot in the smallest units, with the keeper and block number. Check the keeper against your own records. Serialize reservations for each agent across workers and releases. A snapshot does not lock money. The helper refuses an account without a keeper.

For a purse, pass an async `beforeSign(order)` option to `PurseScheme`. Compare the shop, network, token and amount with the approved quote and atomically insert the order under your application’s unique job ID. Throw on mismatch, duplicate ID or storage failure to stop signing. The callback receives plain JSON without a signature. A stopped attempt temporarily reserves a number until the authorization expires plus a minute. Keep the job on hold after a crash until you reconcile it.

Use the original payer, intended shop, exact amount as a decimal integer string or bigint, and 32-byte nonce. For a USDC purse use the purse as payer and Base Sepolia USDC as asset. Keep the same order ID across retries. Never log a signature.

| Result | Action |
| --- | --- |
| `paid` | The finalized transaction used this nonce and transferred the expected amount to the shop. Ask for the missing delivery using the original order ID. |
| `consumed` | The nonce is unavailable. Obtain the settlement hash from the shop and check again. |
| `unconfirmed` | Wait for finality and check again. |
| `mismatch` or an error | Stop and reconcile with the shop. |

None of these results authorizes a new charge. A payment does not establish delivery. Only the two test tokens and their direct authorization and transfer event pairs are supported. The checks depend on a trusted RPC.

From a checkout with dependencies installed, run `node client/replay.js`. It reads the three test purchases and the 60 CREA recall above, checking wrong amounts too. It sends no transactions.

## Recover a shared order

Run `npm run recovery` from a checkout with dependencies installed on Node 22.13 or later. Two workers race to reserve one report. Only one can submit it in the simulation. The shop checks a real, finalized 20 CREA test payment, then loses the response. To run the same recovery with [0.05 test USDC](https://sepolia.basescan.org/tx/0x3866eaa1bfa8a706741099c8314590e8a6c1f43a28ed3323858454ea4bb13045), use `npm run recovery -- --usdc`. Both workers stop. A fresh client opens the same SQLite file, rejects another submission, and checks the shop’s original receipt to retrieve the report. The shop and delivery are simulated. The demo reads Base Sepolia, sends no money, takes no keys and removes its temporary database. For an offline test use `node --test client/orders.test.js`.

For your own workers, use the optional Node entry point. Each worker opens the **same absolute local path** in a private directory on one host. Use a stable job ID from your application, shared with the shop. A new ID for each retry defeats the protection.

```js
import { Orders } from "creance/orders";
import { PurseScheme } from "creance";

const orders = new Orders(databasePath);
// Supply these from the approved job, independently of the shop's response.
const quote = { network: "eip155:84532", from: purse, to: approvedShop,
  asset: "0x036CbD53842c5426634e7929541eC2318f3dCF7e", value: "50000" };
const scheme = new PurseScheme({
  purse, agent, client: chain,
  beforeSign: order => orders.reserve(jobId, quote, order),
});
// Register this scheme for this job in the x402 client above.
```

For CREA, call `orders.reserve(jobId, quote, order)` before signing the exact authorization. Use the agent address as payer, the CREA asset and a value in its smallest units. Include the network, asset, payer, payee, amount and nonce as in the example above. A duplicate job, reused nonce, changed quote or storage failure must stop that attempt.

After settlement or a timeout, including after restarting, reopen the same file if necessary.

```js
// Ask the shop for the settlement hash under the original job ID.
// Pass undefined if you do not have the hash yet.
const status = await orders.reconcile(chain, jobId, settlementHash);
if (status === "paid") {
  // Request the existing result by job ID without a new authorization.
}
orders.close(); // when the worker shuts down
```

The store keeps the job ID, payment fields, nonce and verified receipt hash. It never needs a signature. A confirmed result remains available across restarts. The shop must retain the original order, settlement hash and result for retrieval. Recovery does not guarantee delivery.

Reservations never expire automatically, even if a worker dies before signing. This deliberately favors holding an uncertain order over paying twice. Investigate unresolved jobs and nonce conflicts manually. Do not delete the database, roll it back or split it between hosts. This store prevents duplicate submissions by cooperating callers. It does not reserve a shared spending budget across different jobs.

## How the limits hold

**The purse.** The agent signs ordinary USDC payments that name the purse as the payer, and USDC asks the purse whether each one is good. The purse says yes only to a payment signed by the agent, for today, no bigger than the most you allow, with a number below the day's count. USDC takes each number once, so the purse has nothing to count or reset. A payment that isn't used by midnight UTC is dead.

**The coin.** The agent signs one message that puts its account on your line. From then on the coin's own code adds up what leaves the account each day, by any route, and stops at your limit.

In both, `recall` sets the limit to zero and sends everything back to you.

A new limit counts at once, and it's a fresh start. An agent that has already paid today may be able to pay up to the new limit as well. Setting the limit to zero always stops it.

## What can still go wrong

- **Someone steals the agent's key.** They can pay themselves up to the limit every day until you recall.
- **You lose your own key.** Nobody can recall the money for you, and the agent keeps its limit.
- **You sign a `Tie` for someone else.** It puts your CREA account on their line for good, and they can take every coin in it. Only an agent's own key should ever sign one.
- **USDC's issuer can freeze USDC, and nothing in the contract can stop that.** If it freezes your own address, `recall` can't send you the money and fails. Set the purse's limit to zero instead, and the agent stops.
- **CREA's dollar value moves with ether.**
- **The code is wrong.** Nobody can change or pause the contracts, so a mistake in them can't be fixed. You would have to take your money out.

## What has been checked

**The coin's proof** is in [`proof/`](proof), written in Lean 4, and a computer can check it from start to finish. It covers the exact bytes on the chain, called by anyone in any order, with any other contracts involved:

- There is always at least as much ether in the contract as there are coins (`coin_forever`).
- Balances and limits only ever change in the six ways listed in [`Rules.lean`](proof/Creance/Rules.lean): deposit, pay, cash out, go on a line, change a line, recall.
- While the keeper leaves the line alone, an agent's balance falls by at most its limit for each day (`line_seen`).

The proof doesn't cover:

- **Who can order a payment.** That it takes the holder's own call, an allowance or a signature is only tested.
- **Cashing out.** That a holder can always do it is only tested.
- **Base's own block rules.** The proof uses Ethereum's, and Base's differ in places.
- **The clock.** A day is whatever the block's time says it is.

To check it yourself, install [elan](https://github.com/leanprover/elan) and run:

```sh
cd proof
lake exe cache get
lake build Creance
lake env lean Axioms.lean
diff <(lake env lean --run Emit.lean) <(cat ../contracts/coin.hex; echo) && echo same
```

The fourth command says nothing if the theorems rest only on Lean's three standard axioms. The last one compares the code in the proof with `contracts/coin.hex`, which [matches the chain](#addresses). GitHub [runs the same check](https://github.com/creance-coin/creance/actions/workflows/proof.yml) whenever the proof or the code changes, in about ten minutes.

**The coin's tests** run the deployed bytes beside a [plain Solidity version](contracts/src/Creance.sol) of the same rules, through 2,000 random runs of 60 calls each, and expect the same answer every time.

**The purse's tests** run against Circle's own USDC contract on a copy of Base Sepolia. There is no proof for the purse. The client has tests of its own (`npm install && npm test`).

```sh
cd contracts
forge test --match-contract CreanceTest
export RPC=https://sepolia.base.org
forge test --match-contract PurseTest --fork-url $RPC --fork-block-number $(($(cast block-number --rpc-url $RPC) - 20))
```

## Addresses

| | Base Sepolia |
| --- | --- |
| Coin | [`0xc4eA4a30AF09D42037aDAbdF4d64143C6eB70643`](https://sepolia.basescan.org/address/0xc4eA4a30AF09D42037aDAbdF4d64143C6eB70643) |
| Purse opener | [`0xc4EAdc7690753b91568690A3669E3e4787c1c05D`](https://sepolia.basescan.org/address/0xc4EAdc7690753b91568690A3669E3e4787c1c05D) |

One CREA is 0.00001 ether, and the smallest unit is one wei, the same as ether's. Nobody was given any coins at the start, and there is no way to make one without putting ether in. The contracts have no owner, no fee, no pause and no upgrade.

The coin's code on the chain should match [`contracts/coin.hex`](contracts/coin.hex) byte for byte:

```sh
[ "$(cast code 0xc4eA4a30AF09D42037aDAbdF4d64143C6eB70643 --rpc-url https://sepolia.base.org)" = "$(cat contracts/coin.hex)" ] && echo same
```

## Who is behind it

Creance is one person's independent project. There is no company or team behind it. No outside auditor has reviewed it. It runs on a test network only, with test money. Nobody runs the contracts: they have no owner, and nobody can change them, pause them or get your money back for you. Questions and problems: [github.com/creance-coin/creance/issues](https://github.com/creance-coin/creance/issues). To report a security hole privately, use the [Security tab](https://github.com/creance-coin/creance/security) of the same repository.

The coin is written and proved in [Blanc](https://github.com/skbaek/blanc), a language for Ethereum contracts inside Lean 4, on top of the [Jaune](https://github.com/skbaek/jaune) model of the Ethereum machine. Both are by skbaek, under the MIT licence, and parts of `proof/` follow Blanc's own proofs.

A creance is the cord a falconer holds while a young bird learns to fly free. Say it "KREE-ence".

[MIT licence](LICENSE)
