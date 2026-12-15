# Lean Guard

A transaction checker for AI agents on Solana, written and proved in Lean 4. An agent wallet signs a transaction only if the checker accepts its exact bytes. The proofs state what an accepted transaction can contain.

Scope: Lean-proved acceptance properties for a small, documented transaction subset. It is a per-transaction checker for direct transfers and for one more program, Lean Directory's bounty escrow on mainnet (`VgcGtHzPR83hQ9Fq1BL3zDtq9M5SXoMEhhtBgnuTbRA`), whose `release` it accepts only when it matches a recorded payout. It does not cover swaps or any other program, and it gives no session or daily budget.

## What v0 accepts

A transaction is accepted only if all of these hold:

- Legacy or v0 message, parsed completely, with no address lookup tables. The v1 wire format is rejected.
- The signers are the policy's agent alone (fee payer, key 0), or `feePayer` then the agent when the policy names a fee payer (an x402 facilitator or a sponsor). Signers are writable and distinct.
- No duplicate account keys, every index in range, and no instruction whose program is key 0.
- Every top-level instruction calls an allowlisted program and decodes to one of:
  - System `Transfer` from the agent to an allowlisted address;
  - SPL Token or Token-2022 `TransferChecked` with the agent as authority, from a registered (source token account, mint) pair, to an allowlisted token account;
  - SPL Token or Token-2022 `BurnChecked` with the agent as authority that matches a recorded burn exactly (G9);
  - Associated token account `CreateIdempotent` paid by the agent that matches a recorded (ata, owner, mint, size) (G9);
  - Memo, naming no account but the agent;
  - Bounty escrow `commit` whose hash is `sha256(proofHash ‖ payTo ‖ salt)` of a recorded commit, signed by the agent as committer and attestor (G8);
  - Compute Budget `SetComputeUnitLimit` and `SetComputeUnitPrice` (price at most the policy max, each at most once);
  - Bounty escrow `release` (tag 2, exactly 8 accounts, exact data length) that matches a recorded payout: the recorded escrow, the recorded commitment account and committer, the mint and verifier stored in the recorded escrow data, the recorded payout wallet in the release data, the recorded payout token account, Token-2022 as the token program, and recorded escrow data whose vault is this release's and whose reward is at most the recorded amount (G6). Every other escrow instruction is rejected: `open`, `withdraw`, `close_commitment`, `rotate_attestor` (G7).
- Each recorded burn, ATA, commit and payout authorizes one instruction. Two identical burns need two identical burn records; with one record the transaction is rejected as `intent_reused` (G10). Before this check, one record could authorize any number of identical instructions, limited only by the caps (reported by Radenlingga).
- Exact account lists (no multisig signer lists, no extra accounts) and exact data lengths.
- SOL transferred plus the worst-case fee (5000 lamports per signature plus `ceil(price × limit / 10⁶)`, with a 200k CU per instruction over-estimate when no limit is set, Compute Budget instructions included; the runtime gives a Compute Budget instruction 3,000) is within the SOL cap. Before 15 Dec Compute Budget instructions counted 0 CU, so a lone `SetComputeUnitPrice` with no limit under-counted the fee by up to ceil(maxCuPrice × 3,000 / 10⁶) lamports (found by the 15 Dec T3 audit, GPT-6.1 Sol and GPT-6 Astra). An ATA create counts the rent of its recorded size, at least 170 bytes: (128 + size) × 6960 lamports, so a Token-2022 account for a mint with a transfer fee (182 bytes) counts 2,157,600. Before 15 Dec every create counted 2,074,080 (170 bytes), which under-counted such accounts. A commit counts its bond plus rent against the SOL cap; the bond is the largest among the records the commit matches. Per mint, the `TransferChecked` and `BurnChecked` total is within that mint's cap. A mint with no cap has cap 0.

Everything else is rejected, including unchecked `Transfer`, `Burn`, `Approve`, `ApproveChecked`, `SetAuthority`, `CloseAccount`, `CreateAccount`, `AdvanceNonceAccount` (durable nonce), any instruction with trailing data bytes, and any program without a decoder.

## How the proof reaches what runs

The checker in `LeanGuard/` is the code the theorems are about. `lake build` compiles that same code into the `lean-guard` executable. The TypeScript side has no checker of its own. `guardedSign` and the MCP tool `check_transaction` both spawn the compiled `lean-guard` binary and act on its JSON verdict; any failure of that process counts as a refusal.

The CLI glue in `Main.lean` (policy JSON, base58, base64, output JSON) is not proved. The decoder is tested against `@solana/kit` on random and real transactions (see RESULT.md).

## Run it

Lean runs in WSL Ubuntu (elan, toolchain pinned in `lean-toolchain`). Node 24 runs the harness.

```
wsl -d Ubuntu -- bash scripts/build.sh      # lake build under a 5 GB memory cap
wsl -d Ubuntu -- bash scripts/hygiene.sh    # forbidden-tactic grep + #print axioms per theorem
npm install && npm test                     # policy, differential, real-mainnet and harness tests
wsl -d Ubuntu -- bash scripts/demo.sh       # five-transaction demo on LiteSVM, writes demo/DEMO-LOG.md
node demo/run.ts --cluster devnet --log demo/DEVNET-LOG.md   # same five on devnet, agent key in demo/.keys/
```

On Windows, call WSL with `MSYS_NO_PATHCONV=1` from Git Bash. The demo runs inside WSL because the `litesvm` package ships Linux and macOS binaries only (`~/node` holds a Linux Node 24, see `scripts/wsl-node.sh`).

CLI:

```
lean-guard <policy.json> [base64-tx]     # exit 0 accept, 1 reject, 2 bad input
lean-guard --batch <policy.json>         # one base64 tx per stdin line, one JSON verdict per line
lean-guard --decode                      # decoded message JSON per line (used by the differential tests)
```

Output: `{"verdict","reason","program_ids","spends","max_fee_lamports"}`. Policy shape (addresses in base58, amounts as strings or numbers):

```json
{
  "agent": "<agent address>",
  "programs": ["11111111111111111111111111111111", "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA", "ComputeBudget111111111111111111111111111111"],
  "solCap": "1000000000",
  "tokenCaps": { "<mint>": "5000000" },
  "tokenAccounts": { "<agent token account>": "<its mint>" },
  "destinations": ["<wallet or token account>"],
  "maxCuPrice": "50000",
  "payouts": [{ "escrow": "<escrow account>", "commitment": "<commitment account>", "committer": "<its committer>", "payTo": "<winner wallet>", "payToAccount": "<winner's Token-2022 ATA>",
                "amount": "1000000", "escrowData": "<escrow account data, base64, read from chain>" }],
  "feePayer": "<optional: a fee payer that signs before the agent>",
  "burns": [{ "account": "<token account>", "mint": "<mint>", "amount": "1000000" }],
  "atas": [{ "ata": "<associated token account>", "owner": "<wallet>", "mint": "<mint>", "size": "170" }],
  "commits": [{ "escrow": "<escrow account>", "payTo": "<winner wallet>", "proofHash": "<64 hex>", "salt": "<64 hex>",
                "escrowData": "<escrow account data, base64>" }]
}
```

`payouts`, `burns`, `atas` and `commits` are optional; without a record the matching instruction is rejected. A payout names the commitment account its release reveals and that commitment's committer (who gets its rent and bond back); the guard cannot derive the commitment address, which needs an off-curve check, so the caller records it. An ATA's `size` is the token account's data length for that mint: 165 for SPL Token; for Token-2022, 166 plus the extensions the mint requires plus 4 for ImmutableOwner (170 with none, 182 with a transfer fee). Read it from the mint (for example `getAccountLenForMint` with ImmutableOwner added); a size below the real one lets a create spend more SOL than the cap counts. `lean-guard --sha256` hashes base64 lines (one hex digest per line).

`examples/policy.json` is a generated sample with random addresses.

Agent side:

- `harness/wallet.ts`: `guardedSign(tx, keyPair, policy)` copies the message bytes, checks them with the binary and signs that same copy. It refuses a key other than the policy agent, a non-accept verdict, and a guard error.
- `harness/mcp.ts`: stdio MCP server with one tool, `check_transaction({transaction, policy?})`. It never signs and holds no keys.

## Escrow payouts (v3, partly done)

Lean Directory pays bounty winners through its escrow program. A payout is a `release` transaction: Compute Budget `SetComputeUnitLimit` plus the escrow `release`, signed by the keeper key (`packages/x402-payout/src/escrow-flow.mjs` in leansvm). The escrow then pays its own reward by CPI. The decoder in `LeanGuard/Instr.lean` reads all six escrow instructions from the program's source (`programs/bounty-escrow/src/lib.rs`). `test/escrow.test.ts` runs all 4 mainnet transactions of the program and 33 mutated copies through the binary: the one real payout, [4g3BYBzr…](https://solscan.io/tx/4g3BYBzrNPjEsQZVoRnvEuSjMX2dYvATsETLWQtSio9nzjoC7V3tXpyHHSVpdygRPKAd3YXAx8f3sNon6SYWD2AH), is accepted with its record, and every mutation is rejected.

Wired in on leansvm's `prove-upgrades` branch (merged from `escrow-payouts`; `packages/x402-payout/src/lean-guard.mjs`, `guardedTx`): every transaction the agent keys sign on the payout rails (the x402 payment, the escrow commit, the escrow release, the reserve burn, the winner's token account) is compiled once, checked as those bytes, and signed only on accept. The fund wallet's own signatures (the escrow open, the Phantom signing page) are not guarded.

## Threat model

The agent's model and its tools are untrusted. Prompt injection or a bad tool call can hand the wallet any transaction bytes. The guard is meant to sit between that input and the key.

Assumptions outside the proof:

- The key is only reachable through `guardedSign`. The MCP tool alone is advisory: an agent that skips it is not stopped.
- The policy file is protected from the agent.
- The Lean compiler, the C toolchain and the runtime execute the checker as written.
- The decoder matches Solana's wire format. This is tested, not proved.
- The System and SPL Token programs behave as their instruction layouts say. The cap bounds decoded amounts; it does not model execution.
- The escrow program pays a release as its source says: its reward (fixed at `open`) to the release's payout wallet's ATA, and only when the revealed payout hashes to the commitment. The escrow data in a payout record is the chain's; the caller reads it. The commitment and committer in a payout record are the ones the commit created.
- The `size` in an ATA record is at least the account size the token program gives for that mint.
- The payout record (winner, amount) is right. The guard enforces the record; it does not check how it was made.
- Existing token delegates, Token-2022 permanent delegates and other authority granted before the agent signs are outside the guard.

## Limits

- Per transaction only. Many accepted transactions in a row can still move more than one cap's worth.
- No swaps, routers or other programs. The allowlist cannot make an opaque program safe, so v0 has no way to accept one.
- No address lookup tables and no v1 transactions, which together were 576 of 1,000 sampled mainnet transactions.
- Destinations are exact addresses. The guard cannot see who owns a token account; derive ATAs off chain and list them.
- Fees are bounded by a formula with stated constants, not by a model of the fee schedule.

## Related work

Other pre-sign checkers for Solana agents exist, for example `Blanksite/solshield` (an MCP pre-sign firewall with some Lean proofs). This repo makes no claim to be the first or the only one.

## Layout

```
LeanGuard/Bytes.lean      little-endian ints, compact-u16, fixed reads
LeanGuard/Instr.lean      program ids, op decoder and encoder
LeanGuard/Message.lean    message model and wire decoder
LeanGuard/Policy.lean     policy, rules, fee bound, check
LeanGuard/Sha256.lean     SHA-256 for the commit hash (G8)
LeanGuard/Theorems.lean   G1-G9 and non-vacuity (G10 is kernel-checked examples only)
LeanGuard/Controls.lean   kernel-checked verdicts on kit-built messages (generated)
LeanGuard/IntentControls.lean  kernel-checked verdicts for x402, burn, memo and ATA shapes
LeanGuard/ReuseControls.lean   kernel-checked record-reuse verdicts (G10)
LeanGuard/EscrowControls.lean  kernel-checked escrow release verdicts and mutations (hand-written)
Main.lean                 CLI (unproved glue)
harness/                  guard client, guardedSign, MCP server
test/                     policy, differential, real-mainnet, escrow, harness tests
integrations/             the change the escrow release needed to call the guard (a proposal, since applied in leansvm; see its header)
demo/                     LiteSVM demo and its log
```
