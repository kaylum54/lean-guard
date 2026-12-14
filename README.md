# Lean Guard

A transaction checker for AI agents on Solana, written and proved in Lean 4. An agent wallet signs a transaction only if the checker accepts its exact bytes. The proofs state what an accepted transaction can contain.

Scope of v0: Lean-proved acceptance properties for a small, documented transaction subset. It is a per-transaction checker for direct transfers. It does not cover swaps or any other program, and it gives no session or daily budget.

## What v0 accepts

A transaction is accepted only if all of these hold:

- Legacy or v0 message, parsed completely, with no address lookup tables. The v1 wire format is rejected.
- Exactly one signer. That signer is the policy's agent, is the fee payer (key 0) and is writable.
- No duplicate account keys, every index in range, and no instruction whose program is key 0.
- Every top-level instruction calls an allowlisted program and decodes to one of:
  - System `Transfer` from the agent to an allowlisted address;
  - SPL Token (classic program) `TransferChecked` with the agent as authority, from a registered (source token account, mint) pair, to an allowlisted token account;
  - Compute Budget `SetComputeUnitLimit` and `SetComputeUnitPrice` (price at most the policy max, each at most once).
- Exact account lists (no multisig signer lists, no extra accounts) and exact data lengths.
- SOL transferred plus the worst-case fee (5000 lamports per signature plus `ceil(price × limit / 10⁶)`, with a 200k CU per instruction over-estimate when no limit is set) is within the SOL cap. Per mint, the `TransferChecked` total is within that mint's cap. A mint with no cap has cap 0.

Everything else is rejected, including Token-2022, unchecked `Transfer`, `Burn`, `Approve`, `ApproveChecked`, `SetAuthority`, `CloseAccount`, `CreateAccount`, `AdvanceNonceAccount` (durable nonce), any instruction with trailing data bytes, and any program without a decoder.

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
  "maxCuPrice": "50000"
}
```

`examples/policy.json` is a generated sample with random addresses.

Agent side:

- `harness/wallet.ts`: `guardedSign(tx, keyPair, policy)` copies the message bytes, checks them with the binary and signs that same copy. It refuses a key other than the policy agent, a non-accept verdict, and a guard error.
- `harness/mcp.ts`: stdio MCP server with one tool, `check_transaction({transaction, policy?})`. It never signs and holds no keys.

## Threat model

The agent's model and its tools are untrusted. Prompt injection or a bad tool call can hand the wallet any transaction bytes. The guard is meant to sit between that input and the key.

Assumptions outside the proof:

- The key is only reachable through `guardedSign`. The MCP tool alone is advisory: an agent that skips it is not stopped.
- The policy file is protected from the agent.
- The Lean compiler, the C toolchain and the runtime execute the checker as written.
- The decoder matches Solana's wire format. This is tested, not proved.
- The System and SPL Token programs behave as their instruction layouts say. The cap bounds decoded amounts; it does not model execution.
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
LeanGuard/Theorems.lean   G1-G5 and non-vacuity
LeanGuard/Controls.lean   kernel-checked verdicts on kit-built messages (generated)
Main.lean                 CLI (unproved glue)
harness/                  guard client, guardedSign, MCP server
test/                     policy, differential, real-mainnet, harness tests
demo/                     LiteSVM demo and its log
```
