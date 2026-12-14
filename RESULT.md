# Result: Lean Guard v0 (14 Dec 2026)

## What works

Every number below was printed by the command named, run on the final commit.

| Check | Command | Output |
|---|---|---|
| Lean build | `wsl -d Ubuntu -- bash scripts/build.sh` (clean) | `Build completed successfully (27 jobs)`, 27 s wall; slowest Lean file `LeanGuard.Theorems` 2.7 s; linking the exe 14 s |
| Hygiene + axioms | `wsl -d Ubuntu -- bash scripts/hygiene.sh` | no forbidden tokens; 13 theorems in Theorems.lean and 9 generated controls (22 census lines) depend on at most `propext`, `Classical.choice`, `Quot.sound` |
| Node tests | `npm test` | `tests 11`, `pass 11`, `fail 0` |
| Policy hand cases | `test/policy.test.ts` | 32 hand cases with expected reasons, plus fee report and lookup-table cases |
| Random differential | `test/differential.test.ts` | `1000 txs ... all fields equal`; `300 prefixes, all rejected`; `200 random amounts match` |
| Real mainnet differential | `test/real.test.ts` (1,000 txs from 4 mainnet blocks, fetched read-only) | 213 legacy and 211 v0 decoded field-equal to `@solana/kit`; 124 v0 with lookups and 452 v1 rejected as designed; `mismatches 0` |
| CLI exit codes | `wsl -d Ubuntu -- bash scripts/cli-smoke.sh` | accept exit 0, overspend exit 1, bad base64 exit 2, missing policy exit 2 |
| Line counts | `bash scripts/loc.sh` | checker 358 non-blank lines (Bytes, Instr, Message, Policy; includes 4 small lemmas); proofs 206 (Theorems.lean); generated controls 81; unproved CLI glue 157; TS harness 128 |
| Demo | `wsl -d Ubuntu -- bash scripts/demo.sh` | five verdicts below, log in `demo/DEMO-LOG.md` |

`guardedSign` and the MCP tool `check_transaction` both run the compiled `lean-guard` executable. There is no TypeScript checker.

## Demo verdicts (LiteSVM, local)

1. Pay an allowed friend 0.5 SOL with a CU price: **accepted**, signed, executed. Agent lost 500,005,060 lamports (fee 5,060 against the guard's fee bound of 7,000; cap 1 SOL). The signature is in `demo/DEMO-LOG.md` and changes each run because the keypair is a fresh throwaway.
2. 5 SOL to the same friend: **rejected**, `over_spend` (G2).
3. Approve an unknown delegate: **rejected**, `forbidden_instruction` (G3).
4. Call the Memo program: **rejected**, `program_not_allowed` (G1).
5. A 2 SOL transfer to a stranger in a System instruction with one trailing data byte: **rejected**, `unknown_instruction` (G4). Control: signed without the guard, LiteSVM executes it and the stranger receives 2 SOL, so this shape is a real drain.

## Devnet

Not run. `node demo/devnet-airdrop.ts` made a throwaway keypair (saved in gitignored `demo/.keys/`) and tried one airdrop: `HTTP error (410): Gone`. The devnet demo waits on Kay funding **4aHXBmGSjxGvdgq8pDQRusyizVAKT7SzVDnkEvYWGTuk** with about 1 devnet SOL. No mainnet transaction was sent; mainnet was only read (`getBlock`).

## Spec reviews: what was taken and what was left

Taken (both reviewers unless marked):

- Closed effect language: accept only System `Transfer`, classic SPL `TransferChecked` from a registered (source, mint) to an allowlisted destination, and CU limit/price. Reject Token-2022, unchecked `Transfer`, `Burn`, `Approve`, `ApproveChecked`, `SetAuthority`, `CloseAccount`; G3 now proves their absence.
- Token account identity: no owner-based destinations; exact addresses only, sources registered with their mint.
- Fees in G2: the SOL cap covers transfers plus `5000 × signatures + ceil(price × limit / 10⁶)` with a conservative default limit; at most one CU limit and one CU price instruction.
- Fee payer: key 0 is the agent and a writable signer, and the only signer (G4d).
- Parser hardening: full consumption, header and index checks, duplicate keys rejected, non-canonical compact-u16 rejected, exact account counts and data lengths, lookups and v1 rejected, durable nonce rejected as an unknown System instruction.
- Non-vacuity: `nonvacuous_sol_transfer` proves acceptance happens and the cap boundary is exact, plus kernel-checked accepted examples. `Allowed` is a separately written spec with `ruleCheck_none_iff`.
- Corrected wording: G1 says top-level only; G2 says decoded amounts per transaction; G4 lists what acceptance implies; G5 is called encoder consistency.
- Sign what was checked: `guardedSign` checks and signs one private copy of the message bytes, and refuses on any guard error or malformed verdict.
- No overclaims in README: subset stated, MCP called advisory, trusted components listed.
- Hook claim dropped (Sol and Astra both said hooks do not inherit signer privileges); Token-2022 is rejected outright instead.

Left for later:

- Execution soundness theorem (a small SOL execution model with `agentLoss ≤ solCap`). Today the demo measures it once on LiteSVM.
- Cumulative session budget with atomic reservation. v0 is per transaction.
- Whole-message round trip and canonicality of accepted bytes; a wire grammar written separately from the decoder.
- Swaps and routers. They need modelled CPI effects; an allowlist alone cannot cover them.
- Byte-level kernel examples of `check` on full transactions (blocked by the default recursion depth, which may not be raised).

## Fix after claims-check

The claims-check tool (`claims-check/examples/lean-guard/84adb86/CANDIDATE-UNVERIFIED.md`) found that G4's lookup-table claim was proved only about the helper `lookupsTail`. If the decoder stopped calling it, every G4 theorem would still have compiled. The code was right; the statement was too narrow. Added `G4_lookups_check`, which says `check` rejects any v0 transaction with a non-zero lookup-table count. Added `v0WithLookupTx_rejected`, which proves `check` rejects a concrete v0 transaction with one table. The decoder's shared part moved into `decodeBody` so the theorem can name it. Mutation check: with `if versioned then lookupsTail r` changed to `if versioned then pure ()` in `LeanGuard/Message.lean`, `lake build LeanGuard.Theorems` failed at `G4_lookups_check` (`unsolved goals`); the line was then restored.

## Next

1. Fund the devnet address above and run the five transactions on devnet.
2. Decode the v1 wire format (45% of the sampled mainnet transactions) and lookup tables with resolved addresses passed in.
3. The SOL execution-soundness theorem.
4. A session budget in `guardedSign` with a persisted ledger.

Not checked: the MCP server against a real agent client (only the SDK client in tests), and Windows-native Lean builds (Lean runs in WSL only).
