# Proofs

All theorems are in `LeanGuard/Theorems.lean` and are about `check : Policy → Bytes → Verdict` in `LeanGuard/Policy.lean`, the same code the `lean-guard` executable runs. Lean 4 v4.36.0, no Mathlib. `scripts/hygiene.sh` fails on `sorry`, `admit`, `native_decide`, `bv_decide`, `maxHeartbeats`, `maxRecDepth`, `axiom`, `implemented_by` or `extern` in `LeanGuard/`, then prints `#print axioms` for every headline theorem. Each one depends on at most `propext`, `Classical.choice` and `Quot.sound`.

## Tiers

- **T1, proved:** a kernel-checked theorem about the checker for all inputs.
- **T2, kernel-checked example:** a concrete verdict proved by `rfl` on a message built by `@solana/kit`.
- **T3, tested:** checked by running code (Node tests, LiteSVM). Evidence, not proof.

## Claims

"Accepted" below means `check p b = .accept`. Each claim also gives `decodeTx b = .ok m` for the message `m` it talks about.

| Id | Tier | Claim | Lean name |
|---|---|---|---|
| G1 | T1 | Every top-level instruction's program index is in range and resolves to a program in the allowlist. Nothing is said about CPI made by that program. | `G1_allowlist` |
| G2 | T1 | SOL moved by decoded System transfers, plus the rent of each ATA create and the bond and rent of each escrow commit (`spendOf`), plus the worst-case fee (`feeOf`), is at most `solCap`. For every mint, the gross `TransferChecked` and `BurnChecked` amount is at most that mint's cap (0 if unlisted). Per transaction. | `G2_spend_caps` |
| G2s | T1 | Every instruction is an allowed effect (`Allowed`) with its exact account list: System transfer from the agent to an allowlisted address; `TransferChecked` with the agent as authority from a registered (source, mint) to an allowlisted destination; CU limit; CU price within the max; and the recorded burn, ATA create, escrow commit and escrow release of G6, G8 and G9. | `G2_closed_effects` |
| G3 | T1 | On either token program (SPL Token or Token-2022): no unchecked Transfer, Burn, Approve, ApproveChecked, SetAuthority or CloseAccount. | `G3_no_authority_ops` |
| G4a | T1 | An instruction whose program has no decoder, or whose data does not decode exactly, is never part of an accepted transaction. | `G4_unknown_rejected` |
| G4b | T1 | If the decoder rejects the bytes (truncation, trailing bytes, non-canonical compact-u16, unsupported version, lookups, signature-count mismatch), `check` rejects with that reason. | `G4_malformed_rejected` |
| G4c | T1 | `check` rejects with `addressLookups` any transaction whose message is v0 and whose lookup-table count after the instructions is non-zero, for every policy. The helper-level lemma `G4_lookups_rejected` remains. A concrete v0 transaction with one lookup table is proved rejected by `check` (`v0WithLookupTx_rejected`). Removing the decoder's `lookupsTail` call makes `G4_lookups_check` fail to build (checked once by hand). Credit: the claims-check tool found that the earlier G4c was stated only about the helper `lookupsTail`, not about `check`. | `G4_lookups_check` |
| G4d | T1 | The signers are exactly `p.signers`: the agent alone, or `[feePayer, agent]` when the policy names a fee payer (an x402 facilitator, a sponsor), in that order, distinct and writable; no duplicate keys, all indexes in range, program never key 0. | `G4_structure` |
| G6 | T1 | Every escrow `release` in an accepted transaction matches a recorded payout `r` in `p.payouts`: its accounts are exactly `[r.escrow, r.commitment, r.committer, vault, mint, r.payToAccount, Token-2022, verifier]` where mint and verifier are the keys at offsets 36 and 248 of `r.escrowData`, the payout wallet in its data is `r.payTo`, and `r.escrowData` decodes (480 bytes) to that same vault and a reward of at most `r.amount`. Before 15 Dec the commitment, committer, mint and verifier were not checked; the escrow itself rejects a wrong mint or verifier, but a release naming another commitment of the same payee by another committer would have returned that committer's rent and bond to it. The commitment address is recorded, not derived: deriving a PDA needs an ed25519 off-curve check the guard does not have. That the escrow then pays exactly that reward to that wallet is the escrow program's behaviour, not proved here. | `G6_escrow_payout`, `releaseOk_iff` |
| G7 | T1 | Every instruction to the escrow program in an accepted transaction decodes as a `release` or a `commit`. So no `open`, `withdraw` (refund or sweep), `close_commitment` or `rotate_attestor`, and no escrow data the decoder does not read exactly. | `G7_escrow_release_only` |
| G8 | T1 | Every escrow `commit` in an accepted transaction matches a recorded commit `c` in `p.commits`: its hash is `sha256(c.proofHash ‖ c.payTo ‖ c.salt)` (FIPS 180-4, `LeanGuard/Sha256.lean`), its accounts are `[agent, c.escrow, commitment, System, agent]`, and the largest bond read from the `escrowData` of the records it matches, plus the commitment's rent, counts against `solCap` (G2). Until the G10 fix the bond came from the first record on the same escrow, which could be another record's smaller bond. So the agent cannot commit the escrow to a payee other than the recorded one. | `G8_escrow_commit` |
| G9 | T1 | Every Token-2022 or SPL Token `BurnChecked` matches a recorded burn exactly (account, mint, the agent as authority, amount), and every associated-token-account `CreateIdempotent` matches a recorded `(ata, owner, mint)` with the agent paying and a token program. Its rent counts against `solCap` (G2) as `(128 + max 170 size) × 6960` for the largest recorded `size` among the records it matches; before 15 Dec it was a fixed 2,074,080 (170 bytes), which under-counted a Token-2022 account whose mint needs account extensions (a transfer fee: 182 bytes, 2,157,600). Memo instructions may name only the agent. | `G9_burns_and_atas` |
| G10 | T2 | Each recorded burn, ATA, commit and payout authorizes at most one instruction of the transaction: the instructions matching each record are a sub-multiset of the records (`recordsOk`), else `intentReused`. Kernel-checked examples only; no T1 theorem states the sub-multiset property for all inputs. Reported by Radenlingga. | `LeanGuard/ReuseControls.lean` |
| G5 | T1 | For every op kind, `decodeOp op.kind (encodeOp op) = some op` given field ranges (u64, u8, u32, 32-byte keys; escrow: 284-byte open arguments, 105-byte public values). | `G5_roundtrip` |
| NV | T1 | Non-vacuity: for any policy allowing the System program and a destination, a one-instruction transfer of `n` lamports is accepted exactly when `n + 5000 ≤ solCap`. The checker is not reject-all and the cap boundary is exact. | `nonvacuous_sol_transfer` |
| SPEC | T1 | `ruleCheck p op accts = none ↔ Allowed p op accts`, where `Allowed` is a separately written description of the allowed effect language. | `ruleCheck_none_iff` |
| C | T2 | Kit-built messages: 0.5 SOL transfer accepted, registered `TransferChecked` accepted, Memo rejected (G1), 5 SOL rejected (G2), Approve rejected (G3), System transfer with a trailing byte rejected (G4). Decoder fragments: a lookup-table tail, a non-canonical compact-u16 and trailing System data are rejected. | `LeanGuard/Controls.lean` |
| CI | T2 | Intent controls by `decide +kernel` (14): the x402 payment (facilitator fee payer, payout key second) accepted, over the cap, to another destination, without its fee payer and with the signers swapped rejected; the burn accepted, one over rejected; Token-2022 ApproveChecked and SetAuthority rejected; a memo naming another signer rejected; the ATA create accepted, for another owner rejected; a Token-2022 ATA of 182 bytes rejected as `overSpend` one lamport under its rent plus fee (2,167,600) and accepted at it. | `LeanGuard/IntentControls.lean` |
| CE | T2 | Escrow release by `decide +kernel`: the release matching its record is accepted; the payout wallet swapped, the payout token account swapped, the escrow reward one over the record, another commitment, committer, mint or verifier, an extra `withdraw`, an extra `rotate_attestor`, and the same bytes to another program are rejected. | `LeanGuard/EscrowControls.lean` |
| CR | T2 | Record reuse by `decide +kernel` (14): two identical burns on one record (cap 5,000,000), the second through SPL Token instead of Token-2022, two ATA creates on one record, two commits into different commitment accounts on one record and two releases on one payout record rejected as `intentReused`; a commit whose matched record's bond exceeds the cap rejected as `overSpend` although another record on the same escrow has bond 0; one burn, two identical burns on two identical records, two different burns, one ATA, one commit and two releases on two records accepted; the two commitments' SHA-256 values. | `LeanGuard/ReuseControls.lean` |
| DE | T3 | All 4 mainnet transactions of the escrow program, read-only: the one payout (release 4g3BYBzr…) accepted with its record; the commit, the open and the deploy rejected; 33 mutated copies of the release (payee, token account, escrow, commitment, committer, mint, verifier, token program, amount +1 both ways, escrow data, accounts, data length, 7 extra escrow instructions, another program, another signer) rejected with the expected reason. | `test/escrow.test.ts` |
| DI | T3 | SHA-256 in Lean against Node's `crypto` on 300 random inputs of 0 to 299 bytes. The real mainnet commit (2ms2oRP5…) accepted with the record its own release revealed (proof hash, payee, salt); another payee, salt, proof hash or escrow, no record, and a SOL cap below the bond rejected. | `test/intents.test.ts` |
| D | T3 | Lean decoder vs `@solana/kit` on 1,000 random kit-built transactions and 1,000 real mainnet transactions; truncated prefixes rejected; op amounts match the `@solana-program` builders. | `test/differential.test.ts`, `test/real.test.ts` |
| E | T3 | On LiteSVM, the accepted transfer executes and the agent's loss (transfer plus actual fee) stays within the fee bound and cap; the hidden-transfer transaction that the guard rejects does move 2 SOL when signed without the guard. | `demo/DEMO-LOG.md` |

## Negative controls that bite (G6, G7)

Each mutation below was applied to the checker alone, `lake build LeanGuard.Theorems LeanGuard.EscrowControls` was run, and the line was restored:

- `releaseOk` without `payout = r.payTo`: `releaseOk_iff` (used by `ruleCheck_none_iff`, hence G6) and `recipient_swapped` fail.
- `releaseOk` with `amt ≤ r.amount + 1`: `releaseOk_iff` and `amount_plus_one` fail.
- `ruleCheck` accepting `.esc .withdraw`: `ruleCheck_none_iff` (hence G7) and `extra_withdraw` fail.
- `kindOf escrowProgram = some .token` (decoder routed wrong): `kindOf_escrow` (used by G7) and all 7 escrow controls fail.

## Not proven

- Execution. No theorem connects acceptance to balance changes on chain; G2 bounds decoded amounts and a fee formula, and the LiteSVM demo is a test.
- Decoder faithfulness to Solana's wire format. G5 is a round trip against our own encoder; agreement with `@solana/kit` and with real mainnet bytes is tested (T3), not proved. There is no whole-message round trip and no canonicality theorem for accepted bytes.
- The CLI glue in `Main.lean` (JSON policy parsing, base58, base64, output) and the TypeScript harness, including the claim that `guardedSign` signs the bytes it checked.
- The Lean compiler, C compiler and runtime.
- Fee constants: 5000 lamports per signature, 200k CU default per instruction, the 1.4M CU ceiling. These are model assumptions.
- Cumulative limits across transactions. Every claim is per transaction.
- CPI. The accepted programs are the System, SPL Token, Compute Budget and bounty escrow programs; their own behaviour is assumed. In particular G6 says what the release names, not what the escrow pays: the escrow's own proofs (leansvm `programs/bounty-escrow/proofs`) cover that.
- That `escrowData` in a payout record is the escrow's data on chain, that its commitment and committer are the ones the commit created, and that the record's payee and amount are the right ones.
- That an ATA record's `size` is at least the account size the token program uses for that mint. A smaller recorded size lets the create spend more than the cap counts (up to the rent of the missing bytes).
- That an accepted transaction can land: with a fee payer, the agent may be a read-only signer, and an ATA create it pays for is still accepted by the guard though the runtime fails it. The caller reads the data; the record is made outside the guard.
- That a commit or burn record holds the right payee, salt or amount. The caller builds it from the checker-signed verdict; the guard proves the transaction matches it.
- SHA-256's agreement with FIPS 180-4 is tested (T3, against Node), not proved.
- The escrow decoder's faithfulness to the program. It was written from `programs/bounty-escrow/src/lib.rs` and is stricter (exact lengths and account counts), tested on the 4 real transactions (T3).
- Authority that exists before signing: token delegates, Token-2022 permanent delegates, upgrade authorities.
- Key isolation: that the only path to the key is `guardedSign`.
- Byte-level `check` on a full transaction as a kernel example. `rfl` on full transaction bytes exceeds the elaborator's default recursion depth, which the rules forbid raising, so T2 examples run `checkMsg` on the decoded message and the decoder on small fragments.
