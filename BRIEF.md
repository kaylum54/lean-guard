# Lean Guard: a proved transaction guard for AI agents on Solana

Kay's project, started 14 Dec 2026. Owner of the repo: Kay (kaylum54). Not public yet; Kay approves anything public.

## The idea in one line

An AI agent that trades on Solana may only sign a transaction that a policy checker, written and proved in Lean 4, accepts. The checker is a small trusted core; the proofs say what an accepted transaction can and cannot do.

## Why

toly's stated aims (our notes, 10 Dec): fully formally verified DeFi on chain by end of 2027, agents finding claimed-vs-proven gaps, small trusted cores over theorem counts, "assume the project is DPRK" threat models. Agents holding keys are the obvious new attack surface: a prompt injection or a bad tool call can make an agent sign a drain. A guard with a proof is the DefAI answer: the model can be fooled, the guard cannot be talked round.

## What v0 must do (working by the end of today)

1. **Lean 4 core** (no Mathlib, lakefile.toml, pinned toolchain, axioms limited to propext, Classical.choice, Quot.sound; no sorry, native_decide, bv_decide, no maxHeartbeats/maxRecDepth raises).
   - A model of a Solana legacy/v0 message: account keys, header (signer / writable counts), instructions (program id index, account indexes, data bytes). Address lookup tables: v0 messages with lookups are REJECTED in v0 of the guard (fail closed), and that is stated.
   - A byte decoder from the wire-format message to that model. Malformed input is rejected, never partially accepted.
   - A decoder for the instructions the policy cares about: System Program transfer; SPL Token and Token-2022 Transfer, TransferChecked, Approve, ApproveChecked, SetAuthority, CloseAccount, Burn; Compute Budget (allowed, with a cap on the priority fee).
   - `Policy`: program allowlist; per-mint spend caps (lamports for SOL); allowed destination owners or addresses; forbid Approve/SetAuthority/CloseAccount except to allowlisted addresses; max compute-unit price; a fee-payer must be the agent's key.
   - `check : Policy → Bytes → Verdict` where Verdict is accept or reject with a reason code.
2. **Theorems** (the claims; each one stated plainly in PROOFS.md with tier labels and a "Not proven" list, toly's style):
   - G1 allowlist: accept → every instruction's program id is in the allowlist.
   - G2 spend cap: accept → for each mint (and SOL), the sum of amounts moved out of the agent's own accounts by decoded transfer instructions ≤ the cap.
   - G3 no delegation: accept → no Approve/ApproveChecked/SetAuthority/CloseAccount names a delegate, new authority or destination outside the allowlist.
   - G4 fail closed: any instruction to an allowlisted program whose data does not decode to a known instruction is rejected; any malformed message is rejected; any v0 message with lookups is rejected.
   - G5 decoder round trip: encode then decode gives back the instruction, for every instruction kind in the model (so the decoder is not vacuous).
   - Every theorem gets a negative control: a concrete transaction that breaks the property, and a `#eval`/`decide`-free test showing `check` rejects it.
3. **An executable**: `lake build` produces `lean-guard` which reads a policy JSON and a base64 transaction and prints JSON `{verdict, reason, program_ids, spends}`. Exit 0 on accept, 1 on reject, 2 on bad input.
4. **Agent harness** (TypeScript, Node 24, `@solana/kit`): an agent wallet wrapper `guardedSign(tx)` that refuses to sign unless `lean-guard` accepts. An MCP server exposing `check_transaction` so any agent (Claude, GPT, an x402 agent) can call the guard before signing. Never signs anything itself.
5. **Demo** on a local validator (`solana-test-validator` or LiteSVM) and, if a funded devnet keypair exists, on devnet: an agent runs a script of five transactions: a normal swap-sized SOL transfer (accepted), an overspend (blocked by G2), an Approve to an unknown delegate (blocked by G3), a call to an unlisted program (blocked by G1), a transfer hidden in a malformed instruction (blocked by G4). Record the output and the transaction signatures for the accepted ones. A short screen recording or terminal capture for the announcement.
6. **Differential tests**: the decoder against `@solana/kit`'s own encoder on randomly built transactions (at least 1,000), and every policy rule against hand cases.

## Hard rules

- Never read Kay's keys, wallets, `.env` files or `C:\Users\kaylu\x402-keys\`. Generate throwaway keypairs per run for local/devnet tests; never save them in the repo.
- No mainnet transactions. Devnet only if a funded throwaway key is available; otherwise local validator only, and say so.
- Lean builds: local Lean only inside WSL, under a 5 GB memory cap, one Lean process at a time. This project is small; if a build needs more, use Colab (skill `colab-gpu`, CPU runtime).
- No "audited", "official", "endorsed" wording. No toly, Solana Foundation or Anza names or logos in repo material.
- Every count in README or PROOFS.md comes from a command run on the final commit.
- Commits: `git -c user.name=kaylum54 -c user.email=kaylum54@users.noreply.github.com commit`, message ends with `Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>`.

## Done when

- `lake build` green, axiom census printed per headline theorem, no forbidden tactics (script checks it).
- `node --test` green for the harness and differential tests.
- Demo log saved under `demo/` with the five verdicts.
- `PROOFS.md` (claims, tiers, not proven), `README.md` (what it is, how to run, threat model, limits), `RESULT.md` (what works, measured numbers, what is next).
