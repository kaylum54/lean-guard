# Lean Guard roadmap

Lean Guard sits between an agent and its key. Each step below widens what it can check while keeping the same rule: the compiled Lean checker decides, and every claim has a theorem and a "Not proven" line.

## v0 (9b91a2e)
Direct SOL and SPL `TransferChecked` payments to allowed addresses, a per-transaction cap including the fee, compute-budget limits, everything else rejected. MCP tool and `guardedSign`.

## v1: trade on our AMM with a proved price bound
The guard decodes the AMM's `buy` and `sell` and accepts them only when the transaction's own `min_out` is at least what the AMM's ledger function gives for the current reserves, minus the agent's slippage setting. The AMM's ledger maths is already written in Lean (M01 to M03), so the guard can import that function instead of re-implementing it: one definition, proved once, used by the program and by the guard.

Example: an agent asked to "buy 0.2 SOL of the new launch" builds a buy with `min_out = 0`. The guard rejects it (`slippage_unbounded`) before the key signs. A prompt-injected "max slippage" never reaches the chain.

## v2: budgets across transactions
A session budget: per-mint caps over a time window, stored beside the key and updated only by accepted transactions, with a theorem that the sum over any accepted sequence stays under the budget.

Example: an agent with a 2 SOL daily budget sends ten 0.19 SOL payments; the eleventh is rejected (`budget_exhausted`) even though it is under the per-transaction cap.

## v3: our own money goes through it (partly done)
Lean Directory's bounty payouts (x402 rail and the mainnet escrow) are signed by an agent. That agent signs only through Lean Guard, with a policy naming the escrow program and the winner's address from the bounty record. Every payout receipt on /fund records the guard verdict and the commit it ran.

Done: the escrow decoder (all six instructions), payout records in the policy, G6 (a release pays only the recorded payee, at most the recorded reward) and G7 (no other escrow instruction), tested on the program's 4 mainnet transactions. Left: apply `integrations/x402-sign.md` to the keeper's release path in leansvm, record the verdict on /fund, and the x402 rail (Token-2022 `TransferChecked` under a delegate, rejected today as `token2022_unsupported`).

Launchpad and staking follow the same pattern: creator agents and reward claim agents get policies scoped to the launch-pool and staking programs.

## v4: proof-required signing
A policy can say "sign only for programs whose listing on lean.directory proves property P at the deployed bytes, with the upgrade authority removed". The guard checks a signed listing receipt before accepting. A program whose proofs fall short of the property the agent asked for is refused, including our own AMM until its bytecode proofs cover the instruction.

## v5: from accepted to what actually happens
Today's biggest "Not proven" line: no theorem says an accepted transaction moves exactly the decoded balances on chain. Our Lean Solana runtime (lean-validator) already models the sBPF interpreter, ELF loading, account serialization and is building the System Program (M1 T30). Once the System and Token programs are modelled, the guard's G2 becomes a statement about balances after execution, not about decoded fields.

## Always on
- claims-check runs on every release; its first run found and closed a gap in v0 (G4c).
- Differential runs against real mainnet transactions on each release, mismatches published.
- Anyone can open an issue with a user story; fixes and credits land in public.
