For [BRIEF.md](C:/Users/kaylu/Projects/lean-guard/BRIEF.md), today’s credible scope is **a proved checker for a restricted set of direct transfers**. The missing link is between accepted instruction syntax and actual asset loss.

**(1) Five likely drain routes and their closing rules**

1. **Token-account identity confusion.** SPL `Transfer` contains no mint; the source token-account address differs from its authority. An ATA address also does not establish its current authority. **Rule:** accept only `TransferChecked`, require registered source accounts and the agent’s authority, count every accepted transfer, and allowlist exact destination token-account addresses. Owner-based destinations require execution-state assumptions or enforcement. Prove `accept → every transfer has an approved (program, source, mint, destination) tuple`. [Account semantics](https://solana.com/developers/docs/tokens/basics/create-token-account), [transfer semantics](https://solana.com/developers/docs/tokens/basics/transfer-tokens).

2. **Loss outside transfer accounting.** A decoded `Burn` destroys holdings without increasing G2’s transfer sum. An allowed `Approve` grants future spending outside the guard; `SetAuthority` can surrender control. Token-2022 adds extension-dependent effects and hook CPIs. **Rule for today:** reject Token-2022, Burn, Approve, ApproveChecked, SetAuthority and CloseAccount outright. Prove `accept → none occurs`. Hooks do **not** automatically inherit the sender’s signer privileges; avoid claiming that exploit. [Delegation](https://solana.com/developers/docs/tokens/basics/approve-delegate), [hook restrictions](https://solana.com/developers/docs/tokens/extensions/transfer-hook-integration).

3. **CPI through an allowed program.** A recognized swap/router instruction can forward the agent’s signer and writable accounts into transfers invisible to G2. **Rule:** allow exact instruction variants with modeled effects; reject arbitrary routers today. Prove `accept → each instruction belongs to the supported effect model`, then bound those effects. Program-ID membership alone cannot close this. Upgradeable programs require explicit code-version assumptions. [CPI privileges](https://solana.com/developers/docs/core/cpi).

4. **Fee drain and repeated compliant transactions.** A writable agent fee payer pays even when execution fails. Capping CU price alone leaves CU limit and base fees outside G2; repeated individually capped transactions can empty the wallet. **Rule:** require payer index zero to be the agent and a writable signer; bound `SOL transfers + baseFee + ceil(price × effectiveCULimit / 10⁶)`. Atomically reserve that worst-case debit against a persistent session budget before signing. Prove both per-transaction and cumulative bounds. [Fee calculation](https://solana.com/developers/docs/core/fees/fee-structure).

5. **Parser/signing disagreement.** Header mistakes, account-index aliasing, unchecked extra accounts, or signing different bytes can invalidate every theorem. **Rule:** check header arithmetic and every index; reject duplicate keys and unsupported role aliases; validate instruction account layouts; consume the complete message; reject unknown versions/lookups. Sign the identical immutable message bytes checked, with no subsequent blockhash or instruction changes. Explicitly reject `AdvanceNonceAccount`; faithful G4 already excludes durable-nonce transactions. [Wire structure](https://solana.com/developers/docs/core/transactions/transaction-structure), [nonce detection](https://solana.com/developers/docs/core/transactions/durable-nonces).

**(2) What G1–G5 actually establish**

All acceptance implications G1–G4 hold for a checker that rejects everything. Negative controls do not eliminate that vacuity.

- **G1:** proves only **top-level** program membership. Correct wording: “Every top-level instruction resolves to an allowed program and supported instruction variant.”
- **G2:** bounds decoded transfer amounts per transaction. “Agent’s own accounts” needs a precise identity relation unavailable from message bytes alone. Correct wording: “Gross accepted transfer amounts, grouped by validated mint, stay within per-message caps.” Execution loss needs the additional semantics theorem below.
- **G3:** permits delegation to allowed addresses, with no stated allowance cap. Rename it “restricted authority operations,” or reject all authority-granting operations and prove their absence.
- **G4:** meaningful only against an independently specified supported wire language. State `accept → complete successful parse ∧ structural validity ∧ supported instructions ∧ no lookups`; a decoder returning an arbitrary model is insufficient.
- **G5:** `decode(encode i) = i` proves consistency with your encoder. It proves neither Solana compatibility nor checker acceptance. Add accepted-byte canonicality and independent runtime/SDK comparison. Include the **whole message**, not only instruction data.

**(3) Two additions worth a day**

- **Restricted execution soundness:** for direct SOL transfers plus modeled fees, prove  
  `check P b = accept ∧ decode b = m ∧ executes s m s′ → agentLoss(s,s′) ≤ P.solCap`,  
  including failed execution’s fee debit. State the execution model and fee assumptions explicitly.
- **Non-vacuous acceptance:** kernel-checked acceptance of a concrete nonzero permitted transfer, plus a theorem characterizing acceptance against a separately written policy predicate. This exposes accidental reject-all implementations and circular specifications.

**(4) Public overclaims**

Avoid “cannot drain,” “safe trading,” “fully verified Solana transactions,” or “the guard cannot be talked round” without stating key isolation and the trusted signing path. An advisory MCP check cannot enforce signing policy. A “swap-sized SOL transfer” demonstrates no swap safety.

Publish the exact supported subset, per-transaction scope, execution assumptions and trusted components. Decoder fuzzing and an axiom census support the evidence; neither proves runtime equivalence or security.

No files changed; no implementation, builds or transactions checked. Open risk: the proposed theorems currently leave execution effects and signer enforcement outside the proof.