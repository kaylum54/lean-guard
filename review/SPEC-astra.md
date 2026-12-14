[BRIEF.md](C:/Users/kaylu/Projects/lean-guard/BRIEF.md) supports a credible **proved policy checker for a restricted transaction subset**. Its current theorems do not establish that accepted transactions cannot drain a wallet.

**1. Five likely bypass routes and the rules that close them**

1. **Token-account identity confusion.** Count only transfers whose source equals the wallet key, and ordinary token-account debits disappear from accounting. Unchecked `Transfer` contains no mint; an ATA address does not establish its current token authority.  
   **Rule:** resolve every source/destination to `(token program, mint, token authority)` using validated account state; reject unresolved accounts. Require matching mints and authorized destinations; sum every debit in integer base units. Prefer `TransferChecked`, but it does not prove destination ownership. The execution theorem must assume those state facts hold at execution. A bytes-only checker must instead use explicit account-address policies and make narrower claims. [Token-account semantics](https://solana.com/developers/docs/tokens/basics/create-token-account)

2. **CPI through trusted programs, including Token-2022 hooks.** A top-level program allowlist does not constrain its nested effects; forwarded signer/writable privileges can authorize debits. Token-2022 introduces additional execution and authority semantics.  
   **Rule for today:** accept only explicitly supported System/SPL operations; reject arbitrary routers and all Token-2022 instructions until extension semantics are modeled. Prove `accept → every instruction belongs to this closed effect language`. Hooks do **not** automatically inherit the sender’s signing privilege, so avoid claiming that simplistic exploit. [CPI privileges](https://solana.com/developers/docs/core/cpi), [hook restrictions](https://solana.com/developers/docs/tokens/extensions/transfer-hook)

3. **Loss without a counted transfer.** `Burn` destroys value; `Approve` creates future spending power; `SetAuthority` can surrender an entire account; closing wrapped SOL releases its balance. An allowlisted recipient does not bound these effects.  
   **Rule:** reject Burn, Approve/ApproveChecked, every SetAuthority variant, and CloseAccount in v0. Prove their absence, including authority-removal cases. Supporting exceptions requires separate amount and authority-transition semantics. Existing delegates remain an explicit precondition; Token-2022 permanent delegates can act without this signer. [Permanent-delegate authority](https://solana.com/developers/docs/tokens/extensions/permanent-delegate)

4. **Parser/account-index disagreement or signing different bytes.** Misresolved indices, incorrect header privileges, skipped instructions, overflow, or mutation after checking make the proof describe something other than the signed transaction.  
   **Rule:** consume the complete message; validate header inequalities, all indices, exact instruction shapes and supported versions; conservatively reject duplicate account keys and unsupported role aliases. Resolve roles by public key and count every instruction occurrence. Sum in `Nat` or checked arithmetic. Require `signedMessageBytes = checkedMessageBytes`; parsing errors, subprocess failure and malformed verdicts must refuse signing. [Message structure](https://solana.com/developers/docs/core/transactions/transaction-structure)

5. **Fees and repeated authorizations exhaust SOL.** Zero-transfer transactions still incur fees; a price cap alone omits requested CU limits and base fees. Repeated individually compliant transactions defeat any implied session budget. Durable nonces allow delayed execution.  
   **Rule:** require key 0 to be the agent and a writable signer; bound `baseFee + ceil(CUprice × CUlimit / 10⁶)` and include it in SOL exposure, including failed execution. Restrict payer use to modeled effects. Atomically reserve cumulative budgets before signing if claiming session protection. Reject nonce instructions; correctly implemented G4 already excludes them. Nonces enable delayed submission, not unlimited replay. [Fees](https://solana.com/developers/docs/core/fees/fee-structure), [nonces](https://solana.com/developers/cookbook/transactions/durable-nonces)

**2. G1–G5: what they actually establish**

All of **G1–G4 hold for an always-reject checker**. Negative controls do not remove that vacuity.

| Claim | Corrected statement |
|---|---|
| **G1 allowlist** | Acceptance implies every **resolved top-level** program ID is allowed. No claim about CPI unless separately modeled. |
| **G2 spend cap** | Acceptance bounds the sum of **decoded transfer amounts attributed using specified account facts**, per transaction. Actual balance-loss bounds require execution semantics, fees and every other permitted debit effect. |
| **G3 no delegation** | Currently proves only “no listed opcode names an unapproved target.” Rename it accordingly, or reject all delegation/authority changes to justify “no new delegation.” It says nothing about existing approvals. |
| **G4 fail closed** | Acceptance implies complete parsing, structurally valid indices/header, supported version, no lookups, and supported instruction schemas. Defining “malformed” as “our decoder rejects” would make this circular. |
| **G5 round trip** | `WellFormed i → decode(encode i) = some i` establishes encoder/decoder consistency over representable values. Add successful-decode soundness against an independently specified wire grammar. Two mutually wrong codecs can round-trip perfectly. |

**No headline theorem currently covers destination authorization, fee limits or fee-payer identity.** Add them to the main acceptance-soundness statement.

**3. Two worthwhile additions achievable in a day**

- **Restricted execution soundness:** start with SOL transfers plus Compute Budget. Prove, by induction over instructions, that modeled execution of an accepted message loses at most the transfer sum plus bounded fees, and credits only approved destinations. State runtime-correspondence assumptions explicitly.
- **Constructive non-vacuity:** prove a parameterized family of nonzero, within-cap transfers is accepted, including the exact cap boundary. Pair it with rejection above the boundary. This is stronger evidence than rejection examples alone.

**4. Public-post overclaims**

“The guard cannot be talked round” requires exclusive control of signing and protected policy configuration. An optional MCP check provides neither. “Cannot drain,” “verified DeFi,” and general swap protection exceed these statements; the proposed SOL-transfer demo is not a swap. A malformed instruction already rejected by Solana is weak security evidence.

Describe the result as **Lean-proved acceptance properties for a documented transaction subset**. List the signer integration, compiler/runtime and account-state assumptions outside the proof. An axiom census and 1,000 differential cases do not establish those connections.

Read-only review; no files changed, builds run or implementation inspected. The principal open risk is the gap between decoded-message properties and effects of the transaction actually signed and executed.