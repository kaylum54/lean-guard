import LeanGuard.Instr
import LeanGuard.Message

/-! The policy and the checker `check : Policy → Bytes → Verdict`.

v0 accepts a closed set of effects only (after the Sol / Astra spec reviews):
System `Transfer`, classic SPL Token `TransferChecked` from a registered (source, mint) pair,
and Compute Budget `SetComputeUnitLimit` / `SetComputeUnitPrice`. Every other decoded op
(unchecked Transfer, Burn, Approve, ApproveChecked, SetAuthority, CloseAccount) and every
Token-2022 instruction is rejected. -/

namespace LeanGuard

inductive Asset where
  | sol
  | token (mint : Pubkey)
  deriving DecidableEq, Repr

/-- One recorded escrow payout (the bounty's record): which escrow may pay, to whom, at most how much, and the
escrow account's data as read from chain by the caller (480 bytes; vault at 68, reward amount u64 at 312). -/
structure Payout where
  escrow : Pubkey
  /-- The payout wallet (release data bytes 32..64), and its token account (release account 5). -/
  payTo : Pubkey
  payToAccount : Pubkey
  /-- Most the record allows. The escrow pays the amount fixed in its own data at `open`. -/
  amount : Nat
  escrowData : Bytes
  deriving Repr

structure Policy where
  /-- The agent's key: must be the only signer and the (writable) fee payer. -/
  agent : Pubkey
  /-- Program allowlist (G1). Only programs with a decoder can pass G4. -/
  programs : List Pubkey
  /-- Lamport cap per transaction: SOL transferred out plus the worst-case fee (G2). -/
  solCap : Nat
  /-- Per-mint caps in base units (G2). A mint with no entry has cap 0. -/
  tokenCaps : List (Pubkey × Nat)
  /-- Registered (source token account, mint) pairs the agent may spend from. -/
  tokenAccounts : List (Pubkey × Pubkey)
  /-- Exact addresses that may receive SOL (wallets) or tokens (token accounts). -/
  destinations : List Pubkey
  /-- Max compute-unit price in micro-lamports. -/
  maxCuPrice : Nat
  /-- Recorded escrow payouts (G6). Without one, no escrow instruction is accepted. -/
  payouts : List Payout := []
  deriving Repr

def Policy.cap (p : Policy) : Asset → Nat
  | .sol => p.solCap
  | .token m => (p.tokenCaps.lookup m).getD 0

inductive Verdict where
  | accept
  | reject (r : Reason)
  deriving DecidableEq, Repr

def progOf (m : Msg) (ix : CIx) : Pubkey := m.keys.getD ix.progIdx []
def acctsOf (m : Msg) (ix : CIx) : List Pubkey := ix.accts.map (m.keys.getD · [])
/-- The decoded op of an instruction, if its program has a decoder and the data parses. -/
def opOf (m : Msg) (ix : CIx) : Option Op := (kindOf (progOf m ix)).bind (decodeOp · ix.data)

/-- Ops that grant authority or destroy / release value outside transfer accounting. -/
def Op.forbidden : Op → Bool
  | .tokTransfer _ | .tokApprove _ | .tokApproveChecked _ _ | .tokSetAuthority _ _
  | .tokClose | .tokBurn _ => true
  | .esc (.release _ _ _ _ _) => false
  | .esc _ => true -- open, commit, withdraw, close_commitment, rotate_attestor (G7)
  | _ => false

/-- Vault and reward amount from an escrow account's data, if it has the escrow length. -/
def escrowVaultAmount (d : Bytes) : Option (Pubkey × Nat) :=
  if d.length = 480 then some ((d.drop 68).take 32, decLE ((d.drop 312).take 8)) else none

/-- A release's accounts [escrow, commitment, committer, vault, mint, payout token account, token program,
verifier] and payout wallet match record `r`, and the recorded escrow's reward is at most `r.amount`. -/
def releaseOk (r : Payout) (payout : Pubkey) : List Pubkey → Bool
  | [e, _, _, v, _, t, tp, _] =>
    match escrowVaultAmount r.escrowData with
    | some (v', amt) => decide (e = r.escrow ∧ payout = r.payTo ∧ t = r.payToAccount ∧
        tp = token2022Program ∧ v' = v ∧ amt ≤ r.amount)
    | none => false
  | _ => false

/-- Per-instruction rules on the resolved account list. Exact account counts:
no multisig signer lists and no extra accounts. -/
def ruleCheck (p : Policy) : Op → List Pubkey → Option Reason
  | .sysTransfer _, [f, t] =>
    if f ≠ p.agent then some .notAgentAuthority
    else if t ∉ p.destinations then some .destinationNotAllowed else none
  | .tokTransferChecked _ _, [s, mint, d, a] =>
    if a ≠ p.agent then some .notAgentAuthority
    else if (s, mint) ∉ p.tokenAccounts then some .unknownSource
    else if d ∉ p.destinations then some .destinationNotAllowed else none
  | .cuLimit _, [] => none
  | .cuPrice n, [] => if n > p.maxCuPrice then some .cuPriceTooHigh else none
  | .esc (.release _ payout _ _ _), accts =>
    if p.payouts.any (releaseOk · payout accts) then none else some .payoutMismatch
  | op, _ => if op.forbidden then some .forbiddenInstruction else some .badAccounts

def ixCheck (p : Policy) (m : Msg) (ix : CIx) : Option Reason :=
  if ¬ (0 < ix.progIdx ∧ ix.progIdx < m.keys.length ∧ ∀ a ∈ ix.accts, a < m.keys.length) then
    some .badIndex
  else if progOf m ix ∉ p.programs then some .programNotAllowed
  else match opOf m ix with
    | none => some .unknownInstruction
    | some op =>
      if progOf m ix = token2022Program then some .token2022Unsupported
      else ruleCheck p op (acctsOf m ix)

/-- Value moved out of the agent's accounts by one decoded op. -/
def spendOf : Op → List Pubkey → Option (Asset × Nat)
  | .sysTransfer n, _ => some (.sol, n)
  | .tokTransferChecked n _, _ :: mint :: _ => some (.token mint, n)
  | _, _ => none

def spends (m : Msg) : List (Asset × Nat) :=
  m.ixs.filterMap fun ix => (opOf m ix).bind (spendOf · (acctsOf m ix))

/-- Total of asset `a` moved out by the transaction's decoded transfers. -/
def spent (m : Msg) (a : Asset) : Nat :=
  (((spends m).filter (·.1 = a)).map (·.2)).sum

def ops (m : Msg) : List Op := m.ixs.filterMap (opOf m)
def cuPriceOf (m : Msg) : Option Nat := (ops m).findSome? fun | .cuPrice n => some n | _ => none
def cuLimitOf (m : Msg) : Option Nat := (ops m).findSome? fun | .cuLimit n => some n | _ => none

/-- Worst-case fee in lamports: 5000 per signature plus ceil(price × limit / 10⁶).
Without an explicit limit, 200k CU per non-Compute-Budget instruction (an over-estimate);
the runtime caps the limit at 1.4M. -/
def feeOf (m : Msg) : Nat :=
  let nonCb := (m.ixs.filter fun ix => progOf m ix ≠ computeBudgetProgram).length
  let limit := min 1400000 ((cuLimitOf m).getD (200000 * nonCb))
  5000 * m.header.numSig + ((cuPriceOf m).getD 0 * limit + 999999) / 1000000

def capsOk (p : Policy) (m : Msg) : Bool :=
  spent m .sol + feeOf m ≤ p.solCap ∧ (spends m).all fun e => spent m e.1 ≤ p.cap e.1

def headerOk (m : Msg) : Prop :=
  m.header.numSig = 1 ∧ m.header.numROSigned = 0 ∧ 1 + m.header.numROUnsigned ≤ m.keys.length

instance (m : Msg) : Decidable (headerOk m) := by unfold headerOk; infer_instance

def cbUnique (m : Msg) : Bool :=
  ((ops m).filter fun | .cuPrice _ => true | _ => false).length ≤ 1 ∧
  ((ops m).filter fun | .cuLimit _ => true | _ => false).length ≤ 1

def checkMsg (p : Policy) (m : Msg) : Verdict :=
  if ¬ headerOk m then .reject .header
  else if m.keys.head? ≠ some p.agent then .reject .feePayer
  else if ¬ m.keys.Nodup then .reject .duplicateKeys
  else match m.ixs.findSome? (ixCheck p m) with
    | some r => .reject r
    | none =>
      if ¬ cbUnique m then .reject .duplicateComputeBudget
      else if capsOk p m then .accept else .reject .overSpend

def check (p : Policy) (b : Bytes) : Verdict :=
  match decodeTx b with
  | .error r => .reject r
  | .ok m => checkMsg p m

end LeanGuard
