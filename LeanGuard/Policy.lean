import LeanGuard.Instr
import LeanGuard.Message
import LeanGuard.Sha256

/-! The policy and the checker `check : Policy → Bytes → Verdict`.

It accepts a closed set of effects only: System `Transfer`; SPL Token or Token-2022 `TransferChecked` from a
registered (source, mint) pair; Compute Budget `SetComputeUnitLimit` / `SetComputeUnitPrice`; Memo signed by the agent
only; and, each only as an exact recorded intent, Token or Token-2022 `BurnChecked`, associated token account
`CreateIdempotent`, and the bounty escrow's `release` and `commit`; each record authorizes at most one instruction. Every other decoded op (unchecked Transfer, unchecked
Burn, Approve, ApproveChecked, SetAuthority, CloseAccount; escrow open, withdraw, close_commitment, rotate_attestor) and
every instruction without a decoder is rejected. -/

namespace LeanGuard

inductive Asset where
  | sol
  | token (mint : Pubkey)
  deriving DecidableEq, Repr

/-- One recorded escrow payout (the bounty's record): which escrow may pay, to whom, at most how much, and the
escrow account's data as read from chain by the caller (480 bytes; mint at 36, vault at 68, verifier at 248, reward
amount u64 at 312). -/
structure Payout where
  escrow : Pubkey
  /-- The commitment account the release reveals (`find_program_address(["commit", escrow, hash])`, recorded: the guard
  cannot check that an address is off the ed25519 curve), and its committer, who gets the commitment's rent and bond. -/
  commitment : Pubkey
  committer : Pubkey
  /-- The payout wallet (release data bytes 32..64), and its token account (release account 5). -/
  payTo : Pubkey
  payToAccount : Pubkey
  /-- Most the record allows. The escrow pays the amount fixed in its own data at `open`. -/
  amount : Nat
  escrowData : Bytes
  deriving Repr

/-- One recorded burn: exactly `amount` of `mint` from `account`, the agent as authority (owner or delegate). -/
structure Burn where
  account : Pubkey
  mint : Pubkey
  amount : Nat
  deriving Repr

/-- One recorded associated token account the agent may create (and pay rent for): `ata` of `owner` for `mint`.
That `ata` is the derived address is the caller's (the ATA program checks it and fails otherwise). -/
structure Ata where
  ata : Pubkey
  owner : Pubkey
  mint : Pubkey
  /-- The account's data length, which the mint's extensions set (Token-2022 with a transfer fee: 182). -/
  size : Nat
  deriving Repr

/-- One recorded escrow commit: the commitment must be `sha256(proofHash ‖ payTo ‖ salt)` for escrow `escrow`, whose data
(as read from chain by the caller) gives the bond the commit locks. -/
structure Commit where
  escrow : Pubkey
  payTo : Pubkey
  proofHash : Bytes
  salt : Bytes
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
  /-- A fee payer other than the agent (an x402 facilitator, a sponsor): it signs first and pays the fee; the agent
  signs second. `none`: the agent is the only signer and the fee payer. -/
  feePayer : Option Pubkey := none
  burns : List Burn := []
  atas : List Ata := []
  commits : List Commit := []
  deriving Repr

/-- The transaction's signers in order: the fee payer, then the agent (or the agent alone). -/
def Policy.signers (p : Policy) : List Pubkey :=
  match p.feePayer with
  | none => [p.agent]
  | some f => [f, p.agent]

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
  | .esc (.release _ _ _ _ _) | .esc (.commit _) => false
  | .esc _ => true -- open, withdraw, close_commitment, rotate_attestor (G7)
  | _ => false

/-- Vault and reward amount from an escrow account's data, if it has the escrow length. -/
def escrowVaultAmount (d : Bytes) : Option (Pubkey × Nat) :=
  if d.length = 480 then some ((d.drop 68).take 32, decLE ((d.drop 312).take 8)) else none

/-- The bond an escrow's commit locks (u64 at 336), if the data has the escrow length. -/
def escrowBond (d : Bytes) : Option Nat :=
  if d.length = 480 then some (decLE ((d.drop 336).take 8)) else none

/-- Rent of an associated token account of `size` bytes: (128 + size) × 6960 lamports, at least the 170 bytes of a
Token-2022 account with the ImmutableOwner extension the ATA program adds (2,074,080). -/
def ataRent (size : Nat) : Nat := (128 + max 170 size) * 6960
/-- Rent of the escrow's 130-byte commitment account: (128 + 130) × 6960 lamports. -/
def commitRent : Nat := 1795680

/-- A commit's commitment hash and escrow match record `c`, whose escrow data gives a bond. -/
def commitOk (c : Commit) (h e : Pubkey) : Bool :=
  decide (e = c.escrow ∧ h = sha256 (c.proofHash ++ c.payTo ++ c.salt)) && (escrowBond c.escrowData).isSome

def burnOk (a : Nat) (acct mint : Pubkey) (x : Burn) : Bool := decide (x.account = acct ∧ x.mint = mint ∧ x.amount = a)
def ataOk (ata owner mint : Pubkey) (x : Ata) : Bool := decide (x.ata = ata ∧ x.owner = owner ∧ x.mint = mint)

/-- The 32-byte key at offset `o` of account data. -/
def keyAt (d : Bytes) (o : Nat) : Pubkey := (d.drop o).take 32

/-- A release's accounts [escrow, commitment, committer, vault, mint, payout token account, token program,
verifier] and payout wallet match record `r`: the escrow's own mint (36) and verifier (248) from the recorded data, and
the recorded escrow's reward is at most `r.amount`. -/
def releaseOk (r : Payout) (payout : Pubkey) : List Pubkey → Bool
  | [e, c, k, v, mint, t, tp, ver] =>
    match escrowVaultAmount r.escrowData with
    | some (v', amt) => decide (e = r.escrow ∧ c = r.commitment ∧ k = r.committer ∧ payout = r.payTo ∧
        t = r.payToAccount ∧ tp = token2022Program ∧ v' = v ∧ mint = keyAt r.escrowData 36 ∧
        ver = keyAt r.escrowData 248 ∧ amt ≤ r.amount)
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
  | .esc (.commit h), [k, e, _, s, att] =>
    if k ≠ p.agent ∨ att ≠ p.agent then some .notAgentAuthority
    else if s ≠ systemProgram then some .badAccounts
    else if p.commits.any (commitOk · h e) then none else some .commitMismatch
  | .tokBurnChecked a _, [acct, mint, auth] =>
    if auth ≠ p.agent then some .notAgentAuthority
    else if p.burns.any (burnOk a acct mint) then none else some .burnMismatch
  | .ataCreateIdempotent, [payer, ata, owner, mint, s, tp] =>
    if payer ≠ p.agent then some .notAgentAuthority
    else if s ≠ systemProgram ∨ ¬ (tp = tokenProgram ∨ tp = token2022Program) then some .badAccounts
    else if p.atas.any (ataOk ata owner mint) then none else some .ataMismatch
  | .memo _, accts => if accts.all (· = p.agent) then none else some .notAgentAuthority
  | op, _ => if op.forbidden then some .forbiddenInstruction else some .badAccounts

def ixCheck (p : Policy) (m : Msg) (ix : CIx) : Option Reason :=
  if ¬ (0 < ix.progIdx ∧ ix.progIdx < m.keys.length ∧ ∀ a ∈ ix.accts, a < m.keys.length) then
    some .badIndex
  else if progOf m ix ∉ p.programs then some .programNotAllowed
  else match opOf m ix with
    | none => some .unknownInstruction
    | some op => ruleCheck p op (acctsOf m ix)

/-- Value moved out of (or locked or destroyed from) the agent's accounts by one decoded op: transfers, burns, the
rent of an account the agent creates, and a commit's bond plus its commitment's rent. -/
def spendOf (p : Policy) : Op → List Pubkey → Option (Asset × Nat)
  | .sysTransfer n, _ => some (.sol, n)
  | .tokTransferChecked n _, _ :: mint :: _ => some (.token mint, n)
  | .tokBurnChecked n _, _ :: mint :: _ => some (.token mint, n)
  | .ataCreateIdempotent, [_, ata, owner, mint, _, _] =>
    -- the largest recorded size among the records this create matches
    some (.sol, ((p.atas.filter (ataOk ata owner mint)).map (ataRent ·.size)).foldl max 0)
  | .esc (.commit h), _ :: e :: _ =>
    -- the largest bond among the records this commit matches, not the first record on the escrow
    some (.sol, commitRent + ((p.commits.filter (commitOk · h e)).map fun c => (escrowBond c.escrowData).getD 0).foldl max 0)
  | _, _ => none

/-- `l` without its first element satisfying `f`; `none` if no element does. -/
def takeOne {α} (f : α → Bool) : List α → Option (List α)
  | [] => none
  | x :: xs => if f x then some xs else (takeOne f xs).map (x :: ·)

/-- G10: the policy left once `ix` has used up the first record it matches; `none` if no unused record matches. The
records of one kind that match an instruction are exactly those with its key (burn: account, mint, amount; ATA: ata,
owner, mint; commit: escrow, hash; release: escrow, commitment, committer, payee, token account, vault, mint, verifier), so taking the first loses nothing. -/
def useRecord (m : Msg) (p : Policy) (ix : CIx) : Option Policy :=
  match opOf m ix, acctsOf m ix with
  | some (.tokBurnChecked a _), [acct, mint, _] => (takeOne (burnOk a acct mint) p.burns).map ({ p with burns := · })
  | some .ataCreateIdempotent, [_, ata, owner, mint, _, _] =>
    (takeOne (ataOk ata owner mint) p.atas).map ({ p with atas := · })
  | some (.esc (.commit h)), [_, e, _, _, _] => (takeOne (commitOk · h e) p.commits).map ({ p with commits := · })
  | some (.esc (.release _ payout _ _ _)), accts =>
    (takeOne (releaseOk · payout accts) p.payouts).map ({ p with payouts := · })
  | _, _ => some p

/-- G10: each recorded burn, ATA, commit and payout authorizes at most one instruction of the transaction. -/
def recordsOk (p : Policy) (m : Msg) : Bool := (m.ixs.foldlM (useRecord m) p).isSome

def spends (p : Policy) (m : Msg) : List (Asset × Nat) :=
  m.ixs.filterMap fun ix => (opOf m ix).bind (spendOf p · (acctsOf m ix))

/-- Total of asset `a` moved out by the transaction's decoded effects. -/
def spent (p : Policy) (m : Msg) (a : Asset) : Nat :=
  (((spends p m).filter (·.1 = a)).map (·.2)).sum

def ops (m : Msg) : List Op := m.ixs.filterMap (opOf m)
def cuPriceOf (m : Msg) : Option Nat := (ops m).findSome? fun | .cuPrice n => some n | _ => none
def cuLimitOf (m : Msg) : Option Nat := (ops m).findSome? fun | .cuLimit n => some n | _ => none

/-- Worst-case fee in lamports: 5000 per signature plus ceil(price × limit / 10⁶).
Without an explicit limit, 200k CU per instruction, Compute Budget included (an over-estimate: the runtime
allocates 3,000 per builtin and 200,000 per other instruction); the runtime caps the limit at 1.4M. -/
def feeOf (m : Msg) : Nat :=
  let limit := min 1400000 ((cuLimitOf m).getD (200000 * m.ixs.length))
  5000 * m.header.numSig + ((cuPriceOf m).getD 0 * limit + 999999) / 1000000

def capsOk (p : Policy) (m : Msg) : Bool :=
  spent p m .sol + feeOf m ≤ p.solCap ∧ (spends p m).all fun e => spent p m e.1 ≤ p.cap e.1

/-- Exactly the policy's signers; the fee payer (key 0) writable; only the last signer may be read-only. -/
def headerOk (p : Policy) (m : Msg) : Bool :=
  decide (m.header.numSig = p.signers.length ∧ m.header.numROSigned + 1 ≤ p.signers.length ∧
    p.signers.length + m.header.numROUnsigned ≤ m.keys.length)

/-- The first keys are the policy's signers, in order, and distinct. -/
def signersOk (p : Policy) (m : Msg) : Bool :=
  decide (m.keys.take p.signers.length = p.signers ∧ p.signers.Nodup)

def cbUnique (m : Msg) : Bool :=
  ((ops m).filter fun | .cuPrice _ => true | _ => false).length ≤ 1 ∧
  ((ops m).filter fun | .cuLimit _ => true | _ => false).length ≤ 1

def checkMsg (p : Policy) (m : Msg) : Verdict :=
  if ¬ headerOk p m then .reject .header
  else if ¬ signersOk p m then .reject .feePayer
  else if ¬ m.keys.Nodup then .reject .duplicateKeys
  else match m.ixs.findSome? (ixCheck p m) with
    | some r => .reject r
    | none =>
      if ¬ recordsOk p m then .reject .intentReused
      else if ¬ cbUnique m then .reject .duplicateComputeBudget
      else if capsOk p m then .accept else .reject .overSpend

def check (p : Policy) (b : Bytes) : Verdict :=
  match decodeTx b with
  | .error r => .reject r
  | .ok m => checkMsg p m

end LeanGuard
