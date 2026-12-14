import LeanGuard.Bytes

/-! Solana transaction / message model and the wire decoder. -/

namespace LeanGuard

/-- Why a transaction was rejected. -/
inductive Reason where
  | malformed            -- bytes do not parse as a transaction, or bytes left over
  | unsupportedVersion   -- versioned message other than v0
  | addressLookups       -- v0 message with address lookup tables (not supported, fail closed)
  | signatureCount       -- signature count differs from the header
  | header               -- header not exactly: one signer, writable, counts in range
  | feePayer             -- fee payer (key 0) is not the agent
  | duplicateKeys        -- an address appears twice in the key list
  | badIndex             -- program or account index out of range, or program is key 0
  | programNotAllowed    -- G1
  | unknownInstruction   -- G4: allowlisted program, data is not a known instruction
  | token2022Unsupported -- Token-2022 instructions are decoded but not accepted in v0
  | forbiddenInstruction -- G3: Transfer (unchecked), Burn, Approve(Checked), SetAuthority, CloseAccount
  | badAccounts          -- known instruction with an unexpected account list
  | notAgentAuthority    -- source / authority is not the agent
  | unknownSource        -- TransferChecked from a (source, mint) pair the policy does not register
  | destinationNotAllowed
  | cuPriceTooHigh
  | duplicateComputeBudget -- more than one SetComputeUnitLimit or SetComputeUnitPrice
  | overSpend            -- G2 (SOL includes the worst-case fee)
  deriving DecidableEq, Repr

structure Header where
  numSig : Nat
  numROSigned : Nat
  numROUnsigned : Nat
  deriving DecidableEq, Repr

/-- A compiled instruction: indexes into the key list plus raw data. -/
structure CIx where
  progIdx : Nat
  accts : List Nat
  data : Bytes
  deriving DecidableEq, Repr

structure Msg where
  versioned : Bool
  header : Header
  keys : List Pubkey
  blockhash : Bytes
  ixs : List CIx
  deriving DecidableEq, Repr

def need {α} (o : Option α) (r : Reason := .malformed) : Except Reason α :=
  match o with
  | some a => .ok a
  | none => .error r

def readKeys : Nat → Bytes → Option (List Pubkey × Bytes)
  | 0, r => some ([], r)
  | n + 1, r => do
    let (k, r) ← takeN 32 r
    let (ks, r) ← readKeys n r
    pure (k :: ks, r)

def readIx (r : Bytes) : Option (CIx × Bytes) := do
  let (p, r) ← readLE 1 r
  let (na, r) ← decCompact r
  let (as, r) ← takeN na r
  let (nd, r) ← decCompact r
  let (d, r) ← takeN nd r
  pure ({ progIdx := p, accts := as.map UInt8.toNat, data := d }, r)

def readIxs : Nat → Bytes → Option (List CIx × Bytes)
  | 0, r => some ([], r)
  | n + 1, r => do
    let (ix, r) ← readIx r
    let (ixs, r) ← readIxs n r
    pure (ix :: ixs, r)

/-- The v0 tail: the lookup-table count must be compact-u16 zero and nothing may follow. -/
def lookupsTail (r : Bytes) : Except Reason Unit :=
  match decCompact r with
  | some (0, []) => .ok ()
  | some (0, _ :: _) => .error .malformed
  | some (_ + 1, _) => .error .addressLookups
  | none => .error .malformed

def decodeMessage (b : Bytes) : Except Reason Msg := do
  let (versioned, r) ← match b with
    | [] => Except.error Reason.malformed
    | b0 :: r =>
      if b0 < 0x80 then pure (false, b)
      else if b0 = 0x80 then pure (true, r)
      else Except.error Reason.unsupportedVersion
  let (s, r) ← need (readLE 1 r)
  let (ros, r) ← need (readLE 1 r)
  let (rou, r) ← need (readLE 1 r)
  let (nk, r) ← need (decCompact r)
  let (keys, r) ← need (readKeys nk r)
  let (bh, r) ← need (takeN 32 r)
  let (ni, r) ← need (decCompact r)
  let (ixs, r) ← need (readIxs ni r)
  if versioned then lookupsTail r
  else if r ≠ [] then Except.error Reason.malformed
  pure { versioned, header := ⟨s, ros, rou⟩, keys, blockhash := bh, ixs }

/-- A full transaction: compact-u16 signature count, 64-byte signatures, message. -/
def decodeTx (b : Bytes) : Except Reason Msg := do
  let (ns, r) ← need (decCompact b)
  let (_, r) ← need (takeN (64 * ns) r)
  let m ← decodeMessage r
  if ns ≠ m.header.numSig then Except.error Reason.signatureCount
  pure m

end LeanGuard
