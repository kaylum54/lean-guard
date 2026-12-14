import LeanGuard.Bytes

/-! The instructions the policy understands, their wire layouts, a decoder and an encoder. -/

namespace LeanGuard

def systemProgram : Pubkey := List.replicate 32 0
def tokenProgram : Pubkey :=
  [6,221,246,225,215,101,161,147,217,203,225,70,206,235,121,172,28,180,133,237,95,91,55,145,58,140,245,133,126,255,0,169]
def token2022Program : Pubkey :=
  [6,221,246,225,238,117,143,222,24,66,93,188,228,108,205,218,182,26,252,77,131,185,13,39,254,189,249,40,216,161,139,252]
def computeBudgetProgram : Pubkey :=
  [3,6,70,111,229,33,23,50,255,236,173,186,114,195,155,231,188,140,229,187,197,247,18,107,44,67,155,58,64,0,0,0]
/-- Lean Directory's bounty escrow on mainnet, VgcGtHzPR83hQ9Fq1BL3zDtq9M5SXoMEhhtBgnuTbRA
(source: leansvm programs/bounty-escrow/src/lib.rs). The decoder below is for this program's layout only. -/
def escrowProgram : Pubkey :=
  [7,89,12,57,169,149,116,159,148,205,28,100,150,75,216,94,1,43,56,107,90,147,132,217,157,32,40,204,178,175,8,113]

/-- The Associated Token Account program, ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL. -/
def ataProgram : Pubkey :=
  [140,151,37,143,78,36,137,241,187,61,16,41,20,142,13,131,11,90,19,153,218,255,16,132,4,142,123,216,219,233,248,89]
/-- The Memo program v2, MemoSq4gqABAXKb96qnH8TysNcWxMyWCqXgDLGmfcHr. -/
def memoProgram : Pubkey :=
  [5,74,83,90,153,41,33,6,77,36,232,113,96,218,56,124,124,53,181,221,188,146,187,129,228,31,168,64,65,5,68,141]

/-- Programs with a decoder. Any other program id has no decoder, so any
instruction to it is rejected (fail closed). -/
inductive Kind where
  | system | token | computeBudget | escrow | ata | memo
  deriving DecidableEq, Repr

def kindOf (prog : Pubkey) : Option Kind :=
  if prog = systemProgram then some .system
  else if prog = tokenProgram ∨ prog = token2022Program then some .token
  else if prog = computeBudgetProgram then some .computeBudget
  else if prog = escrowProgram then some .escrow
  else if prog = ataProgram then some .ata
  else if prog = memoProgram then some .memo
  else none

/-- The escrow program's six instructions (first data byte is the tag, `process_instruction`). -/
inductive EscOp where
  | openEscrow (args : Bytes)                                   -- tag 0, 284 bytes of arguments
  | commit (hash : Pubkey)                                      -- tag 1
  | release (proofHash payout salt : Pubkey) (proof pv : Bytes) -- tag 2, the payout
  | withdraw                                                    -- tag 3, refund / sweep to the authority
  | closeCommitment                                             -- tag 4
  | rotateAttestor (attestor : Pubkey)                          -- tag 5
  deriving DecidableEq, Repr

/-- Decoded instructions. Token and Token-2022 share these layouts. -/
inductive Op where
  | sysTransfer (lamports : Nat)
  | tokTransfer (amount : Nat)
  | tokTransferChecked (amount decimals : Nat)
  | tokApprove (amount : Nat)
  | tokApproveChecked (amount decimals : Nat)
  | tokSetAuthority (authType : Nat) (newAuth : Option Pubkey)
  | tokClose
  | tokBurn (amount : Nat)
  | tokBurnChecked (amount decimals : Nat)
  | ataCreateIdempotent
  | memo (text : Bytes)
  | cuLimit (units : Nat)
  | cuPrice (microLamports : Nat)
  | esc (e : EscOp)
  deriving DecidableEq, Repr

/-- Require that nothing is left over. -/
def done {α} (a : α) (r : Bytes) : Option α := if r = [] then some a else none

def decodeSystem : Bytes → Option Op
  | 2 :: 0 :: 0 :: 0 :: r => do let (n, r) ← readLE 8 r; done (.sysTransfer n) r
  | _ => none

def decodeOptKey : Bytes → Option (Option Pubkey × Bytes)
  | 0 :: r => some (none, r)
  | 1 :: r => (takeN 32 r).map fun (k, r) => (some k, r)
  | _ => none

def decodeToken : Bytes → Option Op
  | 3 :: r => do let (a, r) ← readLE 8 r; done (.tokTransfer a) r
  | 12 :: r => do let (a, r) ← readLE 8 r; let (d, r) ← readLE 1 r; done (.tokTransferChecked a d) r
  | 4 :: r => do let (a, r) ← readLE 8 r; done (.tokApprove a) r
  | 13 :: r => do let (a, r) ← readLE 8 r; let (d, r) ← readLE 1 r; done (.tokApproveChecked a d) r
  | 6 :: r => do let (t, r) ← readLE 1 r; let (k, r) ← decodeOptKey r; done (.tokSetAuthority t k) r
  | 9 :: r => done .tokClose r
  | 8 :: r => do let (a, r) ← readLE 8 r; done (.tokBurn a) r
  | 15 :: r => do let (a, r) ← readLE 8 r; let (d, r) ← readLE 1 r; done (.tokBurnChecked a d) r
  | _ => none

/-- Only `CreateIdempotent` (tag 1): it never fails on an existing account and creates nothing else. -/
def decodeAta : Bytes → Option Op
  | [1] => some .ataCreateIdempotent
  | _ => none

def decodeComputeBudget : Bytes → Option Op
  | 2 :: r => do let (u, r) ← readLE 4 r; done (.cuLimit u) r
  | 3 :: r => do let (p, r) ← readLE 8 r; done (.cuPrice p) r
  | _ => none

/-- Exact layouts from the escrow's `process_instruction`. Stricter than the program, which ignores bytes after
the tag of withdraw and close_commitment and reads release's public values as the rest (it needs 105). -/
def decodeEsc : Bytes → Option EscOp
  | 0 :: r => do let (a, r) ← takeN 284 r; done (.openEscrow a) r
  | 1 :: r => do let (h, r) ← takeN 32 r; done (.commit h) r
  | 2 :: r => do
    let (ph, r) ← takeN 32 r
    let (pay, r) ← takeN 32 r
    let (salt, r) ← takeN 32 r
    let (n, r) ← readLE 4 r
    let (proof, r) ← takeN n r
    let (pv, r) ← takeN 105 r
    done (.release ph pay salt proof pv) r
  | [3] => some .withdraw
  | [4] => some .closeCommitment
  | 5 :: r => do let (k, r) ← takeN 32 r; done (.rotateAttestor k) r
  | _ => none

def decodeOp : Kind → Bytes → Option Op
  | .system, d => decodeSystem d
  | .token, d => decodeToken d
  | .computeBudget, d => decodeComputeBudget d
  | .escrow, d => (decodeEsc d).map .esc
  | .ata, d => decodeAta d
  | .memo, d => some (.memo d)

/-- Which program kind an op belongs to. -/
def Op.kind : Op → Kind
  | .sysTransfer _ => .system
  | .cuLimit _ | .cuPrice _ => .computeBudget
  | .esc _ => .escrow
  | .ataCreateIdempotent => .ata
  | .memo _ => .memo
  | _ => .token

/-- Wire encoding of an op (the inverse of `decodeOp`). -/
def encodeOp : Op → Bytes
  | .sysTransfer n => [2, 0, 0, 0] ++ encLE 8 n
  | .tokTransfer a => 3 :: encLE 8 a
  | .tokTransferChecked a d => 12 :: (encLE 8 a ++ encLE 1 d)
  | .tokApprove a => 4 :: encLE 8 a
  | .tokApproveChecked a d => 13 :: (encLE 8 a ++ encLE 1 d)
  | .tokSetAuthority t none => 6 :: encLE 1 t ++ [0]
  | .tokSetAuthority t (some k) => 6 :: encLE 1 t ++ 1 :: k
  | .tokClose => [9]
  | .tokBurn a => 8 :: encLE 8 a
  | .tokBurnChecked a d => 15 :: (encLE 8 a ++ encLE 1 d)
  | .ataCreateIdempotent => [1]
  | .memo t => t
  | .cuLimit u => 2 :: encLE 4 u
  | .cuPrice p => 3 :: encLE 8 p
  | .esc (.openEscrow a) => 0 :: a
  | .esc (.commit h) => 1 :: h
  | .esc (.release ph pay salt pr pv) => 2 :: (ph ++ (pay ++ (salt ++ (encLE 4 pr.length ++ (pr ++ pv)))))
  | .esc .withdraw => [3]
  | .esc .closeCommitment => [4]
  | .esc (.rotateAttestor k) => 5 :: k

/-- Field ranges an op must respect to have a wire encoding (u64, u8, u32, 32-byte keys). -/
def Op.WellFormed : Op → Prop
  | .sysTransfer n | .tokTransfer n | .tokApprove n | .tokBurn n | .cuPrice n => n < 2 ^ 64
  | .tokTransferChecked a d | .tokApproveChecked a d | .tokBurnChecked a d => a < 2 ^ 64 ∧ d < 2 ^ 8
  | .tokSetAuthority t k => t < 2 ^ 8 ∧ ∀ key, k = some key → key.length = 32
  | .tokClose | .ataCreateIdempotent | .memo _ => True
  | .cuLimit u => u < 2 ^ 32
  | .esc (.openEscrow a) => a.length = 284
  | .esc (.commit h) | .esc (.rotateAttestor h) => h.length = 32
  | .esc (.release ph pay salt pr pv) =>
    ph.length = 32 ∧ pay.length = 32 ∧ salt.length = 32 ∧ pr.length < 2 ^ 32 ∧ pv.length = 105
  | .esc .withdraw | .esc .closeCommitment => True

end LeanGuard
