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

/-- Programs with a decoder. Any other program id has no decoder, so any
instruction to it is rejected (fail closed). -/
inductive Kind where
  | system | token | computeBudget
  deriving DecidableEq, Repr

def kindOf (prog : Pubkey) : Option Kind :=
  if prog = systemProgram then some .system
  else if prog = tokenProgram ∨ prog = token2022Program then some .token
  else if prog = computeBudgetProgram then some .computeBudget
  else none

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
  | cuLimit (units : Nat)
  | cuPrice (microLamports : Nat)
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
  | _ => none

def decodeComputeBudget : Bytes → Option Op
  | 2 :: r => do let (u, r) ← readLE 4 r; done (.cuLimit u) r
  | 3 :: r => do let (p, r) ← readLE 8 r; done (.cuPrice p) r
  | _ => none

def decodeOp : Kind → Bytes → Option Op
  | .system, d => decodeSystem d
  | .token, d => decodeToken d
  | .computeBudget, d => decodeComputeBudget d

/-- Which program kind an op belongs to. -/
def Op.kind : Op → Kind
  | .sysTransfer _ => .system
  | .cuLimit _ | .cuPrice _ => .computeBudget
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
  | .cuLimit u => 2 :: encLE 4 u
  | .cuPrice p => 3 :: encLE 8 p

/-- Field ranges an op must respect to have a wire encoding (u64, u8, u32, 32-byte keys). -/
def Op.WellFormed : Op → Prop
  | .sysTransfer n | .tokTransfer n | .tokApprove n | .tokBurn n | .cuPrice n => n < 2 ^ 64
  | .tokTransferChecked a d | .tokApproveChecked a d => a < 2 ^ 64 ∧ d < 2 ^ 8
  | .tokSetAuthority t k => t < 2 ^ 8 ∧ ∀ key, k = some key → key.length = 32
  | .tokClose => True
  | .cuLimit u => u < 2 ^ 32

end LeanGuard
