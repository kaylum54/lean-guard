import LeanGuard.Policy

/-! Kernel-checked verdicts (T2) for the escrow payout rules G6 and G7: one release that matches its record
is accepted, and each mutation of it is rejected. Hand-written; addresses are placeholders. Checked with
`decide +kernel` (kernel evaluation; `rfl` hits the elaborator's default recursion depth on the 480-byte escrow data). -/

namespace LeanGuard.EscrowControls
open LeanGuard

def keeper : Pubkey := List.replicate 32 1
def escrow : Pubkey := List.replicate 32 20
def vault : Pubkey := List.replicate 32 23
def payTo : Pubkey := List.replicate 32 40
def payToAccount : Pubkey := List.replicate 32 25
def commitment : Pubkey := List.replicate 32 21
def committer : Pubkey := List.replicate 32 22
def mint : Pubkey := List.replicate 32 24
def verifier : Pubkey := List.replicate 32 26

/-- Escrow account data: 480 bytes, mint at 36, vault at 68, verifier at 248, reward amount (u64) at 312. -/
def escrowData (amount : Nat) : Bytes :=
  List.replicate 36 0 ++ mint ++ vault ++ List.replicate 148 0 ++ verifier ++ List.replicate 32 0 ++ encLE 8 amount ++
    List.replicate 160 0

def record (amount : Nat) : Payout :=
  { escrow, commitment, committer, payTo, payToAccount, amount, escrowData := escrowData 1000000 }

def policyWith (r : Payout) : Policy where
  agent := keeper
  programs := [computeBudgetProgram, escrowProgram]
  solCap := 1000000
  tokenCaps := []
  tokenAccounts := []
  destinations := []
  maxCuPrice := 0
  payouts := [r]

def policy : Policy := policyWith (record 1000000)

def releaseData (to : Pubkey) : Bytes :=
  encodeOp (.esc (.release (List.replicate 32 30) to (List.replicate 32 31) [] (List.replicate 105 0)))

/-- keys: keeper, escrow, commitment, committer, vault, mint, payout token account, Token-2022, verifier, program. -/
def msgWith (payAcct prog : Pubkey) (ixs : List CIx) : Msg :=
  { versioned := true, header := ⟨1, 0, 5⟩,
    keys := [keeper, escrow, commitment, committer, vault, mint, payAcct, token2022Program, verifier, prog],
    blockhash := List.replicate 32 9, ixs }

def release (to : Pubkey) : CIx := ⟨9, [1, 2, 3, 4, 5, 6, 7, 8], releaseData to⟩
def releaseMsg := msgWith payToAccount escrowProgram [release payTo]

/-- non-vacuity: the release matching its record is accepted -/
theorem release_accepted : checkMsg policy releaseMsg = .accept := by decide +kernel

/-- G6: the release pays another wallet (release data) -/
theorem recipient_swapped : checkMsg policy (msgWith payToAccount escrowProgram [release (List.replicate 32 41)]) =
    .reject .payoutMismatch := by decide +kernel

/-- G6: the release pays into another token account -/
theorem token_account_swapped :
    checkMsg policy (msgWith (List.replicate 32 42) escrowProgram [release payTo]) = .reject .payoutMismatch := by decide +kernel

/-- G6: the escrow's reward is one more than the record allows -/
theorem amount_plus_one : checkMsg (policyWith (record 999999)) releaseMsg = .reject .payoutMismatch := by decide +kernel

/-- G7: an extra withdraw on the same escrow -/
theorem extra_withdraw : checkMsg policy (msgWith payToAccount escrowProgram
    [release payTo, ⟨9, [0, 1, 4, 5, 6, 7, 2], [3]⟩]) = .reject .forbiddenInstruction := by decide +kernel

/-- G7: an extra rotate_attestor -/
theorem extra_rotate : checkMsg policy (msgWith payToAccount escrowProgram
    [release payTo, ⟨9, [0, 1], 5 :: List.replicate 32 0⟩]) = .reject .forbiddenInstruction := by decide +kernel

/-- G1: the same bytes sent to a different program -/
theorem other_program :
    checkMsg policy (msgWith payToAccount (List.replicate 32 50) [release payTo]) = .reject .programNotAllowed := by decide +kernel

/-- `releaseMsg` with key `i` replaced by `k` (2 commitment, 3 committer, 5 mint, 8 verifier). -/
def swapKey (i : Nat) (k : Pubkey) : Msg := { releaseMsg with keys := releaseMsg.keys.set i k }

/-- G6: the release names another commitment account -/
theorem commitment_swapped : checkMsg policy (swapKey 2 (List.replicate 32 60)) =
    .reject .payoutMismatch := by decide +kernel

/-- G6: the release names another committer (it gets the commitment's rent and bond back) -/
theorem committer_swapped : checkMsg policy (swapKey 3 (List.replicate 32 61)) =
    .reject .payoutMismatch := by decide +kernel

/-- G6: the release names another mint than the escrow's -/
theorem mint_swapped : checkMsg policy (swapKey 5 (List.replicate 32 62)) =
    .reject .payoutMismatch := by decide +kernel

/-- G6: the release names another verifier than the escrow's -/
theorem verifier_swapped : checkMsg policy (swapKey 8 (List.replicate 32 63)) =
    .reject .payoutMismatch := by decide +kernel

end LeanGuard.EscrowControls
