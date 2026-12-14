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

/-- Escrow account data: 480 bytes, vault at 68, reward amount (u64) at 312. -/
def escrowData (amount : Nat) : Bytes :=
  List.replicate 68 0 ++ vault ++ List.replicate 212 0 ++ encLE 8 amount ++ List.replicate 160 0

def record (amount : Nat) : Payout :=
  { escrow, payTo, payToAccount, amount, escrowData := escrowData 1000000 }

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
    keys := [keeper, escrow, List.replicate 32 21, List.replicate 32 22, vault, List.replicate 32 24, payAcct,
      token2022Program, List.replicate 32 26, prog],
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

end LeanGuard.EscrowControls
