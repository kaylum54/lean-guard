import LeanGuard.IntentControls
import LeanGuard.EscrowControls

/-! Kernel-checked verdicts (T2): each recorded burn, ATA, commit and payout authorizes at most one instruction in a
transaction (G10). Two identical records still authorize two. Reported by Radenlingga. Addresses are placeholders. -/

namespace LeanGuard.ReuseControls
open LeanGuard

/-! ## Burns and ATAs (shapes from `IntentControls`) -/

open IntentControls in
def burnRec (amt : Nat) : Burn := { account := source, mint, amount := amt }

open IntentControls in
/-- The burn record is 1,000,000 under a token cap of 5,000,000 and a SOL cap of 10,000,000. -/
def policyB (burns : List Burn) (atas : List Ata) : Policy :=
  let q := policy 0
  { q with tokenCaps := [(mint, 5000000)], solCap := 10000000, burns := burns, atas := atas,
           programs := tokenProgram :: q.programs }

open IntentControls in
/-- `IntentControls.keys` plus SPL Token (index 10). -/
def msgT (ixs : List CIx) : Msg := msgWith ⟨2, 1, 7⟩ (keys ++ [tokenProgram]) ixs

def burn := IntentControls.burn
/-- The same burn through SPL Token instead of Token-2022. -/
def burnT (amt : Nat) : CIx := ⟨10, [2, 4, 1], encodeOp (.tokBurnChecked amt 6)⟩

/-- G10 / non-vacuity: one burn against its record -/
theorem one_burn_one_record : checkMsg (policyB [burnRec 1000000] []) (msgT [burn 1000000]) = .accept := by
  decide +kernel

/-- G10: two identical burns against one record (reported: 2,000,000 out on a 1,000,000 record) -/
theorem two_burns_one_record :
    checkMsg (policyB [burnRec 1000000] []) (msgT [burn 1000000, burn 1000000]) = .reject .intentReused := by decide +kernel

/-- G10: the second burn through SPL Token instead of Token-2022 -/
theorem two_burns_one_record_mixed_programs :
    checkMsg (policyB [burnRec 1000000] []) (msgT [burn 1000000, burnT 1000000]) = .reject .intentReused := by decide +kernel

/-- G10 / non-vacuity: two identical burns against two identical records -/
theorem two_burns_two_records :
    checkMsg (policyB [burnRec 1000000, burnRec 1000000] []) (msgT [burn 1000000, burn 1000000]) = .accept := by
  decide +kernel

/-- G10 / non-vacuity: two different burns against two records, in either order -/
theorem two_different_burns :
    checkMsg (policyB [burnRec 1000000, burnRec 2000000] []) (msgT [burn 2000000, burn 1000000]) = .accept := by
  decide +kernel

def ataRec : Ata := { ata := IntentControls.dest, owner := IntentControls.owner, mint := IntentControls.mint, size := 182 }
def createAta := IntentControls.createAta 5

/-- G10 / non-vacuity: one ATA create against its record -/
theorem one_ata_one_record : checkMsg (policyB [] [ataRec]) (msgT [createAta]) = .accept := by decide +kernel

/-- G10: two ATA creates against one record -/
theorem two_atas_one_record : checkMsg (policyB [] [ataRec]) (msgT [createAta, createAta]) = .reject .intentReused := by
  decide +kernel

/-! ## Escrow commits and releases (shapes from `EscrowControls`) -/

open EscrowControls in
/-- Escrow data with reward `amount` at 312 and bond `bond` at 336. -/
def escrowDataB (amount bond : Nat) : Bytes :=
  List.replicate 68 0 ++ vault ++ List.replicate 212 0 ++ encLE 8 amount ++ List.replicate 16 0 ++ encLE 8 bond ++
    List.replicate 136 0

def commitRec (salt : UInt8) (bond : Nat) : Commit :=
  { escrow := EscrowControls.escrow, payTo := EscrowControls.payTo, proofHash := List.replicate 32 7,
    salt := List.replicate 32 salt, escrowData := escrowDataB 1000000 bond }

def hashOf (c : Commit) : Pubkey := sha256 (c.proofHash ++ c.payTo ++ c.salt)

/-- The two commitments as literals (from Node's `crypto`), so the kernel computes SHA-256 only for the records. -/
def h8 : Pubkey := [142, 231, 139, 119, 21, 214, 35, 10, 52, 243, 109, 85, 114, 194, 135, 229, 9, 229, 252, 156, 96, 13,
  157, 81, 6, 217, 157, 181, 28, 57, 227, 115]
def h9 : Pubkey := [141, 117, 158, 169, 115, 239, 10, 21, 161, 197, 146, 213, 200, 235, 109, 25, 246, 4, 41, 48, 26, 0,
  27, 40, 52, 61, 190, 150, 53, 207, 97, 169]
theorem h8_eq : hashOf (commitRec 8 0) = h8 := by decide +kernel
theorem h9_eq : hashOf (commitRec 9 0) = h9 := by decide +kernel

open EscrowControls in
def policyC (commits : List Commit) (solCap : Nat) : Policy :=
  { policy with programs := [escrowProgram, systemProgram], payouts := [], commits, solCap }

open EscrowControls in
/-- keys: keeper, escrow, two commitment accounts, System, escrow program. -/
def msgC (ixs : List CIx) : Msg :=
  { versioned := true, header := ⟨1, 0, 2⟩,
    keys := [keeper, escrow, List.replicate 32 21, List.replicate 32 22, systemProgram, escrowProgram],
    blockhash := List.replicate 32 9, ixs }

/-- A commit of hash `h` into commitment account `cp` (key index 2 or 3). -/
def commit (h : Pubkey) (cp : Nat) : CIx := ⟨5, [0, 1, cp, 4, 0], encodeOp (.esc (.commit h))⟩

/-- G8 / non-vacuity: one commit against its record -/
theorem one_commit_one_record :
    checkMsg (policyC [commitRec 8 1000] 10000000) (msgC [commit h8 2]) = .accept := by
  decide +kernel

/-- G10: two commits of the recorded hash into different commitment accounts (two bonds locked on one record) -/
theorem two_commits_one_record :
    checkMsg (policyC [commitRec 8 1000] 10000000)
      (msgC [commit h8 2, commit h8 3]) = .reject .intentReused := by
  decide +kernel

/-- G2: two commit records on the same escrow with different bond data; the commit matching the second (bond
5,000,000) counts that bond, not the first record's 0, against a SOL cap of 3,000,000. -/
theorem commit_bond_of_matched_record :
    checkMsg (policyC [commitRec 8 0, commitRec 9 5000000] 3000000) (msgC [commit h9 2]) =
      .reject .overSpend := by
  decide +kernel

open EscrowControls in
/-- G10: two releases against one payout record -/
theorem two_releases_one_record : checkMsg policy (msgWith payToAccount escrowProgram [release payTo, release payTo]) =
    .reject .intentReused := by decide +kernel

open EscrowControls in
/-- G10 / non-vacuity: two releases against two identical payout records -/
theorem two_releases_two_records :
    checkMsg { policy with payouts := [record 1000000, record 1000000] } (msgWith payToAccount escrowProgram [release payTo, release payTo]) = .accept := by decide +kernel

end LeanGuard.ReuseControls
