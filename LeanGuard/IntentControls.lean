import LeanGuard.Policy

/-! Kernel-checked verdicts (T2) for Token-2022 transfers and burns signed with a separate fee payer, Memo, and
associated token account creation (G2, G3, G4d, G9). Shapes follow Lean Directory's x402 payout (fee payer: the
facilitator; the payout key signs as the reward account's delegate) and its burn of a reserve. Addresses are
placeholders. -/

namespace LeanGuard.IntentControls
open LeanGuard

def sponsor : Pubkey := List.replicate 32 1
def agent : Pubkey := List.replicate 32 2
def source : Pubkey := List.replicate 32 3
def dest : Pubkey := List.replicate 32 4
def mint : Pubkey := List.replicate 32 5
def owner : Pubkey := List.replicate 32 6

def policy (burnAmount : Nat) : Policy where
  agent := agent
  programs := [computeBudgetProgram, token2022Program, memoProgram, ataProgram, systemProgram]
  solCap := 3000000
  tokenCaps := [(mint, 1000)]
  tokenAccounts := [(source, mint)]
  destinations := [dest]
  maxCuPrice := 1
  feePayer := some sponsor
  burns := [{ account := source, mint, amount := burnAmount }]
  atas := [{ ata := dest, owner, mint, size := 182 }]

/-- keys: sponsor (writable signer), agent (read-only signer), source, dest, mint, owner, programs. -/
def msgWith (hdr : Header) (ks : List Pubkey) (ixs : List CIx) : Msg :=
  { versioned := true, header := hdr, keys := ks, blockhash := List.replicate 32 9, ixs }
def keys : List Pubkey :=
  [sponsor, agent, source, dest, mint, owner, token2022Program, memoProgram, ataProgram, systemProgram]
def msg (ixs : List CIx) : Msg := msgWith ⟨2, 1, 6⟩ keys ixs

def transfer (amt : Nat) : CIx := ⟨6, [2, 4, 3, 1], encodeOp (.tokTransferChecked amt 6)⟩
def memo : CIx := ⟨7, [], [108, 100, 98]⟩
def burn (amt : Nat) : CIx := ⟨6, [2, 4, 1], encodeOp (.tokBurnChecked amt 6)⟩
def burnMemo : CIx := ⟨7, [1], [108, 100, 98]⟩
def createAta (own : Nat) : CIx := ⟨8, [1, 3, own, 4, 9, 6], [1]⟩

/-- non-vacuity: a Token-2022 TransferChecked by the agent as delegate, with a memo, fee paid by the sponsor -/
theorem x402_payout_accepted : checkMsg (policy 1000) (msg [transfer 1000, memo]) = .accept := by decide +kernel

/-- G2: one base unit over the mint's cap -/
theorem x402_payout_over_cap : checkMsg (policy 1000) (msg [transfer 1001, memo]) = .reject .overSpend := by decide +kernel

/-- G2s: to a destination the policy does not list -/
theorem x402_payout_other_destination :
    checkMsg (policy 1000) (msg [⟨6, [2, 4, 5, 1], encodeOp (.tokTransferChecked 1000 6)⟩]) = .reject .destinationNotAllowed := by
  decide +kernel

/-- G4d: the agent alone signs although the policy names a fee payer -/
theorem x402_payout_no_fee_payer :
    checkMsg (policy 1000) (msgWith ⟨1, 0, 6⟩ (keys.drop 1) [⟨5, [1, 3, 2, 0], encodeOp (.tokTransferChecked 1000 6)⟩]) =
      .reject .header := by decide +kernel

/-- G4d: the fee payer and the agent in the wrong order -/
theorem x402_payout_signers_swapped :
    checkMsg (policy 1000) (msgWith ⟨2, 1, 6⟩ (agent :: sponsor :: keys.drop 2) [transfer 1000]) = .reject .feePayer := by
  decide +kernel

/-- G9: the recorded burn, signed by the agent, with a memo it signs -/
theorem burn_accepted : checkMsg (policy 1000) (msg [burn 1000, burnMemo]) = .accept := by decide +kernel

/-- G9: one base unit more than the recorded burn -/
theorem burn_plus_one : checkMsg (policy 999) (msg [burn 1000]) = .reject .burnMismatch := by decide +kernel

/-- G3: Approve on Token-2022 is still forbidden -/
theorem approve_token2022 :
    checkMsg (policy 1000) (msg [⟨6, [2, 3, 1], encodeOp (.tokApproveChecked 1 6)⟩]) = .reject .forbiddenInstruction := by decide +kernel

/-- G3: SetAuthority on Token-2022 is still forbidden -/
theorem set_authority_token2022 :
    checkMsg (policy 1000) (msg [⟨6, [2, 1], encodeOp (.tokSetAuthority 2 none)⟩]) = .reject .forbiddenInstruction := by
  decide +kernel

/-- G9: a memo naming a signer other than the agent -/
theorem memo_other_signer : checkMsg (policy 1000) (msg [⟨7, [0], [1]⟩]) = .reject .notAgentAuthority := by decide +kernel

/-- G9 / non-vacuity: the recorded associated token account, paid by the agent -/
theorem ata_accepted : checkMsg (policy 1000) (msg [createAta 5]) = .accept := by decide +kernel

/-- G9: the same account created for another owner -/
theorem ata_other_owner : checkMsg (policy 1000) (msg [createAta 2]) = .reject .ataMismatch := by decide +kernel

/-- G2: a Token-2022 ATA for a mint with a transfer fee is 182 bytes (165 + account type + ImmutableOwner and
TransferFeeAmount entries), rent (128 + 182) × 6960 = 2,157,600 lamports. With the fee (2 signatures, 10,000) the
true spend is 2,167,600; a SOL cap one below it rejects. Before the record stated the size, the guard counted
2,074,080 (170 bytes) and accepted. -/
theorem ata_rent_transfer_fee :
    checkMsg { policy 1000 with solCap := 2167599 } (msg [createAta 5]) = .reject .overSpend := by decide +kernel

/-- G2 / non-vacuity: the same create at a SOL cap of exactly its rent plus fee -/
theorem ata_rent_transfer_fee_at_cap :
    checkMsg { policy 1000 with solCap := 2167600 } (msg [createAta 5]) = .accept := by decide +kernel

end LeanGuard.IntentControls
