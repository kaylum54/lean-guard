import LeanGuard.Policy

/-! Headline theorems G1–G5 plus non-vacuity. See PROOFS.md for the plain-language claims. -/

namespace LeanGuard

/-! ## Spec: the closed effect language, written separately from `ruleCheck` -/

/-- What an accepted instruction may be: its op and exact resolved account list. -/
def Allowed (p : Policy) : Op → List Pubkey → Prop
  | .sysTransfer _, accts => ∃ t, accts = [p.agent, t] ∧ t ∈ p.destinations
  | .tokTransferChecked _ _, accts =>
      ∃ s mint d, accts = [s, mint, d, p.agent] ∧ (s, mint) ∈ p.tokenAccounts ∧ d ∈ p.destinations
  | .cuLimit _, accts => accts = []
  | .cuPrice n, accts => accts = [] ∧ n ≤ p.maxCuPrice
  | .esc (.release _ payout _ _ _), accts =>
      ∃ r ∈ p.payouts, ∃ c k v mint ver amt,
        accts = [r.escrow, c, k, v, mint, r.payToAccount, token2022Program, ver] ∧ payout = r.payTo ∧
        escrowVaultAmount r.escrowData = some (v, amt) ∧ amt ≤ r.amount
  | _, _ => False

theorem releaseOk_iff (r : Payout) (payout : Pubkey) (accts : List Pubkey) :
    releaseOk r payout accts = true ↔ ∃ c k v mint ver amt,
      accts = [r.escrow, c, k, v, mint, r.payToAccount, token2022Program, ver] ∧ payout = r.payTo ∧
      escrowVaultAmount r.escrowData = some (v, amt) ∧ amt ≤ r.amount := by
  unfold releaseOk
  split
  · rename_i e c k v mint t tp ver
    split
    · rename_i v' amt he
      simp only [decide_eq_true_eq, List.cons.injEq, and_true]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl, rfl, h⟩
        exact ⟨c, k, v', mint, ver, amt, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, he, h⟩
      · rintro ⟨c', k', v'', mint', ver', amt', ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, he', h⟩
        rw [he] at he'
        cases he'
        exact ⟨rfl, rfl, rfl, rfl, rfl, h⟩
    · rename_i he
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro c' k' v'' mint' ver' amt' _ _ he'
      simp [he'] at he
  · rename_i hne
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro c k v mint ver amt ha
    exact absurd ha (hne _ _ _ _ _ _ _ _)

theorem ruleCheck_none_iff (p : Policy) (op : Op) (accts : List Pubkey) :
    ruleCheck p op accts = none ↔ Allowed p op accts := by
  cases op with
  | esc e =>
    cases e <;> unfold ruleCheck <;> (repeat' split) <;>
      simp_all [Allowed, Op.forbidden, List.any_eq_true, releaseOk_iff] <;> assumption
  | _ =>
    unfold ruleCheck <;> (repeat' split) <;> simp_all [Allowed, Op.forbidden] <;>
      exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, by assumption, by assumption⟩


theorem ixCheck_none_iff (p : Policy) (m : Msg) (ix : CIx) :
    ixCheck p m ix = none ↔
      (0 < ix.progIdx ∧ ix.progIdx < m.keys.length ∧ ∀ a ∈ ix.accts, a < m.keys.length) ∧
      progOf m ix ∈ p.programs ∧ progOf m ix ≠ token2022Program ∧
      ∃ op, opOf m ix = some op ∧ Allowed p op (acctsOf m ix) := by
  unfold ixCheck
  (repeat' split) <;> simp_all [← ruleCheck_none_iff]
  rename_i hbad
  intro a b c
  obtain ⟨x, hx, hle⟩ := hbad a b
  exact absurd (c x hx) (by omega)

theorem checkMsg_accept_iff (p : Policy) (m : Msg) :
    checkMsg p m = .accept ↔
      headerOk m ∧ m.keys.head? = some p.agent ∧ m.keys.Nodup ∧
      (∀ ix ∈ m.ixs, ixCheck p m ix = none) ∧ cbUnique m = true ∧ capsOk p m = true := by
  unfold checkMsg
  (repeat' split) <;> simp_all [List.findSome?_eq_none_iff]
  rename_i heq
  intro hall
  obtain ⟨ix, hix, hr⟩ := List.exists_of_findSome?_eq_some heq
  simp [hall ix hix] at hr

theorem check_accept {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ checkMsg p m = .accept := by
  unfold check at h
  split at h
  · simp at h
  · exact ⟨_, ‹_›, h⟩

/-! ## G1 allowlist -/

/-- G1: every top-level instruction of an accepted transaction resolves (in range) to a program
in the allowlist. Says nothing about CPI made by that program. -/
theorem G1_allowlist {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs,
      m.keys[ix.progIdx]? = some (progOf m ix) ∧ progOf m ix ∈ p.programs := by
  obtain ⟨m, hd, ha⟩ := check_accept h
  refine ⟨m, hd, fun ix hix => ?_⟩
  have := ((ixCheck_none_iff p m ix).1 (((checkMsg_accept_iff p m).1 ha).2.2.2.1 ix hix))
  refine ⟨?_, this.2.1⟩
  simp [progOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this.1.2.1]

/-- Everything acceptance gives us about the decoded message. -/
theorem accept_facts {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ headerOk m ∧ m.keys.head? = some p.agent ∧ m.keys.Nodup ∧
      (∀ ix ∈ m.ixs, (0 < ix.progIdx ∧ ix.progIdx < m.keys.length ∧
          ∀ a ∈ ix.accts, a < m.keys.length) ∧
        progOf m ix ∈ p.programs ∧ progOf m ix ≠ token2022Program ∧
        ∃ op, opOf m ix = some op ∧ Allowed p op (acctsOf m ix)) ∧
      cbUnique m = true ∧ capsOk p m = true := by
  obtain ⟨m, hd, ha⟩ := check_accept h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (checkMsg_accept_iff p m).1 ha
  exact ⟨m, hd, h1, h2, h3, fun ix hix => (ixCheck_none_iff p m ix).1 (h4 ix hix), h5, h6⟩

/-! ## G2 spend caps -/

theorem spent_token_le {p : Policy} {m : Msg} (h : capsOk p m = true) (mint : Pubkey) :
    spent m (.token mint) ≤ p.cap (.token mint) := by
  simp only [capsOk, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true, List.all_eq_true] at h
  by_cases hx : ∃ e ∈ spends m, e.1 = .token mint
  · obtain ⟨e, he, hm⟩ := hx
    simpa [hm] using h.2 e he
  · have : (spends m).filter (·.1 = Asset.token mint) = [] := by
      simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
      exact fun e he hm => hx ⟨e, he, hm⟩
    simp [spent, this]

/-- G2: in an accepted transaction, SOL moved by decoded System transfers plus the worst-case
fee is within the SOL cap, and for every mint the gross `TransferChecked` amount is within
that mint's cap (cap 0 for mints the policy does not list). Per transaction only. -/
theorem G2_spend_caps {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ spent m .sol + feeOf m ≤ p.solCap ∧
      ∀ mint, spent m (.token mint) ≤ p.cap (.token mint) := by
  obtain ⟨m, hd, -, -, -, -, -, hc⟩ := accept_facts h
  refine ⟨m, hd, ?_, spent_token_le hc⟩
  simp only [capsOk, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true] at hc
  exact hc.1

/-- G2 (shape): every instruction of an accepted transaction is one of the four allowed
effects with its exact account list; transfers are signed by the agent as source/authority,
go to an allowlisted destination, and token transfers come from a registered (source, mint). -/
theorem G2_closed_effects {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs, ∃ op, opOf m ix = some op ∧ Allowed p op (acctsOf m ix) := by
  obtain ⟨m, hd, -, -, -, hix, -⟩ := accept_facts h
  exact ⟨m, hd, fun ix hx => (hix ix hx).2.2.2⟩

/-! ## G3 no authority operations -/

/-- G3: an accepted transaction contains no Token-2022 instruction and no unchecked Transfer,
Burn, Approve, ApproveChecked, SetAuthority or CloseAccount. -/
theorem G3_no_authority_ops {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs, progOf m ix ≠ token2022Program ∧
      ∀ op, opOf m ix = some op → op.forbidden = false := by
  obtain ⟨m, hd, -, -, -, hix, -⟩ := accept_facts h
  refine ⟨m, hd, fun ix hx => ⟨(hix ix hx).2.2.1, fun op hop => ?_⟩⟩
  obtain ⟨op', hop', hal⟩ := (hix ix hx).2.2.2
  rw [hop] at hop'
  cases hop'
  cases op <;> (try cases ‹EscOp›) <;> simp_all [Allowed, Op.forbidden]

/-! ## G4 fail closed -/

/-- G4a: an instruction whose program has no decoder, or whose data does not decode, can never
be part of an accepted transaction. -/
theorem G4_unknown_rejected {p : Policy} {b : Bytes} {m : Msg} {ix : CIx}
    (hd : decodeTx b = .ok m) (hix : ix ∈ m.ixs) (hop : opOf m ix = none) :
    check p b ≠ .accept := by
  intro h
  obtain ⟨m', hd', -, -, -, hall, -⟩ := accept_facts h
  rw [hd] at hd'
  cases hd'
  obtain ⟨op, hop', -⟩ := (hall ix hix).2.2.2
  simp [hop] at hop'

/-- G4b: bytes the decoder rejects (bad lengths, non-canonical compact-u16, trailing bytes,
unsupported version, lookups, signature-count mismatch) are rejected with the decoder's reason. -/
theorem G4_malformed_rejected {p : Policy} {b : Bytes} {r : Reason} (h : decodeTx b = .error r) :
    check p b = .reject r := by
  simp [check, h]

/-- G4c: a v0 tail whose lookup-table count is non-zero is rejected as `addressLookups`. -/
theorem G4_lookups_rejected {r rest : Bytes} {k : Nat} (h : decCompact r = some (k + 1, rest)) :
    lookupsTail r = .error .addressLookups := by
  simp [lookupsTail, h]

/-- G4c at the level of `check`: a transaction whose message is v0 (prefix byte 0x80) and whose
lookup-table count after the instructions is non-zero is rejected with `addressLookups`, whatever
the policy. (Found missing by claims-check: the earlier G4c was about `lookupsTail` alone.) -/
theorem G4_lookups_check {p : Policy} {b r1 sigs body tail rest : Bytes} {ns k : Nat}
    {hdr : Header} {keys : List Pubkey} {bh : Bytes} {ixs : List CIx}
    (hs : decCompact b = some (ns, r1)) (ht : takeN (64 * ns) r1 = some (sigs, 0x80 :: body))
    (hb : decodeBody body = some (hdr, keys, bh, ixs, tail))
    (hl : decCompact tail = some (k + 1, rest)) :
    check p b = .reject .addressLookups := by
  simp [check, decodeTx, decodeMessage, need, hs, ht, hb, lookupsTail, hl, bind, Except.bind,
    pure, Except.pure]

/-- Control for `G4_lookups_check` on a concrete transaction: one zero signature, a v0 message with
one key and no instructions, followed by one lookup table. -/
def lutTail : Bytes := [1] ++ List.replicate 32 7 ++ [1, 0, 0]
def v0Body : Bytes := [1, 0, 0, 1] ++ List.replicate 32 1 ++ List.replicate 32 9 ++ [0] ++ lutTail
def v0WithLookupTx : Bytes := [1] ++ (List.replicate 64 0 ++ 0x80 :: v0Body)

theorem v0Body_decodes :
    decodeBody v0Body = some (⟨1, 0, 0⟩, [List.replicate 32 1], List.replicate 32 9, [], lutTail) := by
  simp [decodeBody, v0Body, readLE, takeN, decCompact, readKeys, readIxs, decLE]

theorem v0WithLookupTx_rejected (p : Policy) : check p v0WithLookupTx = .reject .addressLookups := by
  have ht := takeN_append (List.replicate 64 0) (0x80 :: v0Body)
  simp only [List.length_replicate] at ht
  have hs : decCompact v0WithLookupTx = some (1, List.replicate 64 0 ++ 0x80 :: v0Body) := by
    unfold v0WithLookupTx; simp only [List.singleton_append]; simp [decCompact]
  have hl : decCompact lutTail = some (0 + 1, List.replicate 32 7 ++ [1, 0, 0]) := by
    unfold lutTail; simp [decCompact]
  exact G4_lookups_check hs ht v0Body_decodes hl

/-- G4d: acceptance implies a complete parse, header = exactly one writable signer, fee payer is
the agent, no duplicate keys, all indexes in range, and the program is never key 0. -/
theorem G4_structure {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ m.header.numSig = 1 ∧ m.header.numROSigned = 0 ∧
      m.keys.head? = some p.agent ∧ m.keys.Nodup ∧
      ∀ ix ∈ m.ixs, 0 < ix.progIdx ∧ ix.progIdx < m.keys.length ∧ ∀ a ∈ ix.accts, a < m.keys.length := by
  obtain ⟨m, hd, hh, hp, hn, hix, -⟩ := accept_facts h
  exact ⟨m, hd, hh.1, hh.2.1, hp, hn, fun ix hx => (hix ix hx).1⟩

/-! ## G5 decoder round trip -/

theorem readLE_encLE_nil (w n : Nat) (h : n < 256 ^ w) : readLE w (encLE w n) = some (n, []) := by
  simpa using readLE_encLE w n [] h

theorem takeN_len {k r : Bytes} {w : Nat} (h : k.length = w) : takeN w (k ++ r) = some (k, r) := by
  subst h; exact takeN_append k r

theorem takeN_self {k : Bytes} {w : Nat} (h : k.length = w) : takeN w k = some (k, []) := by
  simpa using takeN_len (r := []) h

/-- G5: for every op kind, decoding the encoding gives the op back. -/
theorem G5_roundtrip (op : Op) (h : op.WellFormed) : decodeOp op.kind (encodeOp op) = some op := by
  cases op with
  | tokSetAuthority t k =>
    cases k with
    | none =>
      simp_all [Op.WellFormed, Op.kind, encodeOp, decodeOp, decodeToken, decodeOptKey, done,
        readLE_encLE, Option.bind]
    | some key =>
      obtain ⟨ht, hk⟩ := h
      have hk := hk key rfl
      have := takeN_append key []
      rw [hk] at this
      simp_all [Op.kind, encodeOp, decodeOp, decodeToken, decodeOptKey, done, readLE_encLE]
  | esc e =>
    cases e with
    | release ph pay salt pr pv =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      have h4' : pr.length < 256 ^ 4 := by simpa using h4
      simp [Op.kind, encodeOp, decodeOp, decodeEsc, done, takeN_len h1, takeN_len h2, takeN_len h3,
        readLE_encLE 4 _ _ h4', takeN_append, takeN_self h5]
    | _ =>
      simp_all [Op.WellFormed, Op.kind, encodeOp, decodeOp, decodeEsc, done, takeN_self]
  | _ =>
    simp_all [Op.WellFormed, Op.kind, encodeOp, decodeOp, decodeToken, decodeSystem,
      decodeComputeBudget, done, readLE_encLE, readLE_encLE_nil]

/-! ## G6 / G7 escrow payouts -/

/-- G6: every escrow release in an accepted transaction matches a recorded payout `r`: it names `r.escrow`, pays
the payout wallet `r.payTo` (release data) into `r.payToAccount` through Token-2022, and the escrow data recorded
with `r` has this release's vault and a reward of at most `r.amount`. The escrow pays the reward in its own data
(core `release`: `amount: f.e.amount`); that the recorded data is the chain's is assumed, not proved. -/
theorem G6_escrow_payout {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs, ∀ ph payout salt pr pv,
      opOf m ix = some (.esc (.release ph payout salt pr pv)) →
      ∃ r ∈ p.payouts, payout = r.payTo ∧ ∃ c k v mint ver amt,
        acctsOf m ix = [r.escrow, c, k, v, mint, r.payToAccount, token2022Program, ver] ∧
        escrowVaultAmount r.escrowData = some (v, amt) ∧ amt ≤ r.amount := by
  obtain ⟨m, hd, -, -, -, hix, -⟩ := accept_facts h
  refine ⟨m, hd, fun ix hx ph payout salt pr pv hop => ?_⟩
  obtain ⟨op, hop', hal⟩ := (hix ix hx).2.2.2
  rw [hop] at hop'
  cases hop'
  obtain ⟨r, hr, c, k, v, mint, ver, amt, ha, hp, he, hle⟩ := hal
  exact ⟨r, hr, hp, c, k, v, mint, ver, amt, ha, he, hle⟩

theorem kindOf_escrow : kindOf escrowProgram = some .escrow := by decide

/-- G7: in an accepted transaction every instruction to the escrow program decodes as a release: no open,
commit, withdraw (refund or sweep), close_commitment or rotate_attestor, and no undecodable escrow data. -/
theorem G7_escrow_release_only {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs, progOf m ix = escrowProgram →
      ∃ ph payout salt pr pv, opOf m ix = some (.esc (.release ph payout salt pr pv)) := by
  obtain ⟨m, hd, -, -, -, hix, -⟩ := accept_facts h
  refine ⟨m, hd, fun ix hx hp => ?_⟩
  obtain ⟨op, hop, hal⟩ := (hix ix hx).2.2.2
  have : ∃ e, op = .esc e := by
    simp only [opOf, hp, kindOf_escrow, Option.bind_some, decodeOp, Option.map_eq_some_iff] at hop
    obtain ⟨e, -, rfl⟩ := hop
    exact ⟨e, rfl⟩
  obtain ⟨e, rfl⟩ := this
  cases e <;> simp_all [Allowed]

/-! ## Non-vacuity: the checker is not reject-all -/

/-- A one-instruction message: the agent sends `n` lamports to `dest`. -/
def transferMsg (agent dest bh : Pubkey) (n : Nat) : Msg :=
  { versioned := false, header := ⟨1, 0, 1⟩, keys := [agent, dest, systemProgram], blockhash := bh,
    ixs := [⟨2, [0, 1], encodeOp (.sysTransfer n)⟩] }

theorem kindOf_system : kindOf systemProgram = some .system := by simp [kindOf]

/-- Non-vacuity: for any policy that allows the System program and the destination, a plain
transfer of `n` lamports is accepted exactly when `n` plus the 5000-lamport base fee fits the SOL
cap. So acceptance happens, and the cap boundary is exact. -/
theorem nonvacuous_sol_transfer (p : Policy) (dest bh : Pubkey) (n : Nat) (hn : n < 2 ^ 64)
    (h1 : p.agent ≠ dest) (h2 : p.agent ≠ systemProgram) (h3 : dest ≠ systemProgram)
    (hs : systemProgram ∈ p.programs) (hd : dest ∈ p.destinations)
    (h22 : systemProgram ≠ token2022Program) (hcb : systemProgram ≠ computeBudgetProgram) :
    checkMsg p (transferMsg p.agent dest bh n) = .accept ↔ n + 5000 ≤ p.solCap := by
  have hdec : decodeOp .system (encodeOp (.sysTransfer n)) = some (.sysTransfer n) :=
    G5_roundtrip (.sysTransfer n) hn
  have hop : opOf (transferMsg p.agent dest bh n) ⟨2, [0, 1], encodeOp (.sysTransfer n)⟩ =
      some (.sysTransfer n) := by
    simp [opOf, progOf, transferMsg, kindOf_system, hdec]
  rw [checkMsg_accept_iff]
  simp only [transferMsg] at hop
  simp [headerOk, transferMsg, ixCheck_none_iff, progOf, acctsOf, Allowed, cbUnique, capsOk,
    ops, spends, spent, spendOf, feeOf, cuLimitOf, cuPriceOf, Policy.cap, h1, h2, h3,
    hs, hd, h22, hcb, hop]
  omega

end LeanGuard
