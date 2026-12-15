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
      ∃ r ∈ p.payouts, ∃ v amt,
        accts = [r.escrow, r.commitment, r.committer, v, keyAt r.escrowData 36, r.payToAccount, token2022Program,
          keyAt r.escrowData 248] ∧ payout = r.payTo ∧
        escrowVaultAmount r.escrowData = some (v, amt) ∧ amt ≤ r.amount
  | .esc (.commit h), accts =>
      ∃ c ∈ p.commits, ∃ cp, accts = [p.agent, c.escrow, cp, systemProgram, p.agent] ∧
        h = sha256 (c.proofHash ++ c.payTo ++ c.salt) ∧ (escrowBond c.escrowData).isSome
  | .tokBurnChecked a _, accts =>
      ∃ x ∈ p.burns, accts = [x.account, x.mint, p.agent] ∧ x.amount = a
  | .ataCreateIdempotent, accts =>
      ∃ x ∈ p.atas, ∃ tp, accts = [p.agent, x.ata, x.owner, x.mint, systemProgram, tp] ∧
        (tp = tokenProgram ∨ tp = token2022Program)
  | .memo _, accts => ∀ a ∈ accts, a = p.agent
  | _, _ => False

theorem releaseOk_iff (r : Payout) (payout : Pubkey) (accts : List Pubkey) :
    releaseOk r payout accts = true ↔ ∃ v amt,
      accts = [r.escrow, r.commitment, r.committer, v, keyAt r.escrowData 36, r.payToAccount, token2022Program,
        keyAt r.escrowData 248] ∧ payout = r.payTo ∧
      escrowVaultAmount r.escrowData = some (v, amt) ∧ amt ≤ r.amount := by
  unfold releaseOk
  split
  · rename_i e c k v mint t tp ver
    split
    · rename_i v' amt he
      simp only [decide_eq_true_eq, List.cons.injEq, and_true]
      constructor
      · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩
        exact ⟨_, amt, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, he, h⟩
      · rintro ⟨v'', amt', ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, he', h⟩
        rw [he] at he'
        cases he'
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h⟩
    · rename_i he
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro v'' amt' _ _ he'
      simp [he'] at he
  · rename_i hne
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro v amt ha
    exact absurd ha (hne _ _ _ _ _ _ _ _)

theorem ruleCheck_none_iff (p : Policy) (op : Op) (accts : List Pubkey) :
    ruleCheck p op accts = none ↔ Allowed p op accts := by
  cases op with
  | esc e =>
    cases e with
    | commit h =>
      rcases accts with _ | ⟨k, _ | ⟨e, _ | ⟨cp, _ | ⟨s, _ | ⟨att, _ | ⟨x, rest⟩⟩⟩⟩⟩⟩ <;>
        try (simp [ruleCheck, Allowed, Op.forbidden]; done)
      simp only [ruleCheck, Allowed]
      constructor
      · intro hr
        split at hr
        · cases hr
        rename_i h1
        split at hr
        · cases hr
        rename_i h2
        split at hr
        · rename_i hany
          obtain ⟨c, hc, hok⟩ := List.any_eq_true.1 hany
          simp only [commitOk, Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨⟨he, hh⟩, hb⟩ := hok
          have hk : k = p.agent := Classical.byContradiction fun hx => h1 (Or.inl hx)
          have ha : att = p.agent := Classical.byContradiction fun hx => h1 (Or.inr hx)
          have hs : s = systemProgram := Classical.byContradiction h2
          subst hk ha hs he
          exact ⟨c, hc, cp, rfl, hh, hb⟩
        · cases hr
      · rintro ⟨c, hc, cp', heq, hh, hb⟩
        simp only [List.cons.injEq, and_true] at heq
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
        have hany : p.commits.any (commitOk · h c.escrow) = true :=
          List.any_eq_true.2 ⟨c, hc, by simp [commitOk, hh, hb]⟩
        simp [hany]
    | _ =>
      unfold ruleCheck <;> (repeat' split) <;>
        simp_all [Allowed, Op.forbidden, List.any_eq_true, releaseOk_iff] <;> assumption
  | tokBurnChecked a d =>
    rcases accts with _ | ⟨acct, _ | ⟨mint, _ | ⟨auth, _ | ⟨x, rest⟩⟩⟩⟩ <;> simp [ruleCheck, Allowed, Op.forbidden]
    by_cases hk : auth = p.agent <;> simp_all [burnOk]
    constructor
    · rintro ⟨x, hx, h1, h2, h3⟩
      exact ⟨x, hx, ⟨h1.symm, h2.symm⟩, h3⟩
    · rintro ⟨x, hx, ⟨h1, h2⟩, h3⟩
      exact ⟨x, hx, h1.symm, h2.symm, h3⟩
  | ataCreateIdempotent =>
    rcases accts with _ | ⟨payer, _ | ⟨ata, _ | ⟨owner, _ | ⟨mint, _ | ⟨s, _ | ⟨tp, _ | ⟨x, rest⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [ruleCheck, Allowed, Op.forbidden]
    by_cases hk : payer = p.agent <;> by_cases hs : s = systemProgram <;> simp_all [ataOk]
    by_cases ht : tp = tokenProgram ∨ tp = token2022Program
    · have hn : ¬ (¬ tp = tokenProgram ∧ ¬ tp = token2022Program) := fun ⟨a, b⟩ => ht.elim a b
      simp only [hn, ↓reduceIte]
      constructor
      · intro hr
        split at hr
        · rename_i hx
          obtain ⟨x, hx, h1, h2, h3⟩ := hx
          exact ⟨x, hx, tp, ⟨h1.symm, h2.symm, h3.symm, rfl⟩, ht⟩
        · cases hr
      · rintro ⟨x, hx, tp1, ⟨h1, h2, h3, rfl⟩, -⟩
        have hc : ∃ x, x ∈ p.atas ∧ x.ata = ata ∧ x.owner = owner ∧ x.mint = mint := ⟨x, hx, h1.symm, h2.symm, h3.symm⟩
        simp only [hc, ↓reduceIte]
    · have hn : ¬ tp = tokenProgram ∧ ¬ tp = token2022Program := ⟨fun a => ht (.inl a), fun b => ht (.inr b)⟩
      simp only [hn, not_false_eq_true, and_self, ↓reduceIte]
      constructor
      · intro hr; cases hr
      · rintro ⟨x, -, tp1, ⟨-, -, -, rfl⟩, h⟩
        exact absurd h ht
  | memo t => simp [ruleCheck, Allowed, List.all_eq_true]
  | _ =>
    unfold ruleCheck <;> (repeat' split) <;> simp_all [Allowed, Op.forbidden] <;>
      exact ⟨_, _, _, ⟨rfl, rfl, rfl⟩, by assumption, by assumption⟩


theorem ixCheck_none_iff (p : Policy) (m : Msg) (ix : CIx) :
    ixCheck p m ix = none ↔
      (0 < ix.progIdx ∧ ix.progIdx < m.keys.length ∧ ∀ a ∈ ix.accts, a < m.keys.length) ∧
      progOf m ix ∈ p.programs ∧
      ∃ op, opOf m ix = some op ∧ Allowed p op (acctsOf m ix) := by
  unfold ixCheck
  (repeat' split) <;> simp_all [← ruleCheck_none_iff]
  rename_i hbad
  intro a b c
  obtain ⟨x, hx, hle⟩ := hbad a b
  exact absurd (c x hx) (by omega)

theorem checkMsg_accept_iff (p : Policy) (m : Msg) :
    checkMsg p m = .accept ↔
      headerOk p m = true ∧ signersOk p m = true ∧ m.keys.Nodup ∧
      (∀ ix ∈ m.ixs, ixCheck p m ix = none) ∧ recordsOk p m = true ∧ cbUnique m = true ∧ capsOk p m = true := by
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
    ∃ m, decodeTx b = .ok m ∧ headerOk p m = true ∧ signersOk p m = true ∧ m.keys.Nodup ∧
      (∀ ix ∈ m.ixs, (0 < ix.progIdx ∧ ix.progIdx < m.keys.length ∧
          ∀ a ∈ ix.accts, a < m.keys.length) ∧
        progOf m ix ∈ p.programs ∧
        ∃ op, opOf m ix = some op ∧ Allowed p op (acctsOf m ix)) ∧
      cbUnique m = true ∧ capsOk p m = true := by
  obtain ⟨m, hd, ha⟩ := check_accept h
  obtain ⟨h1, h2, h3, h4, -, h5, h6⟩ := (checkMsg_accept_iff p m).1 ha
  exact ⟨m, hd, h1, h2, h3, fun ix hix => (ixCheck_none_iff p m ix).1 (h4 ix hix), h5, h6⟩

/-! ## G2 spend caps -/

theorem spent_token_le {p : Policy} {m : Msg} (h : capsOk p m = true) (mint : Pubkey) :
    spent p m (.token mint) ≤ p.cap (.token mint) := by
  simp only [capsOk, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true, List.all_eq_true] at h
  by_cases hx : ∃ e ∈ spends p m, e.1 = .token mint
  · obtain ⟨e, he, hm⟩ := hx
    simpa [hm] using h.2 e he
  · have : (spends p m).filter (·.1 = Asset.token mint) = [] := by
      simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
      exact fun e he hm => hx ⟨e, he, hm⟩
    simp [spent, this]

/-- G2: in an accepted transaction, SOL moved by decoded System transfers plus the worst-case
fee is within the SOL cap, and for every mint the gross `TransferChecked` amount is within
that mint's cap (cap 0 for mints the policy does not list). Per transaction only. -/
theorem G2_spend_caps {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ spent p m .sol + feeOf m ≤ p.solCap ∧
      ∀ mint, spent p m (.token mint) ≤ p.cap (.token mint) := by
  obtain ⟨m, hd, -, -, -, -, -, hc⟩ := accept_facts h
  refine ⟨m, hd, ?_, spent_token_le hc⟩
  simp only [capsOk, decide_eq_true_eq, Bool.decide_and, Bool.and_eq_true] at hc
  exact hc.1

/-- G2 fee: `feeOf` is at least the fee the runtime charges. With no `SetComputeUnitLimit`, Agave
(`calculate_default_compute_unit_limit`) allocates 3,000 CU per builtin instruction, Compute Budget included, and
200,000 per other instruction, capped at 1.4M; for any split of the instructions into `nb` builtins and `nnb` others,
5000 per signature plus ceil(price × limit / 10⁶) is at most `feeOf`. Found by the 15 Dec T3 audit (GPT-6.1 Sol,
GPT-6 Astra): `feeOf` used to give Compute Budget instructions 0 CU. -/
theorem G2_fee_covers_runtime (m : Msg) (nb nnb : Nat) (h : nb + nnb = m.ixs.length) :
    5000 * m.header.numSig +
      ((cuPriceOf m).getD 0 * min 1400000 ((cuLimitOf m).getD (3000 * nb + 200000 * nnb)) + 999999) / 1000000
      ≤ feeOf m := by
  unfold feeOf
  refine Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)) _
  cases cuLimitOf m <;> simp <;> omega

/-- G2 fee control: a lone `SetComputeUnitPrice(100000)` with no limit costs 5,000 + ceil(100,000 × 3,000 / 10⁶) =
5,300 lamports on chain, so a 5,000-lamport SOL cap must reject it. `feeOf` counts it 200,000 CU: 25,000. -/
def cbPriceOnly : Msg :=
  { versioned := false, header := ⟨1, 0, 1⟩, keys := [List.replicate 32 1, computeBudgetProgram],
    blockhash := List.replicate 32 9, ixs := [⟨1, [], [3, 160, 134, 1, 0, 0, 0, 0, 0]⟩] }

def cbPricePolicy : Policy where
  agent := List.replicate 32 1
  programs := [computeBudgetProgram]
  solCap := 5000
  tokenCaps := []
  tokenAccounts := []
  destinations := []
  maxCuPrice := 100000

theorem g2_cb_price_only : feeOf cbPriceOnly = 25000 ∧ checkMsg cbPricePolicy cbPriceOnly = .reject .overSpend := by
  decide +kernel

/-- G2 (shape): every instruction of an accepted transaction is one of the four allowed
effects with its exact account list; transfers are signed by the agent as source/authority,
go to an allowlisted destination, and token transfers come from a registered (source, mint). -/
theorem G2_closed_effects {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs, ∃ op, opOf m ix = some op ∧ Allowed p op (acctsOf m ix) := by
  obtain ⟨m, hd, -, -, -, hix, -⟩ := accept_facts h
  exact ⟨m, hd, fun ix hx => (hix ix hx).2.2⟩

/-! ## G3 no authority operations -/

/-- G3: an accepted transaction contains no unchecked Transfer, unchecked Burn, Approve, ApproveChecked,
SetAuthority or CloseAccount (SPL Token or Token-2022), and no escrow open, withdraw, close_commitment or
rotate_attestor. -/
theorem G3_no_authority_ops {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs, ∀ op, opOf m ix = some op → op.forbidden = false := by
  obtain ⟨m, hd, -, -, -, hix, -⟩ := accept_facts h
  refine ⟨m, hd, fun ix hx op hop => ?_⟩
  obtain ⟨op', hop', hal⟩ := (hix ix hx).2.2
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
  obtain ⟨op, hop', -⟩ := (hall ix hix).2.2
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

/-- G4d: acceptance implies a complete parse; the signers are exactly the policy's (the agent alone, or the fee payer
then the agent), in that order and distinct, with the fee payer writable; no duplicate keys; all indexes in range;
and the program is never key 0. -/
theorem G4_structure {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ m.header.numSig = p.signers.length ∧ m.header.numROSigned + 1 ≤ p.signers.length ∧
      m.keys.take p.signers.length = p.signers ∧ p.signers.Nodup ∧ m.keys.Nodup ∧
      ∀ ix ∈ m.ixs, 0 < ix.progIdx ∧ ix.progIdx < m.keys.length ∧ ∀ a ∈ ix.accts, a < m.keys.length := by
  obtain ⟨m, hd, hh, hs, hn, hix, -⟩ := accept_facts h
  simp only [headerOk, signersOk, decide_eq_true_eq] at hh hs
  exact ⟨m, hd, hh.1, hh.2.1, hs.1, hs.2, hn, fun ix hx => (hix ix hx).1⟩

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
      decodeComputeBudget, decodeAta, done, readLE_encLE, readLE_encLE_nil]

/-! ## G6 / G7 escrow payouts -/

/-- G6: every escrow release in an accepted transaction matches a recorded payout `r`: it names `r.escrow`, the recorded
commitment and committer, and the mint and verifier in the recorded escrow data (offsets 36, 248), pays
the payout wallet `r.payTo` (release data) into `r.payToAccount` through Token-2022, and the escrow data recorded
with `r` has this release's vault and a reward of at most `r.amount`. The escrow pays the reward in its own data
(core `release`: `amount: f.e.amount`); that the recorded data is the chain's is assumed, not proved. -/
theorem G6_escrow_payout {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs, ∀ ph payout salt pr pv,
      opOf m ix = some (.esc (.release ph payout salt pr pv)) →
      ∃ r ∈ p.payouts, payout = r.payTo ∧ ∃ v amt,
        acctsOf m ix = [r.escrow, r.commitment, r.committer, v, keyAt r.escrowData 36, r.payToAccount, token2022Program,
          keyAt r.escrowData 248] ∧
        escrowVaultAmount r.escrowData = some (v, amt) ∧ amt ≤ r.amount := by
  obtain ⟨m, hd, -, -, -, hix, -⟩ := accept_facts h
  refine ⟨m, hd, fun ix hx ph payout salt pr pv hop => ?_⟩
  obtain ⟨op, hop', hal⟩ := (hix ix hx).2.2
  rw [hop] at hop'
  cases hop'
  obtain ⟨r, hr, v, amt, ha, hp, he, hle⟩ := hal
  exact ⟨r, hr, hp, v, amt, ha, he, hle⟩

theorem kindOf_escrow : kindOf escrowProgram = some .escrow := by decide

/-- G7: in an accepted transaction every instruction to the escrow program decodes as a release or a commit: no
open, withdraw (refund or sweep), close_commitment or rotate_attestor, and no undecodable escrow data. -/
theorem G7_escrow_release_only {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs, progOf m ix = escrowProgram →
      (∃ ph payout salt pr pv, opOf m ix = some (.esc (.release ph payout salt pr pv))) ∨
      ∃ hash, opOf m ix = some (.esc (.commit hash)) := by
  obtain ⟨m, hd, -, -, -, hix, -⟩ := accept_facts h
  refine ⟨m, hd, fun ix hx hp => ?_⟩
  obtain ⟨op, hop, hal⟩ := (hix ix hx).2.2
  have : ∃ e, op = .esc e := by
    simp only [opOf, hp, kindOf_escrow, Option.bind_some, decodeOp, Option.map_eq_some_iff] at hop
    obtain ⟨e, -, rfl⟩ := hop
    exact ⟨e, rfl⟩
  obtain ⟨e, rfl⟩ := this
  cases e <;> simp_all [Allowed]

/-- G8: every escrow commit in an accepted transaction matches a recorded commit `c`: the agent commits (and attests)
to `c.escrow`, and the commitment is `sha256(c.proofHash ‖ c.payTo ‖ c.salt)`, so the only payout a later release
can reveal for it is `c.payTo`. That `sha256` is FIPS 180-4 SHA-256 is tested, not proved. -/
theorem G8_escrow_commit {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs, ∀ hash, opOf m ix = some (.esc (.commit hash)) →
      ∃ c ∈ p.commits, hash = sha256 (c.proofHash ++ c.payTo ++ c.salt) ∧
        ∃ cp, acctsOf m ix = [p.agent, c.escrow, cp, systemProgram, p.agent] := by
  obtain ⟨m, hd, -, -, -, hix, -⟩ := accept_facts h
  refine ⟨m, hd, fun ix hx hash hop => ?_⟩
  obtain ⟨op, hop', hal⟩ := (hix ix hx).2.2
  rw [hop] at hop'
  cases hop'
  obtain ⟨c, hc, cp, ha, hh, -⟩ := hal
  exact ⟨c, hc, hh, cp, ha⟩

/-- G9: every `BurnChecked` in an accepted transaction is a recorded burn (that account, that mint, exactly that
amount, the agent as authority), and every associated token account `CreateIdempotent` is a recorded one, paid by
the agent, through the System program and a token program. -/
theorem G9_burns_and_atas {p : Policy} {b : Bytes} (h : check p b = .accept) :
    ∃ m, decodeTx b = .ok m ∧ ∀ ix ∈ m.ixs,
      (∀ a d, opOf m ix = some (.tokBurnChecked a d) →
        ∃ x ∈ p.burns, acctsOf m ix = [x.account, x.mint, p.agent] ∧ x.amount = a) ∧
      (opOf m ix = some .ataCreateIdempotent →
        ∃ x ∈ p.atas, ∃ tp, acctsOf m ix = [p.agent, x.ata, x.owner, x.mint, systemProgram, tp] ∧
          (tp = tokenProgram ∨ tp = token2022Program)) := by
  obtain ⟨m, hd, -, -, -, hix, -⟩ := accept_facts h
  refine ⟨m, hd, fun ix hx => ⟨fun a d hop => ?_, fun hop => ?_⟩⟩ <;>
  · obtain ⟨op, hop', hal⟩ := (hix ix hx).2.2
    rw [hop] at hop'
    cases hop'
    exact hal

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
    (hf : p.feePayer = none) (h1 : p.agent ≠ dest) (h2 : p.agent ≠ systemProgram) (h3 : dest ≠ systemProgram)
    (hs : systemProgram ∈ p.programs) (hd : dest ∈ p.destinations) :
    checkMsg p (transferMsg p.agent dest bh n) = .accept ↔ n + 5000 ≤ p.solCap := by
  have hdec : decodeOp .system (encodeOp (.sysTransfer n)) = some (.sysTransfer n) :=
    G5_roundtrip (.sysTransfer n) hn
  have hop : opOf (transferMsg p.agent dest bh n) ⟨2, [0, 1], encodeOp (.sysTransfer n)⟩ =
      some (.sysTransfer n) := by
    simp [opOf, progOf, transferMsg, kindOf_system, hdec]
  rw [checkMsg_accept_iff]
  simp only [transferMsg] at hop
  simp [headerOk, signersOk, Policy.signers, hf, transferMsg, ixCheck_none_iff, progOf, acctsOf, Allowed, cbUnique, capsOk,
    ops, spends, spent, spendOf, feeOf, recordsOk, useRecord, cuLimitOf, cuPriceOf, Policy.cap, h1, h2, h3,
    hs, hd, hop]
  omega

end LeanGuard
