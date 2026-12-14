/-! Byte-level helpers: little-endian integers, fixed-size reads, Solana compact-u16. -/

namespace LeanGuard

abbrev Bytes := List UInt8
/-- A 32-byte account address. Length is enforced by the decoder. -/
abbrev Pubkey := List UInt8

/-- Little-endian decode of a byte list. -/
def decLE : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decLE bs

/-- Little-endian encode of `n` into exactly `w` bytes (keeps `n % 256^w`). -/
def encLE : Nat → Nat → Bytes
  | 0, _ => []
  | w + 1, n => UInt8.ofNat (n % 256) :: encLE w (n / 256)

theorem encLE_length (w n : Nat) : (encLE w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encLE, ih]

theorem decLE_encLE (w n : Nat) : decLE (encLE w n) = n % 256 ^ w := by
  induction w generalizing n with
  | zero => simp [encLE, decLE, Nat.mod_one]
  | succ w ih =>
    simp only [encLE, decLE, ih]
    rw [Nat.pow_succ', Nat.mod_mul]
    have : (UInt8.ofNat (n % 256)).toNat = n % 256 := by simp
    omega

/-- Read exactly `w` bytes; fail if fewer remain. -/
def takeN (w : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  if w ≤ bs.length then some (bs.take w, bs.drop w) else none

theorem takeN_append (k r : Bytes) : takeN k.length (k ++ r) = some (k, r) := by
  simp [takeN]

/-- Read a `w`-byte little-endian unsigned integer. -/
def readLE (w : Nat) (bs : Bytes) : Option (Nat × Bytes) :=
  (takeN w bs).map fun (k, r) => (decLE k, r)

theorem readLE_encLE (w n : Nat) (r : Bytes) (h : n < 256 ^ w) :
    readLE w (encLE w n ++ r) = some (n, r) := by
  have := takeN_append (encLE w n) r
  rw [encLE_length] at this
  simp [readLE, this, decLE_encLE, Nat.mod_eq_of_lt h]

/-- Solana compact-u16 ("short_vec") decode. Rejects non-canonical (aliased)
encodings and values above 0xffff, as the Solana runtime does. -/
def decCompact : Bytes → Option (Nat × Bytes)
  | [] => none
  | b0 :: r =>
    if b0 < 0x80 then some (b0.toNat, r) else
    match r with
    | [] => none
    | b1 :: r =>
      if b1 < 0x80 then
        if b1 = 0 then none else some (b0.toNat - 0x80 + 128 * b1.toNat, r)
      else
      match r with
      | [] => none
      | b2 :: r =>
        if b2 = 0 ∨ b2 > 3 then none
        else some (b0.toNat - 0x80 + 128 * (b1.toNat - 0x80) + 16384 * b2.toNat, r)

/-- Compact-u16 encode (canonical). -/
def encCompact (n : Nat) : Bytes :=
  if n < 0x80 then [UInt8.ofNat n]
  else if n < 0x4000 then [UInt8.ofNat (n % 128 + 128), UInt8.ofNat (n / 128)]
  else [UInt8.ofNat (n % 128 + 128), UInt8.ofNat (n / 128 % 128 + 128), UInt8.ofNat (n / 16384)]

end LeanGuard
