/-!
# USB sample packing (E3, proof 3)

C++: `backends/usb/usb_pack.h` `storeLE<1..4>` (l.51-69), `shiftWire` (l.89-94),
`gainInt32/24/16` (l.97-118), `loadInt24` (l.151-159), `packInt32/16/24` (l.120-173).
Covering tests: `tests/dsp_null_test.cpp` group 4 ("USB wire packing", int16/24/32, all
subslots, exact equality against frozen copies of the pre-refactor code).

MODEL, not the C++: integers (`Int`/`Nat`), arbitrary precision; `int32_t` wrap is
`wrap32`; bytes are `Nat < 256`. The host is assumed little-endian (the header has a
`static_assert`), so the `memcpy`-based `storeLE<2>/<4>` equal the byte stores modelled
here. The float gain multiplication `v * gain` is NOT modelled (IEEE float rounding);
only the saturation that follows it is, with the float result truncated to an arbitrary
integer `t`. NOT proved: UAC descriptor parsing, `n`/stride bookkeeping, the dispatch switch.
-/

namespace AeProofs.UsbPack

/-- Two's complement `int32_t` reinterpretation of `z mod 2^32`. -/
def wrap32 (z : Int) : Int := (z + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

theorem wrap32_id (z : Int) (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) : wrap32 z = z := by
  unfold wrap32
  have : (z + 2 ^ 31) % 2 ^ 32 = z + 2 ^ 31 := Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- Interpret `x` (taken modulo `2^S`) as a signed `S`-bit value. -/
def sext (S : Nat) (x : Int) : Int :=
  let m := x % 2 ^ S
  if m < 2 ^ (S - 1) then m else m - 2 ^ S

/-- Sign extension is the inverse of reduction mod `2^S` on the signed `S`-bit range. -/
theorem sext_id (S : Nat) (hS : 1 ≤ S) (w : Int) (h1 : -(2 ^ (S - 1) : Int) ≤ w)
    (h2 : w < 2 ^ (S - 1)) : sext S w = w := by
  have hP : (2 : Int) ^ S = 2 * 2 ^ (S - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  unfold sext
  simp only
  by_cases hw : 0 ≤ w
  · rw [Int.emod_eq_of_lt hw (by omega)]; simp [h2]
  · have : w % 2 ^ S = w + 2 ^ S := by
      have h := Int.add_mul_emod_self_left w (2 ^ S) 1
      rw [Int.mul_one] at h
      rw [← h]; exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]
    have : ¬ (w + 2 ^ S < 2 ^ (S - 1)) := by omega
    simp only [this, ite_false]; omega

/-! ### Little-endian store of the low `Sub` bytes (usb_pack.h:51-69) -/

/-- Byte `i` of `u` (little-endian order): `(u >> 8i) & 0xFF`. -/
def byteAt (u : Nat) (i : Nat) : Nat := u / 256 ^ i % 256

/-- Reassemble `n` bytes little-endian. -/
def loadLE (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | k + 1 => loadLE k f + f k * 256 ^ k

/-- Storing `n` low bytes of `u` and reassembling them gives `u mod 256^n`. -/
theorem load_store (u n : Nat) : loadLE n (byteAt u) = u % 256 ^ n := by
  induction n with
  | zero => simp [loadLE, Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    unfold loadLE
    rw [ih, Nat.mod_pow_succ, byteAt]; ac_rfl

/-- The unsigned image of an int32 (`static_cast<uint32_t>(wire)`). -/
def u32 (w : Int) : Nat := (w % 2 ^ 32).toNat

theorem u32_mod (w : Int) (n : Nat) (hn : n ≤ 4) :
    ((u32 w % 256 ^ n : Nat) : Int) = w % 256 ^ n := by
  have hd : (256 : Int) ^ n ∣ 2 ^ 32 := by
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with h | h | h | h | h <;> subst h <;> decide
  have h0 : 0 ≤ w % 2 ^ 32 := Int.emod_nonneg w (by decide)
  have : ((u32 w : Nat) : Int) = w % 2 ^ 32 := by unfold u32; omega
  rw [Int.natCast_emod, this]
  have : ((256 ^ n : Nat) : Int) = 256 ^ n := by simp
  rw [this]
  exact Int.emod_emod_of_dvd _ hd

/-- Core theorem: storing the low `Sub` bytes (1..4) of an int32 `wire` little-endian and
reading them back with sign extension from `8*Sub` bits yields `wire` itself whenever
`wire` fits in `8*Sub` signed bits. C++ `storeLE<Sub>` (usb_pack.h:51-69). -/
theorem store_load_roundtrip (Sub : Nat) (h1 : 1 ≤ Sub) (h2 : Sub ≤ 4) (w : Int)
    (hw1 : -(2 ^ (8 * Sub - 1) : Int) ≤ w) (hw2 : w < 2 ^ (8 * Sub - 1)) :
    sext (8 * Sub) (loadLE Sub (byteAt (u32 w)) : Int) = w := by
  rw [load_store]
  have e : (256 : Nat) ^ Sub = 2 ^ (8 * Sub) := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
  have := u32_mod w Sub h2
  have e2 : ((256 : Int)) ^ Sub = 2 ^ (8 * Sub) := by
    rw [show (256 : Int) = 2 ^ 8 by decide, ← Int.pow_mul]
  rw [e2] at this
  rw [this]
  unfold sext
  simp only [Int.emod_emod_of_dvd _ (Int.dvd_refl _)]
  have := sext_id (8 * Sub) (by omega) w hw1 hw2
  unfold sext at this
  simpa using this

/-! ### Shift into the subslot (usb_pack.h:89-94) -/

/-- `shiftWire<Shift>` with `Shift >= 0`: `(int32_t)((uint32_t)v << Shift)`. -/
def shiftUp (v : Int) (k : Nat) : Int := wrap32 (v * 2 ^ k)
/-- `shiftWire<Shift>` with `Shift < 0`: arithmetic `v >> k` (floor). -/
def shiftDown (v : Int) (k : Nat) : Int := v / 2 ^ k

/-- Subslot at least as wide as the source (`S = 8*Sub >= B`, `B` = source bits), unity
gain: `kShift = S - B`; the shifted wire is exactly `v * 2^(S-B)` (no wrap, low `S-B` bits
zero) and the bytes written reload to it. Covers int16 into Sub 2..4, int24 into Sub 3..4,
int32 into Sub 4. -/
theorem slot_up (Sub B : Nat) (h1 : 1 ≤ Sub) (h2 : Sub ≤ 4) (hB : B ≤ 8 * Sub) (hB1 : 1 ≤ B)
    (v : Int) (hv1 : -(2 ^ (B - 1) : Int) ≤ v) (hv2 : v < 2 ^ (B - 1)) :
    shiftUp v (8 * Sub - B) = v * 2 ^ (8 * Sub - B) ∧
    (2 : Int) ^ (8 * Sub - B) ∣ shiftUp v (8 * Sub - B) ∧
    sext (8 * Sub) (loadLE Sub (byteAt (u32 (shiftUp v (8 * Sub - B)))) : Int)
      = v * 2 ^ (8 * Sub - B) := by
  have hP : (2 : Int) ^ (B - 1) * 2 ^ (8 * Sub - B) = 2 ^ (8 * Sub - 1) := by
    rw [← Int.pow_add]; congr 1; omega
  have hS : (0 : Int) < 2 ^ (8 * Sub - B) := Int.pow_pos (by decide)
  have a1 : -(2 ^ (B - 1) : Int) * 2 ^ (8 * Sub - B) ≤ v * 2 ^ (8 * Sub - B) :=
    Int.mul_le_mul_of_nonneg_right hv1 (Int.le_of_lt hS)
  have a2 : (v + 1) * 2 ^ (8 * Sub - B) ≤ 2 ^ (B - 1) * 2 ^ (8 * Sub - B) :=
    Int.mul_le_mul_of_nonneg_right hv2 (Int.le_of_lt hS)
  rw [Int.neg_mul] at a1
  rw [Int.add_mul, Int.one_mul] at a2
  have hq : (2 : Int) ^ (8 * Sub - 1) ≤ 2 ^ 31 := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 8 * Sub - 1 ≤ 31 by omega)
    exact_mod_cast this
  have e : shiftUp v (8 * Sub - B) = v * 2 ^ (8 * Sub - B) := by
    unfold shiftUp; apply wrap32_id <;> omega
  refine ⟨e, ?_, ?_⟩
  · rw [e]; exact Int.dvd_mul_left _ _
  · rw [e]
    apply store_load_roundtrip Sub h1 h2 <;> omega

/-- Subslot narrower than the source (`S < B`), unity gain: the wire is the arithmetic
shift `v >> (B - S)`, which fits in `S` signed bits, and the bytes reload to it. Covers
int16 into Sub 1, int24 into Sub 1..2, int32 into Sub 1..3 (the LSBs are dropped, the
MSBs and the sign survive). -/
theorem slot_down (Sub B : Nat) (h1 : 1 ≤ Sub) (h2 : Sub ≤ 4) (hB : 8 * Sub < B) (hB1 : B ≤ 32)
    (v : Int) (hv1 : -(2 ^ (B - 1) : Int) ≤ v) (hv2 : v < 2 ^ (B - 1)) :
    -(2 ^ (8 * Sub - 1) : Int) ≤ shiftDown v (B - 8 * Sub) ∧
    shiftDown v (B - 8 * Sub) < 2 ^ (8 * Sub - 1) ∧
    sext (8 * Sub) (loadLE Sub (byteAt (u32 (shiftDown v (B - 8 * Sub)))) : Int)
      = shiftDown v (B - 8 * Sub) := by
  have hP : (2 : Int) ^ (8 * Sub - 1) * 2 ^ (B - 8 * Sub) = 2 ^ (B - 1) := by
    rw [← Int.pow_add]; congr 1; omega
  have hS : (0 : Int) < 2 ^ (B - 8 * Sub) := Int.pow_pos (by decide)
  have b1 : -(2 ^ (8 * Sub - 1) : Int) ≤ v / 2 ^ (B - 8 * Sub) := by
    apply (Int.le_ediv_iff_mul_le hS).2
    rw [Int.neg_mul, hP]; exact hv1
  have b2 : v / 2 ^ (B - 8 * Sub) < 2 ^ (8 * Sub - 1) := by
    apply (Int.ediv_lt_iff_lt_mul hS).2
    rw [hP]; exact hv2
  unfold shiftDown
  exact ⟨b1, b2, store_load_roundtrip Sub h1 h2 _ b1 b2⟩

/-! ### Packed 24-bit load (usb_pack.h:151-159) -/

/-- `loadInt24`: bytes into bits 8..31 of a uint32, reinterpret as int32, arithmetic `>> 8`. -/
def loadInt24 (b0 b1 b2 : Nat) : Int := wrap32 (b0 * 2 ^ 8 + b1 * 2 ^ 16 + b2 * 2 ^ 24) / 2 ^ 8

/-- `loadInt24` is the sign-extended 24-bit little-endian value (sign bit = bit 7 of the
third byte), always in `[-2^23, 2^23)`. -/
theorem loadInt24_sext (b0 b1 b2 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) :
    loadInt24 b0 b1 b2 = (if b2 < 128 then (b0 + 256 * b1 + 65536 * b2 : Int)
                          else (b0 + 256 * b1 + 65536 * b2 : Int) - 2 ^ 24) ∧
    -(2 ^ 23 : Int) ≤ loadInt24 b0 b1 b2 ∧ loadInt24 b0 b1 b2 < 2 ^ 23 := by
  unfold loadInt24 wrap32
  split <;> omega

/-- Unity-gain `packInt24<3>` (the 24-bit packed source into a 3-byte subslot) is the
identity on bytes: load with sign extension, shift 0, store 3 bytes LE. -/
theorem int24_to_sub3_identity (b0 b1 b2 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) :
    let v := loadInt24 b0 b1 b2
    let u := u32 v
    u % 256 = b0 ∧ u / 256 % 256 = b1 ∧ u / 65536 % 256 = b2 := by
  simp only
  have := loadInt24_sext b0 b1 b2 h0 h1 h2
  generalize loadInt24 b0 b1 b2 = v at this
  unfold u32
  obtain ⟨e, l, u⟩ := this
  have hm : (v % 2 ^ 32).toNat % 2 ^ 24 = b0 + 256 * b1 + 65536 * b2 := by
    split at e <;> omega
  omega

/-! ### Gain saturation (usb_pack.h:97-118) -/

/-- Saturating clamp applied after the float gain (model: `t` is the float result
truncated to an integer). Result is always inside `[lo, hi]`, so the following
`slot_up`/`slot_down` hypotheses hold and a clipped sample never wraps around. -/
def sat (lo hi t : Int) : Int := if t > hi then hi else if t < lo then lo else t

theorem sat_range (lo hi t : Int) (h : lo ≤ hi) : lo ≤ sat lo hi t ∧ sat lo hi t ≤ hi := by
  unfold sat; split <;> (try split) <;> omega

/-- The constants: int16 `[-2^15, 2^15-1]`, int24 `[-2^23, 2^23-1]` fit their source
range exactly (`gainInt16/24`), and `kInt32MaxF = 2147483520 = 2^31 - 128` is the largest
multiple of 128 (the float spacing in `[2^30, 2^31)`) below `2^31`, so it is the largest
float that converts to int32 without overflow; `2^31 - 128` is representable
(`128 * (2^24 - 1)`, 24-bit mantissa). `(float)INT32_MAX` would round to `2^31`: UB on
conversion, which is why wire_scale.h:33 does not use it. -/
theorem kInt32MaxF_largest :
    (2147483520 : Int) = 2 ^ 31 - 128 ∧ (2147483520 : Nat) = 128 * (2 ^ 24 - 1) ∧
    (∀ n : Nat, n % 128 = 0 → n < 2 ^ 31 → n ≤ 2147483520) := by
  refine ⟨by decide, by decide, fun n h1 h2 => by omega⟩

/-- Int32 gain path: after `sat (-2^31) 2147483520` the value is within int32, so
`shiftWire<0>` (Sub = 4) is exact. -/
theorem gainInt32_in_range (t : Int) :
    -(2 ^ 31 : Int) ≤ sat (-(2 ^ 31)) 2147483520 t ∧ sat (-(2 ^ 31)) 2147483520 t < 2 ^ 31 := by
  have := sat_range (-(2 ^ 31)) 2147483520 t (by decide)
  omega

#print axioms sext_id
#print axioms load_store
#print axioms store_load_roundtrip
#print axioms slot_up
#print axioms slot_down
#print axioms loadInt24_sext
#print axioms int24_to_sub3_identity
#print axioms sat_range
#print axioms kInt32MaxF_largest
#print axioms gainInt32_in_range

end AeProofs.UsbPack
