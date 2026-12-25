/-!
# Requantizer model (E3, proof 1)

C++: `core/include/core/dsp/requantize.h`, class `ae::Requantizer`
(`process` 71-118, `clampRound` 132-137, `pack` 138-140, `uniform`/`tpdf` 144-148).
Covering tests: `tests/requantize_test.cpp` (on-grid, error bound, edges),
`tests/dsp_null_test.cpp` (rounding primitive `round.h`).

MODEL, not the C++: a double is an integer `m` in units of `1/d` (d > 0), NaN is `none`.
The rounding primitive `roundHalfEven` (round.h:47) is modelled by the integer function
`roundHE` below, proved to be a nearest-integer rounding (`Nearest`); the range and error
theorems hold for ANY nearest rounding. NOT proved here: IEEE-754 behaviour of the real
`double` operations (`in * step`, `s + d`, `s - q`), the hardware `cvtsd2si`, the 32-bit path
`full32`, per-channel indexing, and statistical properties of the dither.
-/

namespace AeProofs.Requantize

/-- `ρ` rounds `m/d` to a nearest integer: `|d*ρ(m) - m| <= d/2`. -/
def Nearest (d : Int) (ρ : Int → Int) : Prop :=
  ∀ m, 2 * (d * ρ m - m) ≤ d ∧ 2 * (m - d * ρ m) ≤ d

/-- Round-half-even of `m/d` (model of `roundHalfEven`, round.h:47). -/
def roundHE (d : Int) (m : Int) : Int :=
  let q := m / d
  let r := m % d
  if 2 * r < d then q else if 2 * r > d then q + 1
  else if q % 2 = 0 then q else q + 1

/-- The model rounding is a nearest rounding (for d > 0). -/
theorem roundHE_nearest (d : Int) (hd : 0 < d) : Nearest d (roundHE d) := by
  intro m
  have h1 : m % d + d * (m / d) = m := Int.emod_add_mul_ediv m d
  have h2 : 0 ≤ m % d := Int.emod_nonneg m (by omega)
  have h3 : m % d < d := Int.emod_lt_of_pos m hd
  have e : d * (m / d + 1) = d * (m / d) + d := by rw [Int.mul_add, Int.mul_one]
  unfold roundHE
  simp only
  split
  · omega
  · split
    · omega
    · split <;> omega

/-- Model of `clampRound` (requantize.h:132-137): NaN -> 0, clamp to `[lo,hi]`, round.
`m = none` is NaN; `lo`, `hi` are in grid units, the value is `m/d`. -/
def clampRound (ρ : Int → Int) (d lo hi : Int) : Option Int → Int
  | none => 0
  | some m => ρ (if m < lo * d then lo * d else if m > hi * d then hi * d else m)

/-- Output range: for any input (incl. NaN) the result is in `[lo, hi]`.
C++ `Requantizer::clampRound`; covered by `requantize_test.cpp` testEdges
("over-range clamps to the grid ends"). Not proved: IEEE doubles, +-inf (modelled
as large ints). -/
theorem clampRound_range (ρ : Int → Int) (d lo hi : Int) (hd : 0 < d)
    (hρ : Nearest d ρ) (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (x : Option Int) :
    lo ≤ clampRound ρ d lo hi x ∧ clampRound ρ d lo hi x ≤ hi := by
  cases x with
  | none => simp [clampRound]; omega
  | some m =>
    simp only [clampRound]
    generalize hm : (if m < lo * d then lo * d else if m > hi * d then hi * d else m) = m'
    have hb : lo * d ≤ m' ∧ m' ≤ hi * d := by
      have : lo ≤ hi := by omega
      have : lo * d ≤ hi * d := Int.mul_le_mul_of_nonneg_right this (by omega)
      split at hm <;> (try split at hm) <;> omega
    obtain ⟨a, b⟩ := hρ m'
    have k1 : lo * d = d * lo := Int.mul_comm _ _
    have k2 : hi * d = d * hi := Int.mul_comm _ _
    constructor
    · refine Int.not_lt.mp (fun h => ?_)
      have : ρ m' ≤ lo - 1 := by omega
      have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hd)
      rw [Int.mul_sub, Int.mul_one] at this
      omega
    · refine Int.not_lt.mp (fun h => ?_)
      have : hi + 1 ≤ ρ m' := by omega
      have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hd)
      rw [Int.mul_add, Int.mul_one] at this
      omega

/-- NaN gives exactly 0 on the rounding-only path (N = 24, and `bits` 17..31):
C++ `process` rounding-only loop (requantize.h:84-91). Covered by `requantize_test.cpp`
testEdges ("NaN at 24 bits is exactly 0"). -/
theorem nan_is_zero_rounding_path (ρ : Int → Int) (d lo hi : Int) :
    clampRound ρ d lo hi none = 0 := rfl

/-- Error bound for N = 24 (rounding only): when the input is inside the grid range,
the rounding error is at most half an LSB: `|q - m/d| <= 1/2`. -/
theorem error_half_lsb (ρ : Int → Int) (d lo hi : Int) (hρ : Nearest d ρ)
    (m : Int) (h1 : lo * d ≤ m) (h2 : m ≤ hi * d) :
    2 * (d * clampRound ρ d lo hi (some m) - m) ≤ d ∧
    2 * (m - d * clampRound ρ d lo hi (some m)) ≤ d := by
  have h3 : ¬ m < lo * d := by omega
  have h4 : ¬ m > hi * d := by omega
  simp only [clampRound, h3, h4, ite_false]
  exact hρ m

/-- Clipping really hits the grid ends (with `lo * d` a multiple of the unit, rounding is exact there). -/
theorem clip_low (ρ : Int → Int) (d lo hi : Int) (hd : 0 < d) (hρ : Nearest d ρ)
    (m : Int) (h : m < lo * d) (_hlh : lo ≤ hi) : clampRound ρ d lo hi (some m) = lo := by
  simp only [clampRound, h, ite_true]
  obtain ⟨a, b⟩ := hρ (lo * d)
  have k1 : lo * d = d * lo := Int.mul_comm _ _
  refine Classical.byContradiction (fun hne => ?_)
  rcases Int.lt_or_gt_of_ne hne with c | c
  · have : ρ (lo * d) + 1 ≤ lo := by omega
    have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hd)
    rw [Int.mul_add, Int.mul_one] at this
    omega
  · have : lo + 1 ≤ ρ (lo * d) := by omega
    have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hd)
    rw [Int.mul_add, Int.mul_one] at this
    omega

/-! ### Packing: low bits zero (requantize.h:138-140) -/

/-- Two's complement reinterpretation of `z mod 2^32` as int32. -/
def wrap32 (z : Int) : Int := (z + 2 ^ 31) % 2 ^ 32 - 2 ^ 31

/-- Model of `pack(q, shift)`: `(int32_t)((uint32_t)q << shift)` = `wrap32 (q * 2^shift)`. -/
def pack (q : Int) (shift : Nat) : Int := wrap32 (q * 2 ^ shift)

theorem wrap32_id (z : Int) (h1 : -2 ^ 31 ≤ z) (h2 : z < 2 ^ 31) : wrap32 z = z := by
  unfold wrap32
  have : (z + 2 ^ 31) % 2 ^ 32 = z + 2 ^ 31 := Int.emod_eq_of_lt (by omega) (by omega)
  omega

/-- For `1 <= N <= 31`, `shift = 32 - N` and `q` in the N-bit signed range, `pack` is exact:
the result is `q * 2^(32-N)` (so the low `32-N` bits are zero), lies in int32, and the
adapters' arithmetic `>> (32-N)` returns `q`. C++ `Requantizer::pack`; covered by
`requantize_test.cpp` testOnGrid. The precondition `1 <= N <= 31` is guaranteed for every
caller input by the guard in `process` (`guardBits`, below): `1u << (bits-1)` used to be
undefined behaviour for bits <= 0. -/
theorem pack_exact (N : Nat) (h1 : 1 ≤ N) (h2 : N ≤ 31) (q : Int)
    (hq1 : -(2 ^ (N - 1) : Int) ≤ q) (hq2 : q ≤ 2 ^ (N - 1) - 1) :
    pack q (32 - N) = q * 2 ^ (32 - N) ∧
    (2 : Int) ^ (32 - N) ∣ pack q (32 - N) ∧
    -2 ^ 31 ≤ pack q (32 - N) ∧ pack q (32 - N) < 2 ^ 31 ∧
    pack q (32 - N) / 2 ^ (32 - N) = q := by
  have hP : (2 : Int) ^ (N - 1) * 2 ^ (32 - N) = 2 ^ 31 := by
    rw [← Int.pow_add]; congr 1; omega
  have hS : (0 : Int) < 2 ^ (32 - N) := Int.pow_pos (by decide)
  have a1 : -(2 ^ (N - 1) : Int) * 2 ^ (32 - N) ≤ q * 2 ^ (32 - N) :=
    Int.mul_le_mul_of_nonneg_right hq1 (Int.le_of_lt hS)
  have a2 : q * 2 ^ (32 - N) ≤ (2 ^ (N - 1) - 1 : Int) * 2 ^ (32 - N) :=
    Int.mul_le_mul_of_nonneg_right hq2 (Int.le_of_lt hS)
  rw [Int.neg_mul] at a1
  rw [Int.sub_mul, Int.one_mul] at a2
  have e : pack q (32 - N) = q * 2 ^ (32 - N) := by
    unfold pack; apply wrap32_id <;> omega
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · rw [e]; exact Int.dvd_mul_left _ _
  · omega
  · omega
  · rw [e]; exact Int.mul_ediv_cancel q (Int.ne_of_gt hS)

/-! ### Guard on `bits` (requantize.h:74-75, FIXED)

`process` clamps `bits` to at least 1 (`if (bits < 1) bits = 1;`) and sends `bits >= 32`
to the `full32` path before `1u << (bits - 1)` is evaluated. Model: `guardBits`. -/

/-- Model of the guard in `process`: `bits < 1` becomes 1. (`bits >= 32` never reaches the
grid code: it returns through `full32`; see `guardBits_grid_range`.) -/
def guardBits (b : Int) : Nat := (if b < 1 then 1 else b).toNat

/-- Every input reaching the grid path (`b < 32`, i.e. not the `full32` path) is guarded
into `1 <= N <= 31`: the shift `1u << (N-1)` has an exponent in `[0, 30]` (defined) and
`shift = 32 - N` is in `[1, 31]` (defined). Holds for ALL integers, incl. `INT_MIN`. -/
theorem guardBits_grid_range (b : Int) (hb : b < 32) :
    1 ≤ guardBits b ∧ guardBits b ≤ 31 ∧
    guardBits b - 1 ≤ 30 ∧ 1 ≤ 32 - guardBits b ∧ 32 - guardBits b ≤ 31 := by
  unfold guardBits
  split <;> omega

/-- The guard does not change legal inputs: `1 <= b <= 31` is untouched, and it is
idempotent (a second clamp is the identity). -/
theorem guardBits_id (b : Int) (h1 : 1 ≤ b) : (guardBits b : Int) = b := by
  unfold guardBits
  split <;> omega

theorem guardBits_idem (b : Int) (hb : b < 32) : guardBits (guardBits b) = guardBits b := by
  have := guardBits_grid_range b hb
  have h := guardBits_id (guardBits b) (by omega)
  unfold guardBits at h ⊢
  omega

/-- GUARDED behaviour implies the `pack_exact` precondition: for any `bits` that reaches the
grid path, with `N = guardBits bits`, a `q` in the N-bit signed range packs exactly. This is
what `requantize_test.cpp` testBitsGuard exercises at run time (under UBSan it used to abort
at the `1u << (bits - 1)` line with "shift exponent -1 is negative"). -/
theorem guarded_pack_exact (b : Int) (hb : b < 32) (q : Int)
    (hq1 : -(2 ^ (guardBits b - 1) : Int) ≤ q) (hq2 : q ≤ 2 ^ (guardBits b - 1) - 1) :
    pack q (32 - guardBits b) = q * 2 ^ (32 - guardBits b) ∧
    (2 : Int) ^ (32 - guardBits b) ∣ pack q (32 - guardBits b) ∧
    -2 ^ 31 ≤ pack q (32 - guardBits b) ∧ pack q (32 - guardBits b) < 2 ^ 31 ∧
    pack q (32 - guardBits b) / 2 ^ (32 - guardBits b) = q := by
  have := guardBits_grid_range b hb
  exact pack_exact (guardBits b) (by omega) (by omega) q hq1 hq2

/-! ### 16-bit path with first-order feedback (requantize.h:93-112) -/

/-- One 16-bit sample: input `x` (none = NaN) in grid units, feedback `fb`, dither `di`
(all in units 1/d). Returns `(q, fb')`. Mirrors lines 98-111: `s = x + fb`,
`q = clampRound(s + d)`, `e = s - q` clamped to `[-2, 2]` LSB. -/
def step16 (ρ : Int → Int) (d lo hi : Int) (x : Option Int) (fb di : Int) : Int × Int :=
  let s := x.getD 0 + fb
  let q := clampRound ρ d lo hi (some (s + di))
  let e := s - q * d
  (q, if e > 2 * d then 2 * d else if e < -2 * d then -2 * d else e)

/-- The feedback state stays in `[-2, 2]` LSB after every sample, whatever the input
(including clipping and NaN): no runaway. Covered by `requantize_test.cpp` testEdges
("after clipping, silence must stay within a few LSB"). -/
theorem feedback_bounded (ρ : Int → Int) (d lo hi : Int) (hd : 0 ≤ d) (x : Option Int) (fb di : Int) :
    -2 * d ≤ (step16 ρ d lo hi x fb di).2 ∧ (step16 ρ d lo hi x fb di).2 ≤ 2 * d := by
  unfold step16
  simp only
  generalize (x.getD 0 + fb - clampRound ρ d lo hi (some (x.getD 0 + fb + di)) * d) = e
  split
  · omega
  · split <;> omega

/-- Output range of the 16-bit path (any feedback, any dither). -/
theorem step16_range (ρ : Int → Int) (d lo hi : Int) (hd : 0 < d) (hρ : Nearest d ρ)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (x : Option Int) (fb di : Int) :
    lo ≤ (step16 ρ d lo hi x fb di).1 ∧ (step16 ρ d lo hi x fb di).1 ≤ hi := by
  exact clampRound_range ρ d lo hi hd hρ hlo hhi (some (x.getD 0 + fb + di))

/-- Error bound N = 16: when no clipping happens and the dither is at most 1 LSB
(`|di| <= d`), the output differs from `x + fb` by at most 1.5 LSB:
`2*|d*q - s| <= 3d`. -/
theorem step16_error (ρ : Int → Int) (d lo hi : Int) (hρ : Nearest d ρ)
    (x : Int) (fb di : Int) (hdi1 : -d ≤ di) (hdi2 : di ≤ d)
    (h1 : lo * d ≤ x + fb + di) (h2 : x + fb + di ≤ hi * d) :
    2 * (d * (step16 ρ d lo hi (some x) fb di).1 - (x + fb)) ≤ 3 * d ∧
    2 * ((x + fb) - d * (step16 ρ d lo hi (some x) fb di).1) ≤ 3 * d := by
  have := error_half_lsb ρ d lo hi hρ (x + fb + di) h1 h2
  unfold step16; simp only [Option.getD_some]
  omega

/-- CORRECTED NaN statement for 16 bits. The documented "NaN in -> silence out" is NOT
exact silence at 16 bits: NaN becomes x = 0, then `fb + dither` is rounded. With no
feedback (Flat, or the ragged tail, lines 113-117) `|q| <= 1`; with feedback (|fb| <= 2 LSB)
`|q| <= 3`. The header comment of requantize.h now states exactly this bound (it used to say
"silence out"). Asserted by `requantize_test.cpp` [7] testNanBound (Flat, shaped after a clip,
ragged tail, and exactly 0 at 24 bits). -/
theorem nan_16bit_dither_level (ρ : Int → Int) (d lo hi : Int) (hd : 0 < d)
    (hρ : Nearest d ρ) (hlo : lo ≤ -3) (hhi : 3 ≤ hi)
    (fb di : Int) (hf1 : -2 * d ≤ fb) (hf2 : fb ≤ 2 * d) (hdi1 : -d ≤ di) (hdi2 : di ≤ d) :
    -3 ≤ (step16 ρ d lo hi none fb di).1 ∧ (step16 ρ d lo hi none fb di).1 ≤ 3 := by
  unfold step16
  simp only [Option.getD_none, Int.zero_add]
  have c1 : lo * d ≤ fb + di := by
    have := Int.mul_le_mul_of_nonneg_right hlo (Int.le_of_lt hd)
    omega
  have c2 : fb + di ≤ hi * d := by
    have := Int.mul_le_mul_of_nonneg_right hhi (Int.le_of_lt hd)
    omega
  have h := error_half_lsb ρ d lo hi hρ (fb + di) c1 c2
  generalize clampRound ρ d lo hi (some (fb + di)) = q at h
  obtain ⟨a, b⟩ := h
  constructor
  · refine Int.not_lt.mp (fun hc => ?_)
    have : q ≤ -4 := by omega
    have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hd)
    omega
  · refine Int.not_lt.mp (fun hc => ?_)
    have : 4 ≤ q := by omega
    have := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt hd)
    omega

/-! ### Dither generator (requantize.h:144-148) -/

/-- LCG step on uint32 (`state * 1664525u + 1013904223u`, wraps mod 2^32). -/
def lcg (s : Nat) : Nat := (s * 1664525 + 1013904223) % 2 ^ 32

/-- `uniform()` in units of 2^-24 (before the `-0.5` offset): `(state >> 8)`. -/
def hi24 (s : Nat) : Nat := s / 256

/-- For any uint32 state, `state >> 8 < 2^24`, so `uniform()` is in `[-0.5, 0.5)` and
`tpdf()` (the sum of two) is in `[-1, 1)` LSB: `|di| <= d` with `d = 2^24`
(units of 2^-24), as `step16_error` requires. The state stays below 2^32 (`lcg_lt`). -/
theorem tpdf_bound (s : Nat) (hs : s < 2 ^ 32) :
    hi24 s < 2 ^ 24 ∧ hi24 (lcg s) < 2 ^ 24 ∧ lcg s < 2 ^ 32 := by
  have h : lcg s < 2 ^ 32 := Nat.mod_lt _ (by decide)
  unfold hi24
  refine ⟨?_, ?_, h⟩ <;> omega

#print axioms roundHE_nearest
#print axioms clampRound_range
#print axioms nan_is_zero_rounding_path
#print axioms error_half_lsb
#print axioms clip_low
#print axioms pack_exact
#print axioms guardBits_grid_range
#print axioms guardBits_id
#print axioms guardBits_idem
#print axioms guarded_pack_exact
#print axioms feedback_bounded
#print axioms step16_range
#print axioms step16_error
#print axioms nan_16bit_dither_level
#print axioms tpdf_bound

end AeProofs.Requantize
