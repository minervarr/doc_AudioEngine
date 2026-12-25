/-!
# RingBuffer index arithmetic (E3, proof 2)

C++: `core/include/core/buffer/ring_buffer.h` `ae::RingBuffer::advance` (l.109-112),
`distance` (l.114-116), `freeSpace` (l.119-121), the constructor guard (l.25-26) and the
copy split in `write` (l.35-49) and `read` (l.51-65). Covering tests: `tests/ring_buffer_test.cpp`
(invariants for capacities 1..1000, and the capacity-0 corner under ASan/UBSan) and
`tests/dsp_null_test.cpp` group 3 ("RingBuffer wraparound", exact comparison with a frozen copy).

MODEL, not the C++: positions and capacity are `Nat`. The unsigned width `W` of
`size_t` (64 on x86-64/aarch64, 32 on armv7 Android) is handled by the no-overflow lemmas
`no_overflow_*`: every intermediate sum is `< 2^W` when `C <= 2^(W-1)`, and every
subtraction `a - b` has `b <= a`, so the Nat model equals the unsigned computation.
NOT proved: atomics / memory ordering, the SPSC protocol, `memcpy` itself. The constructor
clamps the capacity to at least 1 (`guardCap`), so `C = 0` is unreachable (see
`guardCap_pos`, `guarded_write_bounded`; the unguarded corner is `capacity_zero_unguarded`).
-/

namespace AeProofs.RingBuffer

def advance (C pos delta : Nat) : Nat := if pos + delta ≥ C then pos + delta - C else pos + delta
def distance (C ahead behind : Nat) : Nat :=
  if ahead ≥ behind then ahead - behind else ahead + C - behind
def freeSpace (C r w : Nat) : Nat := if r > w then r - w - 1 else r + C - w - 1

/-- `advance` is the mathematical modulo for `pos < C`, `delta <= C` (the code's
precondition is `delta <= C - 1`, which is covered). -/
theorem advance_eq (C pos delta : Nat) (hp : pos < C) (hd : delta ≤ C) :
    advance C pos delta = (pos + delta) % C := by
  unfold advance
  split
  · have : (pos + delta) % C = (pos + delta - C) % C := by
      conv => lhs; rw [show pos + delta = (pos + delta - C) + C by omega, Nat.add_mod_right]
    rw [this]; exact (Nat.mod_eq_of_lt (by omega)).symm
  · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem advance_lt (C pos delta : Nat) (hp : pos < C) (hd : delta ≤ C) (hC : 0 < C) :
    advance C pos delta < C := by
  rw [advance_eq C pos delta hp hd]; exact Nat.mod_lt _ hC

/-- `distance` is `(a + C - b) mod C` for positions in range. -/
theorem distance_eq (C a b : Nat) (ha : a < C) (hb : b < C) :
    distance C a b = (a + C - b) % C := by
  unfold distance
  split
  · have : a + C - b = (a - b) + C := by omega
    rw [this, Nat.add_mod_right]; exact (Nat.mod_eq_of_lt (by omega)).symm
  · exact (Nat.mod_eq_of_lt (by omega)).symm

/-- `freeSpace` is `(r + C - w - 1) mod C` for `0 < C`, positions in range. -/
theorem freeSpace_eq (C r w : Nat) (hC : 0 < C) (hr : r < C) (hw : w < C) :
    freeSpace C r w = (r + C - w - 1) % C := by
  unfold freeSpace
  split
  · have : r + C - w - 1 = (r - w - 1) + C := by omega
    rw [this, Nat.add_mod_right]; exact (Nat.mod_eq_of_lt (by omega)).symm
  · exact (Nat.mod_eq_of_lt (by omega)).symm

/-- Occupancy plus free space is `C - 1` (one byte reserved to tell full from empty),
in every state; empty (`r = w`) gives `free = C - 1`. -/
theorem distance_add_free (C r w : Nat) (hC : 0 < C) (hr : r < C) (hw : w < C) :
    distance C w r + freeSpace C r w = C - 1 := by
  simp only [distance, freeSpace]
  repeat' split
  all_goals omega

theorem empty_free (C r : Nat) (hr : r < C) :
    distance C r r = 0 ∧ freeSpace C r r = C - 1 := by
  simp only [distance, freeSpace]
  repeat' split
  all_goals omega

theorem distance_lt (C a b : Nat) (ha : a < C) (hb : b < C) : distance C a b < C := by
  simp only [distance]
  repeat' split
  all_goals omega

theorem free_lt (C r w : Nat) (hC : 0 < C) (hr : r < C) (hw : w < C) : freeSpace C r w < C := by
  simp only [freeSpace]
  repeat' split
  all_goals omega

/-- A write of `n <= freeSpace` bytes moves occupancy up by exactly `n` and free space
down by exactly `n`; it can never make the buffer look empty (the classic full/empty
ambiguity). -/
theorem write_step (C r w n : Nat) (hC : 0 < C) (hr : r < C) (hw : w < C)
    (hn : n ≤ freeSpace C r w) :
    advance C w n < C ∧
    distance C (advance C w n) r = distance C w r + n ∧
    freeSpace C r (advance C w n) = freeSpace C r w - n := by
  have hf : freeSpace C r w < C := free_lt C r w hC hr hw
  refine ⟨advance_lt C w n hw (by omega) hC, ?_, ?_⟩ <;>
  · simp only [advance, distance, freeSpace] at hn ⊢
    repeat' split at hn
    all_goals repeat' split
    all_goals omega

/-- A read of `n <= distance` bytes: symmetric. -/
theorem read_step (C r w n : Nat) (hC : 0 < C) (hr : r < C) (hw : w < C)
    (hn : n ≤ distance C w r) :
    advance C r n < C ∧
    distance C w (advance C r n) = distance C w r - n ∧
    freeSpace C (advance C r n) w = freeSpace C r w + n := by
  have hf : distance C w r < C := distance_lt C w r hw hr
  refine ⟨advance_lt C r n hr (by omega) hC, ?_, ?_⟩ <;>
  · simp only [advance, distance, freeSpace] at hn ⊢
    repeat' split at hn
    all_goals repeat' split
    all_goals omega

/-- The copy split of `write`/`read` (`firstPart = min(n, C - w)`, then `n - firstPart`
bytes at index 0): both segments lie inside `[0, C)`, they add up to `n`, and the wrapped
second segment ends at or before `w` (it never reaches the position being written from). -/
theorem copy_split (C w n : Nat) (hw : w < C) (hn : n < C) :
    let first := min n (C - w)
    first + (n - first) = n ∧ w + first ≤ C ∧ n - first ≤ w := by
  simp only; omega

/-- Width: with `C <= 2^(W-1)` no intermediate overflows a `W`-bit unsigned integer
(`advance`: `pos + delta < 2C`; `distance`: `ahead + C < 2C`; `freeSpace`: `r + C < 2C`),
and every subtraction is of the form `a - b` with `b <= a`. For `size_t` on 64-bit
(`W = 64`) and 32-bit (`W = 32`) targets, the ring capacity must be at most `2^63` /
`2^31` bytes. -/
theorem no_overflow (W C pos delta ahead behind r w : Nat) (hW : 0 < W)
    (hC : C ≤ 2 ^ (W - 1)) (hp : pos < C) (hd : delta ≤ C) (ha : ahead < C) (hb : behind < C)
    (hr : r < C) (hw : w < C) :
    pos + delta < 2 ^ W ∧ ahead + C < 2 ^ W ∧ r + C < 2 ^ W ∧
    (pos + delta ≥ C → C ≤ pos + delta) ∧
    (ahead < behind → behind ≤ ahead + C) ∧
    (r ≤ w → w + 1 ≤ r + C) ∧ (r > w → w + 1 ≤ r) := by
  have h2 : 2 ^ W = 2 * 2 ^ (W - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The corner the guard removes (kept as the reason for it): for `C = 0` no position `< C`
exists, so the proofs above are vacuous, and an unguarded `RingBuffer(0)` computes
`freeSpace(0,0) = 0 + 0 - 0 - 1`, which wraps to `2^W - 1` (`SIZE_MAX`), not to `C - 1 = 0`;
`write` then copied into a zero-size allocation (ASan: heap-buffer-overflow, see
`tests/ring_buffer_test.cpp` [1]). Callers: jack_sink.cpp:97, jack_source.cpp:93,
usb_audio.cpp:1239/1586/2667. -/
theorem capacity_zero_unguarded (W : Nat) (hW : 1 ≤ W) :
    (0 + 2 ^ W - 1) % 2 ^ W = 0 + 2 ^ W - 1 ∧ 2 ^ W - 1 ≠ 0 := by
  have h : 2 ≤ 2 ^ W := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) hW
    simpa using this
  exact ⟨Nat.mod_eq_of_lt (by omega : 0 + 2 ^ W - 1 < 2 ^ W), by omega⟩

/-! ### Constructor guard (ring_buffer.h:25-26, FIXED)

`RingBuffer(capacity)` stores `capacity > 0 ? capacity : 1`. Model: `guardCap`. -/

/-- Model of the constructor's clamp. -/
def guardCap (c : Nat) : Nat := if c > 0 then c else 1

theorem guardCap_pos (c : Nat) : 0 < guardCap c := by
  unfold guardCap; split <;> omega

/-- Legal capacities are untouched (every real caller passes a positive size). -/
theorem guardCap_id (c : Nat) (h : 0 < c) : guardCap c = c := by
  unfold guardCap; split <;> omega

/-- With the guarded capacity `C = guardCap c >= 1`, for ANY requested `c` (incl. 0) and any
valid positions, free space is `< C` (never `SIZE_MAX`) and a `write` of
`min(len, free)` bytes never exceeds the free space nor the capacity, and the copy split
stays inside the allocation: `w + first <= C`, wrapped part `<= w`. -/
theorem guarded_write_bounded (c r w len : Nat) (hr : r < guardCap c) (hw : w < guardCap c) :
    freeSpace (guardCap c) r w < guardCap c ∧
    min len (freeSpace (guardCap c) r w) ≤ freeSpace (guardCap c) r w ∧
    min len (freeSpace (guardCap c) r w) < guardCap c ∧
    (let n := min len (freeSpace (guardCap c) r w)
     let first := min n (guardCap c - w)
     first + (n - first) = n ∧ w + first ≤ guardCap c ∧ n - first ≤ w) := by
  have hC := guardCap_pos c
  have hf := free_lt (guardCap c) r w hC hr hw
  refine ⟨hf, Nat.min_le_right _ _, by omega, ?_⟩
  simp only
  omega

/-- Same, restated: the free space of the guarded ring is below its capacity. -/
theorem guarded_free_lt (c r w : Nat) (hr : r < guardCap c) (hw : w < guardCap c) :
    freeSpace (guardCap c) r w < guardCap c :=
  free_lt (guardCap c) r w (guardCap_pos c) hr hw

/-- `RingBuffer(0)` becomes a capacity-1 ring: the only position is 0, it is empty
(`distance = 0`) and also full (`freeSpace = C - 1 = 0`), so `write` accepts 0 bytes
and `read` returns 0 bytes. Legal, useless, safe. -/
theorem guarded_capacity_one :
    guardCap 0 = 1 ∧ distance 1 0 0 = 0 ∧ freeSpace 1 0 0 = 0 := by
  refine ⟨by decide, by decide, by decide⟩

#print axioms advance_eq
#print axioms advance_lt
#print axioms distance_eq
#print axioms freeSpace_eq
#print axioms distance_add_free
#print axioms empty_free
#print axioms write_step
#print axioms read_step
#print axioms copy_split
#print axioms no_overflow
#print axioms capacity_zero_unguarded
#print axioms guardCap_pos
#print axioms guardCap_id
#print axioms guarded_write_bounded
#print axioms guarded_free_lt
#print axioms guarded_capacity_one

end AeProofs.RingBuffer
