/-!
# A2DP SBC capability bytes and RTP header packing (E3, proof 4)

C++: `backends/bluetooth/a2dp_sbc.cpp`: `oneBit` (l.8), `parseSbcCaps` (l.28-39),
`writeSbcCaps` (l.41-48), `writeRtpHeader` (l.144-158). Covering test:
`tests/a2dp_sbc_test.cpp` (`testParseRealDevice`, `testRoundTrip` with the real bytes
`FF FF 02 35`, `testRtpHeader`).

MODEL, not the C++: bytes and fields are `Nat` (values `< 256`), the operators are the
real `Nat` bit operators (`&&&`, `|||`, `<<<`, `>>>`), so the masking and shifting are
those of the source. NOT proved: `selectSbcConfiguration` (l.70-139) and its preferences,
the SBC encoder, the D-Bus endpoint negotiation, the `len < kSbcCapsBytes` /
null guards (they are tested only), or that the sink accepts the configuration.
-/

namespace AeProofs.SbcPack

theorem and15 (x : Nat) : x &&& 15 = x % 16 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 4
theorem and3 (x : Nat) : x &&& 3 = x % 4 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 2
theorem and255 (x : Nat) : x &&& 255 = x % 256 := by
  simpa using Nat.and_two_pow_sub_one_eq_mod x 8

theorem or_shl (a b i : Nat) (h : b < 2 ^ i) : (a <<< i) ||| b = a * 2 ^ i + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

/-- `writeSbcCaps` out[0]: `((freq & 0x0F) << 4) | (channelMode & 0x0F)`. -/
def write0 (freq chan : Nat) : Nat := ((freq &&& 15) <<< 4) ||| (chan &&& 15)
/-- `writeSbcCaps` out[1]: `((blk & 0x0F) << 4) | ((sub & 3) << 2) | (alloc & 3)`. -/
def write1 (blk sub alloc : Nat) : Nat :=
  (((blk &&& 15) <<< 4) ||| ((sub &&& 3) <<< 2)) ||| (alloc &&& 3)

/-- `parseSbcCaps` fields from bytes 0 and 1. -/
def pFreq (b0 : Nat) : Nat := (b0 >>> 4) &&& 15
def pChan (b0 : Nat) : Nat := b0 &&& 15
def pBlk (b1 : Nat) : Nat := (b1 >>> 4) &&& 15
def pSub (b1 : Nat) : Nat := (b1 >>> 2) &&& 3
def pAlloc (b1 : Nat) : Nat := b1 &&& 3

theorem write0_eq (f c : Nat) : write0 f c = (f % 16) * 16 + c % 16 := by
  unfold write0
  rw [or_shl _ _ 4 (by rw [and15]; omega), and15, and15]

theorem write1_eq (b s a : Nat) : write1 b s a = (b % 16) * 16 + (s % 4) * 4 + a % 4 := by
  unfold write1
  rw [Nat.or_assoc, or_shl (s &&& 3) (a &&& 3) 2 (by rw [and3]; omega), and3, and3]
  rw [or_shl _ _ 4 (by omega), and15]
  omega

/-- Round trip, fields to bytes to fields: for valid fields (`freq, chan, blk < 16`,
`sub, alloc < 4`, i.e. the widths of the A2DP layout) `parse (write x) = x`. C++
`writeSbcCaps` then `parseSbcCaps`; covered on one real device by
`a2dp_sbc_test.cpp` testRoundTrip. Not proved: fields outside their width are masked
(`write` keeps only the low bits), so the round trip does not hold for them. -/
theorem parse_write (f c b s a : Nat) (hf : f < 16) (hc : c < 16) (hb : b < 16)
    (hs : s < 4) (ha : a < 4) :
    pFreq (write0 f c) = f ∧ pChan (write0 f c) = c ∧
    pBlk (write1 b s a) = b ∧ pSub (write1 b s a) = s ∧ pAlloc (write1 b s a) = a := by
  rw [write0_eq, write1_eq]
  unfold pFreq pChan pBlk pSub pAlloc
  simp only [Nat.shiftRight_eq_div_pow, and15, and3]
  omega

/-- Round trip, bytes to fields to bytes: for EVERY pair of bytes, `write (parse b) = b`
(no bit of the capability bytes is lost by parsing). This is what the real-device test
`FF FF 02 35` checks for one value. -/
theorem write_parse (b0 b1 : Nat) (h0 : b0 < 256) (h1 : b1 < 256) :
    write0 (pFreq b0) (pChan b0) = b0 ∧
    write1 (pBlk b1) (pSub b1) (pAlloc b1) = b1 := by
  rw [write0_eq, write1_eq]
  unfold pFreq pChan pBlk pSub pAlloc
  simp only [Nat.shiftRight_eq_div_pow, and15, and3]
  omega

/-- `oneBit` (l.8): `x != 0 && (x & (uint8_t)(x - 1)) == 0` is true exactly for the eight
powers of two in a byte. (Exhaustive over the 256 values; kernel `decide`, no native code.) -/
def oneBit (x : Nat) : Bool := x != 0 && (x &&& (x - 1)) == 0

set_option maxRecDepth 100000 in
theorem oneBit_iff : ∀ x : Fin 256,
    oneBit x.val = true ↔ (x.val = 1 ∨ x.val = 2 ∨ x.val = 4 ∨ x.val = 8 ∨ x.val = 16 ∨
      x.val = 32 ∨ x.val = 64 ∨ x.val = 128) := by
  decide

/-! ### RTP header (RFC 3550), a2dp_sbc.cpp:144-158 -/

/-- Byte `k` (0 = most significant) of a big-endian 32-bit value, as the code writes it:
`(x >> (8*(3-k))) & 0xFF`. -/
def be32 (x k : Nat) : Nat := (x >>> (8 * (3 - k))) &&& 0xFF
/-- Same for the 16-bit sequence number. -/
def be16 (x k : Nat) : Nat := (x >>> (8 * (1 - k))) &&& 0xFF

/-- The written bytes reassemble to the original value (network order, no byte lost, no
byte out of range): the 16-bit sequence number out[2..3], the 32-bit timestamp out[4..7]
and SSRC out[8..11]. C++ `writeRtpHeader`; covered by `a2dp_sbc_test.cpp` testRtpHeader
(one fixed value plus the sequence-number wrap). -/
theorem rtp_be16 (x : Nat) (h : x < 2 ^ 16) :
    be16 x 0 < 256 ∧ be16 x 1 < 256 ∧ be16 x 0 * 256 + be16 x 1 = x := by
  unfold be16
  simp only [Nat.shiftRight_eq_div_pow, and255]
  omega

theorem rtp_be32 (x : Nat) (h : x < 2 ^ 32) :
    be32 x 0 < 256 ∧ be32 x 1 < 256 ∧ be32 x 2 < 256 ∧ be32 x 3 < 256 ∧
    be32 x 0 * 2 ^ 24 + be32 x 1 * 2 ^ 16 + be32 x 2 * 2 ^ 8 + be32 x 3 = x := by
  unfold be32
  simp only [Nat.shiftRight_eq_div_pow, and255]
  omega

/-- The two constant bytes: `0x80` is V=2, P=0, X=0, CC=0 and `96` is M=0, PT=96
(RFC 3550 fixed-header fields), and PT 96 is in the dynamic range 96..127. -/
theorem rtp_constants :
    0x80 >>> 6 = 2 ∧ (0x80 >>> 5) &&& 1 = 0 ∧ (0x80 >>> 4) &&& 1 = 0 ∧ 0x80 &&& 15 = 0 ∧
    96 >>> 7 = 0 ∧ 96 &&& 127 = 96 := by decide

#print axioms write0_eq
#print axioms write1_eq
#print axioms parse_write
#print axioms write_parse
#print axioms oneBit_iff
#print axioms rtp_be16
#print axioms rtp_be32
#print axioms rtp_constants

end AeProofs.SbcPack
