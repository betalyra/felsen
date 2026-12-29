import FelsenEffect.Prelude

/- BEGIN GENERATED: codec.ts -/
namespace Generated.Codec

open FelsenEffect

/-- Auto-generated Lean codec decoder from Effect `OffsetCentsCodec` -/
def OffsetCentsCodec_decode (cents : Int) : Int :=
  (cents + (100 : Int))

/-- Auto-generated Lean codec encoder from Effect `OffsetCentsCodec` -/
def OffsetCentsCodec_encode (offset : Int) : Int :=
  (offset - (100 : Int))

/-- Auto-generated Lean codec decoder from Effect `PositiveCentsCodec` -/
def PositiveCentsCodec_decode (input : Option Int) : Option Int :=
  (match input with
| Option.none => Option.none
| Option.some cents => ((if (cents > (0 : Int)) then (Option.some cents) else Option.none)))

/-- Auto-generated Lean codec encoder from Effect `PositiveCentsCodec` -/
def PositiveCentsCodec_encode (input : Option Int) : Option Int :=
  input

end Generated.Codec
/- END GENERATED: codec.ts -/

namespace CodecProofs

open Generated.Codec

/-- Round-Trip Law 1: decoding an encoded value recovers the original value identically. -/
theorem offsetCents_roundtrip_decode_encode (x : Int) :
    OffsetCentsCodec_decode (OffsetCentsCodec_encode x) = x := by
  unfold OffsetCentsCodec_decode OffsetCentsCodec_encode
  omega

/-- Round-Trip Law 2: encoding a decoded value recovers the original wire value identically. -/
theorem offsetCents_roundtrip_encode_decode (x : Int) :
    OffsetCentsCodec_encode (OffsetCentsCodec_decode x) = x := by
  unfold OffsetCentsCodec_decode OffsetCentsCodec_encode
  omega

/-- Injectivity Law: distinct wire values never decode to the same domain value. -/
theorem offsetCents_decode_injective (a b : Int)
    (h : OffsetCentsCodec_decode a = OffsetCentsCodec_decode b) : a = b := by
  unfold OffsetCentsCodec_decode at h
  omega

/-- Partial Round-Trip Law: for every valid positive amount, decoding an encoded value succeeds
    and recovers the exact original amount. -/
theorem positiveCents_roundtrip_valid (x : Int) (h : x > 0) :
    PositiveCentsCodec_decode (PositiveCentsCodec_encode (some x)) = some x := by
  unfold PositiveCentsCodec_encode PositiveCentsCodec_decode
  simp [h]

/-- Invalid Wire Rejection Law: any non-positive wire value is rejected (`none`). -/
theorem positiveCents_rejects_nonpositive (x : Int) (h : x ≤ 0) :
    PositiveCentsCodec_decode (some x) = none := by
  unfold PositiveCentsCodec_decode
  have hnot : ¬(x > 0) := by omega
  simp [hnot]

end CodecProofs
