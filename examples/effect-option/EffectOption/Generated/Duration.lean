-- AUTO-GENERATED FROM Duration.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Duration

open EffectLean

inductive DurationValue where
  | Millis (millis : Int)
  | Nanos (nanos : Int)
  | Infinity
  | NegativeInfinity
  deriving Repr, DecidableEq
structure Duration where
  value : DurationValue
  deriving Repr, DecidableEq


def isZero (self : Duration) : Bool :=
  match self.value with
  | .Millis self_value_millis =>
    (self_value_millis == (0 : Int))
  | .Nanos self_value_nanos =>
    (self_value_nanos == (0 : Int))
  | .Infinity =>
    false
  | .NegativeInfinity =>
    false

def isNegative (self : Duration) : Bool :=
  match self.value with
  | .Millis self_value_millis =>
    (decide (self_value_millis < (0 : Int)))
  | .Nanos self_value_nanos =>
    (decide (self_value_nanos < (0 : Int)))
  | .NegativeInfinity =>
    true
  | .Infinity =>
    false

def isPositive (self : Duration) : Bool :=
  match self.value with
  | .Millis self_value_millis =>
    (decide (self_value_millis > (0 : Int)))
  | .Nanos self_value_nanos =>
    (decide (self_value_nanos > (0 : Int)))
  | .Infinity =>
    true
  | .NegativeInfinity =>
    false

end EffectOption.Generated.Duration
