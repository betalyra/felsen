-- AUTO-GENERATED FROM BigInt.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.BigInt

open EffectLean

def sum (self : Int) (that : Int) : Int :=
  (self + that)

def multiply (self : Int) (that : Int) : Int :=
  (self * that)

def subtract (self : Int) (that : Int) : Int :=
  (self - that)

def abs (n : Int) : Int :=
  ((if (n < (0 : Int)) then (-n) else n))

end EffectOption.Generated.BigInt
