-- AUTO-GENERATED FROM Number.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Number

open EffectLean

def sum (self : Int) (that : Int) : Int :=
  (self + that)

def multiply (self : Int) (that : Int) : Int :=
  (self * that)

def subtract (self : Int) (that : Int) : Int :=
  (self - that)

def increment (n : Int) : Int :=
  (n + (1 : Int))

def decrement (n : Int) : Int :=
  (n - (1 : Int))

end EffectOption.Generated.Number
