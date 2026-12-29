-- AUTO-GENERATED FROM BigInt.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.BigInt

open FelsenEffect

def sum (self : Int) (that : Int) : Int :=
  (self + that)

def multiply (self : Int) (that : Int) : Int :=
  (self * that)

def subtract (self : Int) (that : Int) : Int :=
  (self - that)

def abs (n : Int) : Int :=
  ((if (n < (0 : Int)) then (-n) else n))

end FelsenEffect.Generated.BigInt
