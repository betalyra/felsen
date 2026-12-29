-- AUTO-GENERATED FROM Number.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.Number

open FelsenEffect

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

end FelsenEffect.Generated.Number
