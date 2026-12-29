-- AUTO-GENERATED FROM ByteSize.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.ByteSize

open FelsenEffect

abbrev ByteSize := Int

def make (value : Int) : ByteSize :=
  value

def isZero (self : ByteSize) : Bool :=
  (self == (0 : Int))

def toBigInt (self : ByteSize) : Int :=
  self

def subtract (self : ByteSize) (that : ByteSize) : Option ByteSize :=
  (if (self < that) then Option.none else (Option.some (make (self - that))))

end FelsenEffect.Generated.ByteSize
