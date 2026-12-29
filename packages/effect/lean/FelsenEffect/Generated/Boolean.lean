-- AUTO-GENERATED FROM Boolean.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.Boolean

open FelsenEffect

def not (self : Bool) : Bool :=
  (!self)

def and (self : Bool) (that : Bool) : Bool :=
  (self && that)

def nand (self : Bool) (that : Bool) : Bool :=
  (!((self && that)))

def or (self : Bool) (that : Bool) : Bool :=
  (self || that)

def nor (self : Bool) (that : Bool) : Bool :=
  (!((self || that)))

def xor (self : Bool) (that : Bool) : Bool :=
  ((((!self) && that)) || ((self && (!that))))

def eqv (self : Bool) (that : Bool) : Bool :=
  (!(xor self that))

def every (collection : List Bool) : Bool :=
  Id.run do
    for b in collection do
      if (!b) then
        return false
    return true

def some (collection : List Bool) : Bool :=
  Id.run do
    for b in collection do
      if b then
        return true
    return false

end FelsenEffect.Generated.Boolean
