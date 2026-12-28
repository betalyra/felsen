-- AUTO-GENERATED FROM Order.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Order

open EffectLean

abbrev Order (A : Type) := A → A → Int

def flip {A : Type} (O : Order A) : Order A :=
  (make (fun self that => (O that self)))

def combine {A : Type} (self : Order A) (that : Order A) : Order A :=
  (make (fun a1 a2 => let out := (self a1 a2)
  if (out != (0 : Int)) then
    out
  else
    (that a1 a2)))

def mapInput {A B : Type} (self : Order A) (f : B → A) : Order B :=
  (make (fun b1 b2 => (self (f b1) (f b2))))

end EffectOption.Generated.Order
