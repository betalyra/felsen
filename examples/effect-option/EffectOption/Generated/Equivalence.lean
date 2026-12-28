-- AUTO-GENERATED FROM Equivalence.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Equivalence

open EffectLean

abbrev Equivalence (A : Type) := A → A → Bool

def combine {A : Type} (self : Equivalence A) (that : Equivalence A) : Equivalence A :=
  (make (fun x y => ((self x y) && (that x y))))

def mapInput {A B : Type} (self : Equivalence A) (f : B → A) : Equivalence B :=
  (make (fun x y => (self (f x) (f y))))

end EffectOption.Generated.Equivalence
