-- AUTO-GENERATED FROM Equivalence.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.Equivalence

open FelsenEffect

abbrev Equivalence (A : Type) := A → A → Bool

def combine {A : Type} (self : Equivalence A) (that : Equivalence A) : Equivalence A :=
  (make (fun x y => ((self x y) && (that x y))))

def mapInput {A B : Type} (self : Equivalence A) (f : B → A) : Equivalence B :=
  (make (fun x y => (self (f x) (f y))))

end FelsenEffect.Generated.Equivalence
