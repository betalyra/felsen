-- AUTO-GENERATED FROM Predicate.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.Predicate

open FelsenEffect

abbrev Predicate (A : Type) := A → Bool

def mapInput {A B : Type} (self : Predicate A) (f : B → A) : Predicate B :=
  (fun b => (self (f b)))

def not {A : Type} (self : Predicate A) : Predicate A :=
  (fun a => (!(self a)))

def or {A : Type} (self : Predicate A) (that : Predicate A) : Predicate A :=
  (fun a => ((self a) || (that a)))

def and {A : Type} (self : Predicate A) (that : Predicate A) : Predicate A :=
  (fun a => ((self a) && (that a)))

def xor {A : Type} (self : Predicate A) (that : Predicate A) : Predicate A :=
  (fun a => ((self a) != (that a)))

end FelsenEffect.Generated.Predicate
