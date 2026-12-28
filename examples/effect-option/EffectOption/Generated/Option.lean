-- AUTO-GENERATED FROM Option.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Option

open EffectLean

inductive Option (A : Type) where
  | None
  | Some (value : A)
  deriving Repr, DecidableEq

def none {A : Type} : Option A :=
  Option.None

def some {A : Type} (value : A) : Option A :=
  Option.Some value

def isNone {A : Type} (self : Option A) : Bool :=
  match self with
  | .None => true
  | .Some _ => false

def isSome {A : Type} (self : Option A) : Bool :=
  match self with
  | .None => false
  | .Some _ => true

def map {A B : Type} (self : Option A) (f : A → B) : Option B :=
  (match self with
  | .None => none
  | .Some self_value => (some (f self_value)))

def flatMap {A B : Type} (self : Option A) (f : A → Option B) : Option B :=
  (match self with
  | .None => none
  | .Some self_value => (f self_value))

end EffectOption.Generated.Option
