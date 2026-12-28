-- AUTO-GENERATED FROM Exit.ts BY effect-lean — DO NOT EDIT
import EffectLean.Cause

namespace EffectOption.Generated.Exit

open EffectLean

inductive Exit (A E : Type) where
  | Success (value : A)
  | Failure (cause : EffectLean.Core.Cause E)
  deriving Repr, DecidableEq

def succeed {A E : Type} (a : A) : Exit A E :=
  Exit.Success a

def fail {A E : Type} (e : E) : Exit A E :=
  Exit.Failure (EffectLean.Core.Cause.fail e)

def isSuccess {A E : Type} (self : Exit A E) : Bool :=
  match self with
  | .Success _ => true
  | .Failure _ => false

def isFailure {A E : Type} (self : Exit A E) : Bool :=
  match self with
  | .Failure _ => true
  | .Success _ => false

def map {A E B : Type} (self : Exit A E) (f : A → B) : Exit B E :=
  match self with
  | .Success value => Exit.Success (f value)
  | .Failure cause => Exit.Failure cause

def mapError {A E E2 : Type} (self : Exit A E) (f : E → E2) : Exit A E2 :=
  match self with
  | .Success value => Exit.Success value
  | .Failure cause => Exit.Failure (cause.map f)

end EffectOption.Generated.Exit
