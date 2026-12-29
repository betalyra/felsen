-- AUTO-GENERATED FROM Combiner.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.Combiner

open FelsenEffect

structure Combiner (A : Type) where
  combine : A → A → A

def make {A : Type} (combine : A → A → A) : Combiner A :=
  { combine := combine }

def flip {A : Type} (combiner : Combiner A) : Combiner A :=
  (make (fun self that => (combiner.combine that self)))

def first {A : Type} : Combiner A :=
  (make (fun self _ => self))

def last {A : Type} : Combiner A :=
  (make (fun _ that => that))

end FelsenEffect.Generated.Combiner
