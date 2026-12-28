-- AUTO-GENERATED FROM Combiner.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Combiner

open EffectLean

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

end EffectOption.Generated.Combiner
