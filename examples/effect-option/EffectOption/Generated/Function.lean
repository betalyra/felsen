-- AUTO-GENERATED FROM Function.ts BY effect-lean — DO NOT EDIT
import EffectLean.Prelude

namespace EffectOption.Generated.Function

open EffectLean

def identity {A : Type} (a : A) : A :=
  a

def constant {A : Type} (value : A) : (Unit → A) :=
  (fun _ => value)

def constTrue : (Unit → Bool) :=
  (constant true)

def constFalse : (Unit → Bool) :=
  (constant false)

def compose {A B C : Type} (ab : A → B) (bc : B → C) : A → C :=
  (fun a => (bc (ab a)))

end EffectOption.Generated.Function
