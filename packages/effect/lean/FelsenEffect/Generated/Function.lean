-- AUTO-GENERATED FROM Function.ts BY felsen — DO NOT EDIT
import FelsenEffect.Prelude

namespace FelsenEffect.Generated.Function

open FelsenEffect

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

end FelsenEffect.Generated.Function
