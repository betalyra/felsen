import FelsenEffect.Generated.Function

namespace FelsenEffect.Laws.FunctionLaws

open FelsenEffect.Generated.Function

theorem identity_apply {A : Type} (a : A) : identity a = a :=
  rfl

theorem compose_identity_left {A B : Type} (f : A → B) (a : A) :
    compose identity f a = f a :=
  rfl

theorem compose_identity_right {A B : Type} (f : A → B) (a : A) :
    compose f identity a = f a :=
  rfl

theorem compose_assoc {A B C D : Type} (f : A → B) (g : B → C) (h : C → D) (a : A) :
    compose (compose f g) h a = compose f (compose g h) a :=
  rfl

theorem constant_eval {A : Type} (v : A) : constant v () = v :=
  rfl

theorem constTrue_eval : constTrue () = true :=
  rfl

theorem constFalse_eval : constFalse () = false :=
  rfl

end FelsenEffect.Laws.FunctionLaws
