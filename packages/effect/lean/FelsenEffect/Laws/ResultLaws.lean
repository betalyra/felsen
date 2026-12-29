import FelsenEffect.Generated.Result

namespace FelsenEffect.Laws.ResultLaws

open FelsenEffect.Generated.Result

/-- Bifunctor Law 1 (Identity): `mapBoth r id id = r`. -/
theorem mapBoth_id {A E : Type} (r : Result A E) : mapBoth r id id = r := by
  cases r <;> rfl

/-- Bifunctor Law 2 (Composition): `mapBoth (mapBoth r f1 g1) f2 g2 = mapBoth r (f2 ∘ f1) (g2 ∘ g1)`. -/
theorem mapBoth_comp {A B C E F G : Type} (r : Result A E)
    (f1 : E → F) (g1 : A → B) (f2 : F → G) (g2 : B → C) :
    mapBoth (mapBoth r f1 g1) f2 g2 = mapBoth r (f2 ∘ f1) (g2 ∘ g1) := by
  cases r <;> rfl

/-- Functor Law 1 (Identity): `map r id = r`. -/
theorem map_id {A E : Type} (r : Result A E) : map r id = r := by
  cases r <;> rfl

/-- Functor Law 2 (Composition): `map (map r f) g = map r (g ∘ f)`. -/
theorem map_comp {A B C E : Type} (r : Result A E) (f : A → B) (g : B → C) :
    map (map r f) g = map r (g ∘ f) := by
  cases r <;> rfl

/-- Error Functor Law: `mapError (mapError r f) g = mapError r (g ∘ f)`. -/
theorem mapError_comp {A E F G : Type} (r : Result A E) (f : E → F) (g : F → G) :
    mapError (mapError r f) g = mapError r (g ∘ f) := by
  cases r <;> rfl

/-- Monad Law 1 (Left Identity): `flatMap (succeed a) f = f a`. -/
theorem flatMap_left_id {A B E : Type} (a : A) (f : A → Result B E) :
    flatMap (succeed a) f = f a := by
  rfl

/-- Monad Law 2 (Right Identity): `flatMap r succeed = r`. -/
theorem flatMap_right_id {A E : Type} (r : Result A E) :
    flatMap r succeed = r := by
  cases r <;> rfl

/-- Monad Law 3 (Associativity): `flatMap (flatMap r f) g = flatMap r (fun a => flatMap (f a) g)`. -/
theorem flatMap_assoc {A B C E : Type} (r : Result A E)
    (f : A → Result B E) (g : B → Result C E) :
    flatMap (flatMap r f) g = flatMap r (fun a => flatMap (f a) g) := by
  cases r with
  | Failure _ => rfl
  | Success a =>
    cases f a <;> rfl

/-- Involution Law: flipping a `Result` twice returns the exact original `Result`. -/
theorem flip_involution {A E : Type} (r : Result A E) : flip (flip r) = r := by
  cases r <;> rfl

/-- Predicate complementarity: `isSuccess` and `isFailure` are exact boolean negations. -/
theorem isSuccess_eq_not_isFailure {A E : Type} (r : Result A E) :
    isSuccess r = !isFailure r := by
  cases r <;> rfl

end FelsenEffect.Laws.ResultLaws
