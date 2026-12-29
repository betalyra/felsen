import FelsenEffect.Generated.Option

namespace FelsenEffect.Laws.OptionLaws

open FelsenEffect.Generated.Option (none some isNone isSome map flatMap)

abbrev EOption := FelsenEffect.Generated.Option.Option

/-- Functor Law 1 (Identity): mapping `id` over any `Option` is a no-op. -/
theorem map_id {A : Type} (o : EOption A) : map o id = o := by
  cases o <;> rfl

/-- Functor Law 2 (Composition): `map (map o f) g = map o (g ∘ f)`. -/
theorem map_comp {A B C : Type} (o : EOption A) (f : A → B) (g : B → C) :
    map (map o f) g = map o (g ∘ f) := by
  cases o <;> rfl

/-- Monad Law 1 (Left Identity): `flatMap (some a) f = f a`. -/
theorem flatMap_left_id {A B : Type} (a : A) (f : A → EOption B) :
    flatMap (some a) f = f a := by
  rfl

/-- Monad Law 2 (Right Identity): `flatMap o some = o`. -/
theorem flatMap_right_id {A : Type} (o : EOption A) :
    flatMap o some = o := by
  cases o <;> rfl

/-- Monad Law 3 (Associativity): `flatMap (flatMap o f) g = flatMap o (fun a => flatMap (f a) g)`. -/
theorem flatMap_assoc {A B C : Type} (o : EOption A) (f : A → EOption B) (g : B → EOption C) :
    flatMap (flatMap o f) g = flatMap o (fun a => flatMap (f a) g) := by
  cases o with
  | None => rfl
  | Some a =>
    cases f a <;> rfl

/-- Predicate complementarity: `isSome` and `isNone` are exact boolean negations. -/
theorem isSome_eq_not_isNone {A : Type} (o : EOption A) :
    isSome o = !isNone o := by
  cases o <;> rfl

end FelsenEffect.Laws.OptionLaws
