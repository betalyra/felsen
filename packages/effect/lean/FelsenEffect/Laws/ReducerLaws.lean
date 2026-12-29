import FelsenEffect.Generated.Reducer

namespace FelsenEffect.Laws.ReducerLaws

open FelsenEffect.Generated.Reducer

theorem make_combineAll_nil {A : Type} (c : A → A → A) (init : A) :
    (FelsenEffect.Generated.Reducer.make c init).combineAll [] = init :=
  rfl

/-- Proves that the real imperative `let mut out := initialValue; for value in collection do ...`
    loop extracted directly from `effect@4.2.2/src/Reducer.ts` is mathematically identical to
    pure functional `List.foldl`. -/
theorem make_combineAll_eq_foldl {A : Type} (c : A → A → A) (init : A) (xs : List A) :
    (FelsenEffect.Generated.Reducer.make c init).combineAll xs = xs.foldl c init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simpa [FelsenEffect.Generated.Reducer.make, Id.run] using ih (c init x)

theorem flip_initialValue {A : Type} (r : Reducer A) :
    (flip r).initialValue = r.initialValue :=
  rfl

theorem flip_combine {A : Type} (r : Reducer A) (a b : A) :
    (flip r).combine a b = r.combine b a :=
  rfl

theorem flip_flip_combine {A : Type} (r : Reducer A) (a b : A) :
    (flip (flip r)).combine a b = r.combine a b :=
  rfl

end FelsenEffect.Laws.ReducerLaws
