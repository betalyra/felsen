import FelsenEffect.Generated.Exit

namespace FelsenEffect.Laws.ExitLaws

open FelsenEffect.Generated.Exit

abbrev EExit := FelsenEffect.Generated.Exit.Exit

/-- Functor Law 1 (Identity): `Exit.map e id = e`. -/
theorem map_id {A E : Type} (e : EExit A E) : map e id = e := by
  cases e <;> rfl

/-- Functor Law 2 (Composition): `Exit.map (Exit.map e f) g = Exit.map e (g ∘ f)`. -/
theorem map_comp {A B C E : Type} (e : EExit A E) (f : A → B) (g : B → C) :
    map (map e f) g = map e (g ∘ f) := by
  cases e <;> rfl

/-- Error Functor Law 1 (Identity): `Exit.mapError e id = e`,
    proved directly using Layer 1's `Cause.map_id` theorem! -/
theorem mapError_id {A E : Type} (e : EExit A E) : mapError e id = e := by
  cases e with
  | Success _ => rfl
  | Failure c => simp [mapError, FelsenEffect.Core.Cause.map_id]

/-- Error Functor Law 2 (Composition): `Exit.mapError (Exit.mapError e f) g = Exit.mapError e (g ∘ f)`,
    proved directly using Layer 1's `Cause.map_comp` theorem! -/
theorem mapError_comp {A E F G : Type} (e : EExit A E) (f : E → F) (g : F → G) :
    mapError (mapError e f) g = mapError e (g ∘ f) := by
  cases e with
  | Success _ => rfl
  | Failure c => simp [mapError, FelsenEffect.Core.Cause.map_comp]

/-- Predicate complementarity: `isSuccess` and `isFailure` are exact boolean negations. -/
theorem isSuccess_eq_not_isFailure {A E : Type} (e : EExit A E) :
    isSuccess e = !isFailure e := by
  cases e <;> rfl

/-- Mapping a failed `Exit` preserves its exact `Cause` untouched. -/
theorem map_preserves_cause {A B E : Type} (c : FelsenEffect.Core.Cause E) (f : A → B) :
    map (FelsenEffect.Generated.Exit.Exit.Failure c) f =
      FelsenEffect.Generated.Exit.Exit.Failure c := rfl

end FelsenEffect.Laws.ExitLaws
