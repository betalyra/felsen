import FelsenEffect.Generated.Filter

namespace FelsenEffect.Laws.FilterLaws

open FelsenEffect.Generated.Filter

theorem make_apply {Input Pass Fail : Type}
    (f : Input → FelsenEffect.Generated.Result.Result Pass Fail) (x : Input) :
    make f x = f x :=
  rfl

theorem map_id {Input Pass Fail : Type} (self : Filter Input Pass Fail) (x : Input) :
    map self id x = self x := by
  unfold map FelsenEffect.Generated.Result.map
  cases self x <;> rfl

theorem map_comp {Input Pass Pass2 Pass3 Fail : Type}
    (self : Filter Input Pass Fail) (f : Pass → Pass2) (g : Pass2 → Pass3) (x : Input) :
    map (map self f) g x = map self (g ∘ f) x := by
  unfold map FelsenEffect.Generated.Result.map
  cases self x <;> rfl

theorem mapFail_id {Input Pass Fail : Type} (self : Filter Input Pass Fail) (x : Input) :
    mapFail self id x = self x := by
  unfold mapFail FelsenEffect.Generated.Result.mapError
  cases self x <;> rfl

theorem mapFail_comp {Input Pass Fail Fail2 Fail3 : Type}
    (self : Filter Input Pass Fail) (f : Fail → Fail2) (g : Fail2 → Fail3) (x : Input) :
    mapFail (mapFail self f) g x = mapFail self (g ∘ f) x := by
  unfold mapFail FelsenEffect.Generated.Result.mapError
  cases self x <;> rfl

theorem toPredicate_true_iff_success {A Pass Fail : Type}
    (self : Filter A Pass Fail) (x : A) :
    toPredicate self x = FelsenEffect.Generated.Result.isSuccess (self x) := by
  unfold toPredicate FelsenEffect.Generated.Result.isFailure FelsenEffect.Generated.Result.isSuccess
  cases self x <;> rfl

theorem map_preserves_toPredicate {Input Pass Pass2 Fail : Type}
    (self : Filter Input Pass Fail) (f : Pass → Pass2) (x : Input) :
    toPredicate (map self f) x = toPredicate self x := by
  unfold toPredicate map FelsenEffect.Generated.Result.map FelsenEffect.Generated.Result.isFailure
  cases self x <;> rfl

end FelsenEffect.Laws.FilterLaws
