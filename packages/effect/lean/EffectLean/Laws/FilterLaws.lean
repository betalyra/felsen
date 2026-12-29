import EffectLean.Generated.Filter

namespace EffectLean.Laws.FilterLaws

open EffectLean.Generated.Filter

theorem make_apply {Input Pass Fail : Type}
    (f : Input → EffectLean.Generated.Result.Result Pass Fail) (x : Input) :
    make f x = f x :=
  rfl

theorem map_id {Input Pass Fail : Type} (self : Filter Input Pass Fail) (x : Input) :
    map self id x = self x := by
  unfold map EffectLean.Generated.Result.map
  cases self x <;> rfl

theorem map_comp {Input Pass Pass2 Pass3 Fail : Type}
    (self : Filter Input Pass Fail) (f : Pass → Pass2) (g : Pass2 → Pass3) (x : Input) :
    map (map self f) g x = map self (g ∘ f) x := by
  unfold map EffectLean.Generated.Result.map
  cases self x <;> rfl

theorem mapFail_id {Input Pass Fail : Type} (self : Filter Input Pass Fail) (x : Input) :
    mapFail self id x = self x := by
  unfold mapFail EffectLean.Generated.Result.mapError
  cases self x <;> rfl

theorem mapFail_comp {Input Pass Fail Fail2 Fail3 : Type}
    (self : Filter Input Pass Fail) (f : Fail → Fail2) (g : Fail2 → Fail3) (x : Input) :
    mapFail (mapFail self f) g x = mapFail self (g ∘ f) x := by
  unfold mapFail EffectLean.Generated.Result.mapError
  cases self x <;> rfl

theorem toPredicate_true_iff_success {A Pass Fail : Type}
    (self : Filter A Pass Fail) (x : A) :
    toPredicate self x = EffectLean.Generated.Result.isSuccess (self x) := by
  unfold toPredicate EffectLean.Generated.Result.isFailure EffectLean.Generated.Result.isSuccess
  cases self x <;> rfl

theorem map_preserves_toPredicate {Input Pass Pass2 Fail : Type}
    (self : Filter Input Pass Fail) (f : Pass → Pass2) (x : Input) :
    toPredicate (map self f) x = toPredicate self x := by
  unfold toPredicate map EffectLean.Generated.Result.map EffectLean.Generated.Result.isFailure
  cases self x <;> rfl

end EffectLean.Laws.FilterLaws
