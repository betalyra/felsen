import FelsenEffect.Generated.Boolean

namespace FelsenEffect.Laws.BooleanLaws

open FelsenEffect.Generated

theorem not_not (a : Bool) : Boolean.not (Boolean.not a) = a := by
  cases a <;> rfl

theorem and_comm (a b : Bool) : Boolean.and a b = Boolean.and b a := by
  cases a <;> cases b <;> rfl

theorem or_comm (a b : Bool) : Boolean.or a b = Boolean.or b a := by
  cases a <;> cases b <;> rfl

theorem de_morgan_and (a b : Bool) :
    Boolean.not (Boolean.and a b) = Boolean.or (Boolean.not a) (Boolean.not b) := by
  cases a <;> cases b <;> rfl

theorem de_morgan_or (a b : Bool) :
    Boolean.not (Boolean.or a b) = Boolean.and (Boolean.not a) (Boolean.not b) := by
  cases a <;> cases b <;> rfl

theorem nand_eq_not_and (a b : Bool) : Boolean.nand a b = Boolean.not (Boolean.and a b) := by
  cases a <;> cases b <;> rfl

theorem nor_eq_not_or (a b : Bool) : Boolean.nor a b = Boolean.not (Boolean.or a b) := by
  cases a <;> cases b <;> rfl

theorem xor_comm (a b : Bool) : Boolean.xor a b = Boolean.xor b a := by
  cases a <;> cases b <;> rfl

theorem xor_self (a : Bool) : Boolean.xor a a = false := by
  cases a <;> rfl

theorem eqv_refl (a : Bool) : Boolean.eqv a a = true := by
  cases a <;> rfl

theorem eqv_iff_beq (a b : Bool) : Boolean.eqv a b = (a == b) := by
  cases a <;> cases b <;> rfl

theorem every_nil : Boolean.every [] = true := rfl

theorem some_nil : Boolean.some [] = false := rfl

theorem every_cons (b : Bool) (xs : List Bool) :
    Boolean.every (b :: xs) = (b && Boolean.every xs) := by
  cases b <;> (simp [Boolean.every, Id.run]; try rfl)

theorem some_cons (b : Bool) (xs : List Bool) :
    Boolean.some (b :: xs) = (b || Boolean.some xs) := by
  cases b <;> (simp [Boolean.some, Id.run]; try rfl)

theorem de_morgan_every_some (xs : List Bool) :
    Boolean.not (Boolean.every xs) = Boolean.some (xs.map Boolean.not) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [every_cons, List.map_cons, some_cons]
    cases b
    · rfl
    · simpa [Boolean.not] using ih

end FelsenEffect.Laws.BooleanLaws
