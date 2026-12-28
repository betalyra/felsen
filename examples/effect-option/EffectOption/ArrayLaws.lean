import EffectOption.Generated.Array

namespace EffectOption.ArrayLaws

open EffectOption.Generated.Array

theorem of_length {A : Type} (a : A) : (of a).length = 1 := rfl

theorem prepend_length {A : Type} (xs : List A) (x : A) :
    (prepend xs x).length = xs.length + 1 := by
  simp [prepend]

theorem append_length {A : Type} (xs : List A) (x : A) :
    (append xs x).length = xs.length + 1 := by
  simp [append]

theorem prepend_empty_eq_of {A : Type} (x : A) :
    prepend ([] : List A) x = of x := by
  rfl

theorem append_empty_eq_of {A : Type} (x : A) :
    append ([] : List A) x = of x := by
  rfl

theorem prepend_head {A : Type} (xs : List A) (x : A) :
    (prepend xs x).head? = some x := by
  rfl

theorem append_getLast {A : Type} (xs : List A) (x : A) :
    (append xs x).getLast? = some x := by
  simp [append]

end EffectOption.ArrayLaws
