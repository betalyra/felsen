import FelsenEffect.Generated.String

namespace FelsenEffect.Laws.StringLaws

open FelsenEffect.Generated.String

theorem concat_empty_left (s : String) : concat "" s = s := by
  simp [concat]

theorem concat_empty_right (s : String) : concat s "" = s := by
  simp [concat]

theorem concat_assoc (a b c : String) : concat (concat a b) c = concat a (concat b c) := by
  simp [concat, String.append_assoc]

theorem isEmpty_empty : isEmpty "" = true := by
  rfl

theorem isEmpty_iff_length_zero (s : String) : isEmpty s = true ↔ s.length = 0 := by
  unfold isEmpty
  constructor
  · intro h
    have h1 : Int.ofNat s.length = (0 : Int) := by simpa using h
    exact Int.ofNat.inj h1
  · intro h
    simp [h]

end FelsenEffect.Laws.StringLaws
