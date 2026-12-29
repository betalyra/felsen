import FelsenEffect.Generated.Number

namespace FelsenEffect.Laws.NumberLaws

open FelsenEffect.Generated.Number

theorem sum_comm (a b : Int) : sum a b = sum b a := by
  unfold sum; omega

theorem sum_assoc (a b c : Int) : sum (sum a b) c = sum a (sum b c) := by
  unfold sum; omega

theorem sum_zero_right (a : Int) : sum a 0 = a := by
  unfold sum; omega

theorem subtract_self (a : Int) : subtract a a = 0 := by
  unfold subtract; omega

theorem multiply_comm (a b : Int) : multiply a b = multiply b a := by
  unfold multiply; exact Int.mul_comm a b

theorem increment_decrement (n : Int) : increment (decrement n) = n := by
  unfold increment decrement; omega

theorem decrement_increment (n : Int) : decrement (increment n) = n := by
  unfold increment decrement; omega

end FelsenEffect.Laws.NumberLaws
