namespace TsLean.BigInt

/-- JS/TS `bigint` division (`a / b`): truncates toward zero (`Int.tdiv`),
    matching ECMAScript BigInt semantics (`-7n / 2n === -3n`). -/
def tsDiv (a b : Int) : Int :=
  Int.tdiv a b

/-- JS/TS `bigint` remainder (`a % b`): truncating remainder (`Int.tmod`),
    matching ECMAScript BigInt semantics (`-7n % 2n === -1n`). -/
def tsMod (a b : Int) : Int :=
  Int.tmod a b

def tsAbs (a : Int) : Int :=
  if a < 0 then -a else a

def tsMin (a b : Int) : Int :=
  if a ≤ b then a else b

def tsMax (a b : Int) : Int :=
  if a ≤ b then b else a

def tsClamp (lo hi x : Int) : Int :=
  tsMax lo (tsMin hi x)

/-- Fundamental ECMAScript Division Identity: `b * tsDiv a b + tsMod a b = a`. -/
theorem tsDiv_add_tsMod (a b : Int) :
    b * tsDiv a b + tsMod a b = a := by
  exact Int.mul_tdiv_add_tmod a b

/-- Exact JS Negative-Operand Check: `-7n / 2n = -3n` and `-7n % 2n = -1n`
    (unlike Lean's Euclidean `-7 / 2 = -4` and `-7 % 2 = 1`). -/
theorem tsDiv_neg_seven_two : tsDiv (-7) 2 = -3 ∧ tsMod (-7) 2 = -1 := by
  decide

/-- Agreement with Euclidean division on non-negative operands. -/
theorem tsDiv_nonneg_eq_ediv (a b : Int) (ha : 0 ≤ a) :
    tsDiv a b = a / b := by
  exact Int.tdiv_eq_ediv_of_nonneg ha

theorem tsMod_nonneg_eq_emod (a b : Int) (ha : 0 ≤ a) :
    tsMod a b = a % b := by
  exact Int.tmod_eq_emod_of_nonneg ha

theorem tsAbs_nonneg (a : Int) : 0 ≤ tsAbs a := by
  unfold tsAbs; split <;> omega

theorem tsAbs_idem (a : Int) : tsAbs (tsAbs a) = tsAbs a := by
  unfold tsAbs
  split
  · split <;> omega
  · rfl

theorem tsClamp_bounds (lo hi x : Int) (h : lo ≤ hi) :
    lo ≤ tsClamp lo hi x ∧ tsClamp lo hi x ≤ hi := by
  unfold tsClamp tsMax tsMin
  by_cases h1 : hi ≤ x
  · simp [h1, h]
  · by_cases h2 : lo ≤ x
    · simp [h1, h2]; omega
    · simp [h1, h2, h]

end TsLean.BigInt
