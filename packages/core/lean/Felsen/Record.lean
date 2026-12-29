namespace Felsen

/-- Pure immutable dictionary model for TypeScript `Readonly<Record<K, V>>` / `ReadonlyMap<K, V>`. -/
abbrev TsRecord (K V : Type) := List (K × V)

namespace Record

def empty {K V : Type} : TsRecord K V := []

def get {K V : Type} [BEq K] (m : TsRecord K V) (k : K) : Option V :=
  match m.find? (fun p => p.1 == k) with
  | some p => some p.2
  | none => none

def has {K V : Type} [BEq K] (m : TsRecord K V) (k : K) : Bool :=
  (get m k).isSome

def set {K V : Type} [BEq K] (m : TsRecord K V) (k : K) (v : V) : TsRecord K V :=
  (k, v) :: m.filter (fun p => !(p.1 == k))

def remove {K V : Type} [BEq K] (m : TsRecord K V) (k : K) : TsRecord K V :=
  m.filter (fun p => !(p.1 == k))

/-- Lookup-After-Set (Same Key): reading a key immediately after setting it returns `some v`. -/
theorem get_set_same {K V : Type} [BEq K] [LawfulBEq K] (m : TsRecord K V) (k : K) (v : V) :
    get (set m k v) k = some v := by
  simp [get, set]

/-- Lookup-After-Set (Distinct Key): setting `k1` never alters the value stored at `k2 ≠ k1`. -/
theorem get_set_other {K V : Type} [BEq K] [LawfulBEq K] (m : TsRecord K V)
    (k1 k2 : K) (v : V) (hne : k1 ≠ k2) :
    get (set m k1 v) k2 = get m k2 := by
  have h12 : (k1 == k2) = false := beq_false_of_ne hne
  unfold get set
  simp only [List.find?_cons, h12, List.find?_filter]
  congr 1
  congr 1
  funext p
  by_cases hp : p.1 == k2
  · have hne1 : (p.1 == k1) = false := by
      have heq : p.1 = k2 := eq_of_beq hp
      rw [heq]; exact beq_false_of_ne (Ne.symm hne)
    simp [hp, hne1]
  · simp [hp]

/-- Lookup-After-Remove (Same Key): reading a removed key always returns `none`. -/
theorem get_remove_same {K V : Type} [BEq K] [LawfulBEq K] (m : TsRecord K V) (k : K) :
    get (remove m k) k = none := by
  have hf : List.find? (fun _ : K × V => false) m = none := List.find?_eq_none.mpr (by simp)
  simp [get, remove, List.find?_filter, hf]

end Record

end Felsen
