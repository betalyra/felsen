import Felsen.Prelude

/- BEGIN GENERATED: pricing.ts -/
namespace Generated.Pricing

open Felsen

inductive Discount where
  | None
  | Flat (cents : Int)
  | CappedFlat (cents : Int) (maxCents : Int)
  deriving Repr, DecidableEq

structure LineItem where
  unitPriceCents : Int
  quantity : Int
  deriving Repr, DecidableEq

def clampNonNeg (n : Int) : Int :=
  (if (n < (0 : Int)) then (0 : Int) else n)

def lineTotal (item : LineItem) : Int :=
  ((clampNonNeg item.unitPriceCents) * (clampNonNeg item.quantity))

def orderSubtotal (items : List LineItem) : Int :=
  (items.foldl (fun acc item => (acc + (lineTotal item))) (0 : Int))

def applyDiscount (subtotalCents : Int) (discount : Discount) : Int :=
  match discount with
  | .None =>
    (clampNonNeg subtotalCents)
  | .Flat discount_cents =>
    (clampNonNeg ((clampNonNeg subtotalCents) - (clampNonNeg discount_cents)))
  | .CappedFlat discount_cents discount_maxCents =>
    (clampNonNeg ((clampNonNeg subtotalCents) - ((if ((clampNonNeg discount_cents) < (clampNonNeg discount_maxCents)) then (clampNonNeg discount_cents) else (clampNonNeg discount_maxCents)))))

end Generated.Pricing
/- END GENERATED: pricing.ts -/

namespace PricingProofs

open Generated.Pricing

theorem clampNonNeg_nonneg (n : Int) : clampNonNeg n ≥ 0 := by
  unfold clampNonNeg
  split <;> omega

theorem clampNonNeg_of_nonneg (n : Int) (h : n ≥ 0) : clampNonNeg n = n := by
  unfold clampNonNeg
  split <;> omega

theorem applyDiscount_nonneg (subtotal : Int) (d : Discount) :
    applyDiscount subtotal d ≥ 0 := by
  cases d <;> unfold applyDiscount <;> exact clampNonNeg_nonneg _

theorem applyDiscount_le_subtotal (subtotal : Int) (h : subtotal ≥ 0) (d : Discount) :
    applyDiscount subtotal d ≤ subtotal := by
  cases d with
  | None =>
    unfold applyDiscount clampNonNeg
    split <;> omega
  | Flat cents =>
    unfold applyDiscount clampNonNeg
    repeat (split <;> try omega)
  | CappedFlat cents maxCents =>
    unfold applyDiscount clampNonNeg
    dsimp only
    repeat (split <;> try omega)

theorem none_discount_identity (subtotal : Int) (h : subtotal ≥ 0) :
    applyDiscount subtotal Discount.None = subtotal := by
  unfold applyDiscount
  exact clampNonNeg_of_nonneg subtotal h

end PricingProofs
