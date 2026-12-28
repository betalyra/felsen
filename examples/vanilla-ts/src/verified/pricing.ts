export type Discount =
  | { readonly _tag: "None" }
  | { readonly _tag: "Flat"; readonly cents: bigint }
  | { readonly _tag: "CappedFlat"; readonly cents: bigint; readonly maxCents: bigint };

export interface LineItem {
  readonly unitPriceCents: bigint;
  readonly quantity: bigint;
}

export function clampNonNeg(n: bigint): bigint {
  return n < 0n ? 0n : n;
}

export function lineTotal(item: LineItem): bigint {
  return clampNonNeg(item.unitPriceCents) * clampNonNeg(item.quantity);
}

export function orderSubtotal(items: ReadonlyArray<LineItem>): bigint {
  return items.reduce((acc, item) => acc + lineTotal(item), 0n);
}

export function applyDiscount(subtotalCents: bigint, discount: Discount): bigint {
  switch (discount._tag) {
    case "None":
      return clampNonNeg(subtotalCents);
    case "Flat":
      return clampNonNeg(clampNonNeg(subtotalCents) - clampNonNeg(discount.cents));
    case "CappedFlat":
      return clampNonNeg(
        clampNonNeg(subtotalCents) -
          (clampNonNeg(discount.cents) < clampNonNeg(discount.maxCents)
            ? clampNonNeg(discount.cents)
            : clampNonNeg(discount.maxCents)),
      );
  }
}
