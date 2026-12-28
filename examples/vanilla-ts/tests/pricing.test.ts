import { describe, expect, it } from "vitest";
import { applyDiscount, lineTotal, orderSubtotal } from "../src/verified/pricing.js";

describe("vanilla-ts pricing (zero Effect dependency)", () => {
  it("computes line totals and order subtotals", () => {
    expect(lineTotal({ unitPriceCents: 500n, quantity: 3n })).toBe(1500n);
    expect(
      orderSubtotal([
        { unitPriceCents: 500n, quantity: 2n },
        { unitPriceCents: 250n, quantity: 4n },
      ]),
    ).toBe(2000n);
  });

  it("applies discounts while never going negative", () => {
    expect(applyDiscount(1000n, { _tag: "None" })).toBe(1000n);
    expect(applyDiscount(1000n, { _tag: "Flat", cents: 300n })).toBe(700n);
    expect(applyDiscount(1000n, { _tag: "Flat", cents: 5000n })).toBe(0n);
    expect(applyDiscount(1000n, { _tag: "CappedFlat", cents: 800n, maxCents: 250n })).toBe(750n);
  });
});
