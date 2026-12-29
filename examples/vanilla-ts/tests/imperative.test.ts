import { describe, expect, it } from "vitest";
import { countAbove, filterPositive, sumPositives } from "../src/verified/imperative.js";

describe("imperative --feature imperative examples", () => {
  it("sums only positive values", () => {
    expect(sumPositives([])).toBe(0n);
    expect(sumPositives([-5n, 0n, -1n])).toBe(0n);
    expect(sumPositives([-2n, 3n, 0n, 7n, -1n])).toBe(10n);
  });

  it("counts elements strictly above a threshold", () => {
    expect(countAbove([], 0n)).toBe(0n);
    expect(countAbove([1n, 5n, 10n, 2n], 3n)).toBe(2n);
  });

  it("filters positive elements into a new array", () => {
    expect(filterPositive([])).toEqual([]);
    expect(filterPositive([-3n, 0n, 4n, -1n, 9n])).toEqual([4n, 9n]);
  });
});
