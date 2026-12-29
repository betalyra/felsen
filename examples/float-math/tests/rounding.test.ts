import { describe, expect, it } from "vitest";
import {
  applyDiscount,
  beyondMaxSafeInteger,
  boundedDistance,
  clampUnit,
  euclideanNorm,
  isValidMeasurement,
  tenthPlusFifth,
} from "../src/verified/rounding.js";

describe("IEEE-754 binary64 runtime behavior (V8)", () => {
  it("exhibits the classic 0.1 + 0.2 !== 0.3 binary64 rounding trap", () => {
    expect(tenthPlusFifth()).not.toBe(0.3);
    expect(tenthPlusFifth()).toBe(0.30000000000000004);
  });

  it("loses unit precision immediately above Number.MAX_SAFE_INTEGER (2^53)", () => {
    expect(beyondMaxSafeInteger()).toBe(9007199254740992);
  });

  it("computes bounded discounts, clamping, norms, and finiteness checks", () => {
    expect(applyDiscount(100, 0.25)).toBe(75);
    expect(clampUnit(-0.5)).toBe(0);
    expect(clampUnit(0.5)).toBe(0.5);
    expect(clampUnit(1.5)).toBe(1);
    expect(euclideanNorm(3, 4)).toBe(5);
    expect(boundedDistance(2, 10, 5)).toBe(5);
    expect(isValidMeasurement(42.5)).toBe(true);
    expect(isValidMeasurement(Number.NaN)).toBe(false);
    expect(isValidMeasurement(Number.POSITIVE_INFINITY)).toBe(false);
  });
});
