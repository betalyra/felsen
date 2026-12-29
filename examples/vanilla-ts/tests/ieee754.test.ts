import { describe, expect, it } from "vitest";
import {
  absFloat64,
  isFiniteFloat64,
  isInfFloat64,
  isNaNFloat64,
  isNegativeFloat64,
  isZeroFloat64,
  negFloat64,
} from "../src/verified/ieee754.js";

const f64 = new Float64Array(1);
const u64 = new BigUint64Array(f64.buffer);

function toBits(n: number): bigint {
  f64[0] = n;
  return u64[0]!;
}

function fromBits(b: bigint): number {
  u64[0] = b;
  return f64[0]!;
}

describe("vanilla-ts IEEE-754 Float64 showcase (verified via Lean 4.37 bv_decide)", () => {
  it("matches V8 IEEE-754 binary64 behavior across normal numbers, signed zeros, Infinity, and NaN", () => {
    const samples = [0, -0, 1, -1, 3.141592653589793, -42.5, Number.POSITIVE_INFINITY, Number.NEGATIVE_INFINITY, Number.NaN];

    for (const n of samples) {
      const bits = toBits(n);
      expect(isNaNFloat64(bits)).toBe(Number.isNaN(n));
      expect(isFiniteFloat64(bits)).toBe(Number.isFinite(n));
      expect(isInfFloat64(bits)).toBe(!Number.isFinite(n) && !Number.isNaN(n));
      expect(isZeroFloat64(bits)).toBe(n === 0);

      if (!Number.isNaN(n)) {
        expect(Object.is(fromBits(negFloat64(bits)), -n)).toBe(true);
        expect(Object.is(fromBits(absFloat64(bits)), Math.abs(n))).toBe(true);
      } else {
        expect(Number.isNaN(fromBits(negFloat64(bits)))).toBe(true);
        expect(Number.isNaN(fromBits(absFloat64(bits)))).toBe(true);
      }
    }

    // Signed zero distinction: -0 and +0 have distinct sign bits, both are zero
    expect(isNegativeFloat64(toBits(-0))).toBe(true);
    expect(isNegativeFloat64(toBits(0))).toBe(false);
    expect(isZeroFloat64(toBits(-0))).toBe(true);
    expect(isZeroFloat64(toBits(0))).toBe(true);
  });
});
