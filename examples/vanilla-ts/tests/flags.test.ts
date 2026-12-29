import { describe, expect, it } from "vitest";
import {
  displayRole,
  effectiveMask,
  grantFlag,
  hasFlag,
  isEven,
  isOdd,
  revokeFlag,
  seekTarget,
  toggleFlag,
} from "../src/verified/flags.js";

describe("vanilla-ts flags showcase (BitVec32, T | undefined, mutual recursion, partial_fixpoint)", () => {
  it("computes bitmask permissions matching Lean bv_decide theorems", () => {
    const READ = 1n;
    const WRITE = 2n;
    const perms = grantFlag(READ, WRITE);
    expect(hasFlag(perms, WRITE)).toBe(true);
    expect(hasFlag(revokeFlag(perms, WRITE), WRITE)).toBe(false);
    expect(toggleFlag(toggleFlag(perms, WRITE), WRITE)).toBe(perms);
  });

  it("handles optional struct fields and T | undefined matching Lean grind theorems", () => {
    expect(displayRole(undefined)).toBe("guest");
    expect(displayRole({ role: "admin", baseMask: 1n })).toBe("admin");
    expect(effectiveMask({ role: "user", baseMask: 1n })).toBe(1n);
    expect(effectiveMask({ role: "user", baseMask: 1n, overrideMask: 7n })).toBe(7n);
  });

  it("evaluates mutually recursive parity and partial_fixpoint search", () => {
    expect(isEven(0n)).toBe(true);
    expect(isEven(4n)).toBe(true);
    expect(isOdd(3n)).toBe(true);
    expect(seekTarget(2n, 5n)).toBe(5n);
  });
});
