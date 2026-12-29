import { execFileSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { describe, expect, it } from "vitest";

const f64 = new Float64Array(1);
const u64 = new BigUint64Array(f64.buffer);

function floatToBits(x: number): bigint {
  f64[0] = x;
  return u64[0]!;
}

function bitsToFloat(bits: bigint): number {
  u64[0] = bits;
  return f64[0]!;
}

function findLeanFloatDir(): string | undefined {
  const candidates = [
    path.resolve(process.cwd(), "packages/core/lean-float"),
    path.resolve(process.cwd(), "../../packages/core/lean-float"),
  ];
  return candidates.find(
    (dir) =>
      fs.existsSync(path.join(dir, "FloatOracle.lean")) &&
      fs.existsSync(path.join(dir, ".lake/build/lib/lean/FelsenFloat.olean")),
  );
}

describe("Differential Conformance: V8 IEEE-754 number vs Lean FloatLib Binary64 oracle", () => {
  const leanFloatDir = findLeanFloatDir();

  it.skipIf(!leanFloatDir)(
    "matches V8 bit-for-bit across edge cases and 200 random doubles on +, -, *, /, min, max, abs, sqrt, isNaN, isFinite",
    { timeout: 60_000 },
    () => {
      const edgeValues: ReadonlyArray<number> = [
        0,
        -0,
        0.1,
        0.2,
        0.3,
        -0.5,
        1,
        -1,
        2,
        3.141592653589793,
        Number.MIN_VALUE,
        -Number.MIN_VALUE,
        Number.EPSILON,
        Number.MAX_SAFE_INTEGER,
        9007199254740992,
        Number.MAX_VALUE,
        -Number.MAX_VALUE,
        Number.POSITIVE_INFINITY,
        Number.NEGATIVE_INFINITY,
        Number.NaN,
      ];

      // Deterministic PRNG for 200 random finite doubles
      let state = 0x9e3779b9n;
      const nextRandom = (): number => {
        state = (state * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n);
        const signed = Number(state & 0x1fffffffffffffn) / 9007199254740992;
        const exp = Number((state >> 53n) & 0x1fn) - 16;
        const sign = (state >> 58n) & 1n ? -1 : 1;
        return sign * signed * 2 ** exp;
      };

      const queries: Array<string> = [];
      const expected: Array<{ readonly kind: "bits"; readonly val: number } | { readonly kind: "bool"; readonly val: boolean }> = [];

      const binOps: ReadonlyArray<readonly [string, (a: number, b: number) => number]> = [
        ["add", (a, b) => a + b],
        ["sub", (a, b) => a - b],
        ["mul", (a, b) => a * b],
        ["div", (a, b) => a / b],
        ["min", (a, b) => Math.min(a, b)],
        ["max", (a, b) => Math.max(a, b)],
      ];

      // Test edge value pairs (including ±0, subnormals, ±Inf, NaN, 0.1+0.2, 2^53+1)
      for (const a of edgeValues) {
        for (const [op, fn] of binOps) {
          for (const b of [0, -0, 0.2, 1, -1, Number.POSITIVE_INFINITY, Number.NaN]) {
            queries.push(`${op} ${floatToBits(a)} ${floatToBits(b)}`);
            expected.push({ kind: "bits", val: fn(a, b) });
          }
        }
        queries.push(`abs ${floatToBits(a)}`);
        expected.push({ kind: "bits", val: Math.abs(a) });
        queries.push(`sqrt ${floatToBits(a)}`);
        expected.push({ kind: "bits", val: Math.sqrt(a) });
        queries.push(`isNaN ${floatToBits(a)}`);
        expected.push({ kind: "bool", val: Number.isNaN(a) });
        queries.push(`isFinite ${floatToBits(a)}`);
        expected.push({ kind: "bool", val: Number.isFinite(a) });
      }

      // Fuzz 200 random finite double pairs
      for (let i = 0; i < 200; i += 1) {
        const a = nextRandom();
        const b = nextRandom();
        for (const [op, fn] of binOps) {
          queries.push(`${op} ${floatToBits(a)} ${floatToBits(b)}`);
          expected.push({ kind: "bits", val: fn(a, b) });
        }
        queries.push(`sqrt ${floatToBits(Math.abs(a))}`);
        expected.push({ kind: "bits", val: Math.sqrt(Math.abs(a)) });
      }

      const rawOut = execFileSync("lake", ["env", "lean", "--run", "FloatOracle.lean"], {
        cwd: leanFloatDir!,
        input: `${queries.join("\n")}\n`,
        encoding: "utf8",
      });
      const lines = rawOut.trim().split("\n");
      expect(lines.length).toBe(expected.length);

      for (let i = 0; i < expected.length; i += 1) {
        const exp = expected[i]!;
        const actual = lines[i]!.trim();
        if (exp.kind === "bool") {
          expect(actual).toBe(String(exp.val));
        } else {
          const actualBits = BigInt(actual);
          if (Number.isNaN(exp.val)) {
            expect(Number.isNaN(bitsToFloat(actualBits))).toBe(true);
          } else {
            expect(actualBits).toBe(floatToBits(exp.val));
          }
        }
      }
    },
  );
});
