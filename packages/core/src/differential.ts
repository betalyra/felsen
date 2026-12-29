import { spawnSync } from "node:child_process";
import fs from "node:fs";
import { Arbitrary, Effect, type Schema } from "effect";

export interface DifferentialVerifyOptions<A> {
  /** Path to compiled Lean 4 oracle binary (e.g. `.lake/build/bin/my-oracle`). */
  readonly oracleBin: string;
  /** Effect Schema describing the random input space. */
  readonly inputSchema: Schema.Schema<A>;
  /** Serialize one input sample to a single stdin line for the Lean oracle. */
  readonly encodeInput: (input: A) => string;
  /** Run the TypeScript implementation and serialize its output to match Lean's stdout line. */
  readonly runTs: (input: A) => string;
  /** Number of random traces to test (default: 500). */
  readonly count?: number;
  /** Deterministic PRNG seed (default: 42). */
  readonly seed?: number;
  /** Optional prefix stripped from each Lean stdout line (e.g. `"out:"`). */
  readonly stdoutPrefix?: string;
}

export interface DifferentialMismatch<A> {
  readonly index: number;
  readonly input: A;
  readonly tsOutput: string;
  readonly leanOutput: string;
}

export type DifferentialVerifyResult<A> =
  | { readonly ok: true; readonly tested: number }
  | { readonly ok: false; readonly tested: number; readonly mismatch: DifferentialMismatch<A> };

/**
 * Reusable Cedar-style differential verifier: runs `count` Effect Arbitrary inputs through
 * both a TypeScript implementation and a compiled Lean 4 oracle executable, reporting the
 * exact first mismatch if they diverge.
 */
export function verifyDifferential<A>(
  opts: DifferentialVerifyOptions<A>,
): DifferentialVerifyResult<A> {
  if (!fs.existsSync(opts.oracleBin)) {
    throw new Error(`Missing Lean oracle binary at ${opts.oracleBin}`);
  }
  const count = opts.count ?? 500;
  const seed = opts.seed ?? 42;
  // @effect-diagnostics-next-line unstableApiUsage:off
  const arb = Arbitrary.schema(opts.inputSchema);
  // @effect-diagnostics-next-line unstableApiUsage:off
  const samples = Effect.runSync(Arbitrary.sampleEffect(arb, { count, seed }));

  const stdinPayload = samples.map(opts.encodeInput).join("\n") + "\n";
  const res = spawnSync(opts.oracleBin, [], {
    input: stdinPayload,
    encoding: "utf8",
  });
  if (res.status !== 0) {
    throw new Error(`Lean oracle exited with code ${res.status}: ${res.stderr}`);
  }

  const prefix = opts.stdoutPrefix ?? "";
  const leanOutputs = res.stdout
    .trimEnd()
    .split("\n")
    .filter((l) => l.length > 0)
    .map((l) => (prefix.length > 0 && l.startsWith(prefix) ? l.slice(prefix.length) : l));

  for (let i = 0; i < samples.length; i += 1) {
    const input = samples[i]!;
    const tsOutput = opts.runTs(input);
    const leanOutput = leanOutputs[i] ?? "<missing>";
    if (tsOutput !== leanOutput) {
      return {
        ok: false,
        tested: i + 1,
        mismatch: { index: i, input, tsOutput, leanOutput },
      };
    }
  }

  return { ok: true, tested: samples.length };
}
