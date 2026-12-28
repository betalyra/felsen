import { Arbitrary, Effect, Schema } from "effect";

export interface CounterexampleOptions {
  /** Number of random inputs to sample before giving up (default: 250). */
  readonly count?: number;
  /** Deterministic PRNG seed for reproducible counterexamples (default: 42). */
  readonly seed?: number;
  /** Maximum shrinking rounds once a failing input is found (default: 32). */
  readonly maxShrinkSteps?: number;
}

export type CounterexampleResult<A> =
  | { readonly found: false; readonly tested: number }
  | {
      readonly found: true;
      readonly tested: number;
      readonly original: A;
      readonly minimal: A;
      readonly shrinkSteps: number;
    };

function shrinkCandidates(value: unknown): ReadonlyArray<unknown> {
  if (typeof value === "bigint") {
    if (value === 0n) return [];
    const half = value / 2n;
    const step = value > 0n ? value - 1n : value + 1n;
    return [0n, ...(value < 0n ? [-value] : []), half, step].filter((v) => v !== value);
  }
  if (typeof value === "number") {
    if (value === 0) return [];
    const half = Math.trunc(value / 2);
    const step = value > 0 ? value - 1 : value + 1;
    return [0, ...(value < 0 ? [-value] : []), half, step].filter((v) => v !== value);
  }
  if (typeof value === "string") {
    if (value.length === 0) return [];
    return ["", value.slice(0, Math.floor(value.length / 2)), value.slice(0, -1)].filter(
      (s) => s !== value,
    );
  }
  if (Array.isArray(value)) {
    if (value.length === 0) return [];
    const out: Array<unknown> = [
      [],
      value.slice(0, Math.floor(value.length / 2)),
      value.slice(1),
      value.slice(0, -1),
    ];
    value.forEach((el, idx) => {
      for (const shrunkEl of shrinkCandidates(el).slice(0, 2)) {
        const next = [...value];
        next[idx] = shrunkEl;
        out.push(next);
      }
    });
    return out;
  }
  if (typeof value === "object" && value !== null) {
    const rec = value as Record<string, unknown>;
    const out: Array<unknown> = [];
    for (const [k, v] of Object.entries(rec)) {
      for (const shrunkV of shrinkCandidates(v).slice(0, 3)) {
        out.push({ ...rec, [k]: shrunkV });
      }
    }
    return out;
  }
  return [];
}

/**
 * Fuzzes a TypeScript property with `Effect.Arbitrary` and shrinks any failing input
 * to a minimal concrete TypeScript counterexample.
 */
export function findCounterexample<A>(
  schema: Schema.Schema<A>,
  property: (input: A) => boolean,
  options: CounterexampleOptions = {},
): CounterexampleResult<A> {
  const count = options.count ?? 250;
  const seed = options.seed ?? 42;
  const maxShrinkSteps = options.maxShrinkSteps ?? 32;

  // @effect-diagnostics-next-line unstableApiUsage:off
  const arb = Arbitrary.schema(schema);
  // @effect-diagnostics-next-line unstableApiUsage:off
  const samples = Effect.runSync(Arbitrary.sampleEffect(arb, { count, seed }));

  const failIdx = samples.findIndex((sample) => {
    try {
      return !property(sample);
    } catch {
      return true;
    }
  });

  if (failIdx === -1) {
    return { found: false, tested: samples.length };
  }

  const isValid = Schema.is(schema);
  const original = samples[failIdx]!;
  let minimal: A = original;
  let shrinkSteps = 0;

  while (shrinkSteps < maxShrinkSteps) {
    const candidates = shrinkCandidates(minimal).filter((c): c is A => isValid(c));
    const smaller = candidates.find((cand) => {
      try {
        return !property(cand);
      } catch {
        return true;
      }
    });
    if (smaller === undefined) break;
    minimal = smaller;
    shrinkSteps += 1;
  }

  return {
    found: true,
    tested: failIdx + 1,
    original,
    minimal,
    shrinkSteps,
  };
}
