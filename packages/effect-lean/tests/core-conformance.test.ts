import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import {
  Arbitrary,
  Deferred,
  Effect,
  Exit,
  Fiber,
  Option,
  Queue,
  Schedule,
  Schema,
  Scope,
  Semaphore,
} from "effect";
import { describe, expect, it } from "vitest";

const ORACLE_BIN = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../lean/.lake/build/bin/core-oracle",
);

function runCoreOracle(lines: ReadonlyArray<string>): ReadonlyArray<string> {
  if (!fs.existsSync(ORACLE_BIN)) {
    throw new Error(`Missing core-oracle binary at ${ORACLE_BIN}. Run \`lake -d packages/effect-lean/lean build\`.`);
  }
  const res = spawnSync(ORACLE_BIN, [], {
    input: lines.join("\n") + "\n",
    encoding: "utf8",
  });
  expect(res.status).toBe(0);
  return res.stdout
    .trim()
    .split("\n")
    .map((line) => (line.startsWith("out:") ? line.slice(4) : line));
}

const SmallNat = Schema.Literals([0, 1, 2, 3, 4]);
const SmallPos = Schema.Literals([1, 2, 3, 4]);
const SmallInt = Schema.Int.pipe(Schema.check(Schema.makeFilter((n) => n >= -50 && n <= 50)));

const ScopeOpSchema = Schema.Union([
  Schema.TaggedStruct("Add", { id: Schema.Literals(["r1", "r2", "r3", "r4"]) }),
  Schema.TaggedStruct("Close", {}),
]);

const QueueOpSchema = Schema.Union([
  Schema.TaggedStruct("Offer", { val: SmallInt }),
  Schema.TaggedStruct("Take", {}),
]);

const DeferredOpSchema = Schema.Union([
  Schema.TaggedStruct("Complete", { val: SmallInt }),
  Schema.TaggedStruct("Poll", {}),
]);

const SemaphoreOpSchema = Schema.Union([
  Schema.TaggedStruct("Acquire", { n: SmallNat }),
  Schema.TaggedStruct("Release", { n: SmallNat }),
]);

describe("Differential Conformance: real effect@4.2.2 runtime vs Lean 4 EffectLean.Core", () => {
  it("Scope.addFinalizer & Scope.close match Lean Core across 100 random traces", async () => {
    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(Schema.Array(ScopeOpSchema));
    // @effect-diagnostics-next-line unstableApiUsage:off
    const traces = Effect.runSync(Arbitrary.sampleEffect(arb, { count: 100, seed: 101 }));

    const oracleLines = traces.map((ops) => {
      const encoded = ops.map((op) => (op._tag === "Add" ? `add:${op.id}` : "close")).join(",");
      return `scope|${encoded}`;
    });
    const leanOutputs = runCoreOracle(oracleLines);

    for (let i = 0; i < traces.length; i += 1) {
      const ops = traces[i]!;
      const realOut = await Effect.runPromise(
        Effect.gen(function* () {
          const scope = yield* Scope.make();
          const executed: Array<string> = [];
          let closed = false;

          for (const op of ops) {
            if (op._tag === "Add") {
              yield* Scope.addFinalizer(
                scope,
                Effect.sync(() => {
                  executed.push(op.id);
                }),
              );
            } else {
              closed = true;
              yield* Scope.close(scope, Exit.void);
            }
          }

          return `closed:${closed}|exec:${executed.join(",")}`;
        }),
      );
      expect(realOut).toBe(leanOutputs[i]);
    }
  });

  it("Queue.bounded offer & take match Lean Core across 100 random traces", async () => {
    const CaseSchema = Schema.Struct({
      capacity: SmallPos,
      ops: Schema.Array(QueueOpSchema),
    });
    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(CaseSchema);
    // @effect-diagnostics-next-line unstableApiUsage:off
    const cases = Effect.runSync(Arbitrary.sampleEffect(arb, { count: 100, seed: 202 }));

    const oracleLines = cases.map(({ capacity, ops }) => {
      const encoded = ops.map((op) => (op._tag === "Offer" ? `offer:${op.val}` : "take")).join(",");
      return `queue|${capacity}|${encoded}`;
    });
    const leanOutputs = runCoreOracle(oracleLines);

    for (let i = 0; i < cases.length; i += 1) {
      const { capacity, ops } = cases[i]!;
      const realOut = await Effect.runPromise(
        Effect.gen(function* () {
          const q = yield* Queue.bounded<number>(capacity);
          const log: Array<string> = [];

          for (const op of ops) {
            if (op._tag === "Offer") {
              const ok = Queue.offerUnsafe(q, op.val);
              log.push(String(ok));
            } else {
              const size = yield* Queue.size(q);
              if (size > 0) {
                const v = yield* Queue.take(q);
                log.push(`some:${v}`);
              } else {
                log.push("none");
              }
            }
          }
          return log.join(",");
        }),
      );
      expect(realOut).toBe(leanOutputs[i]);
    }
  });

  it("Deferred.complete & Deferred.poll match Lean Core across 100 random traces", async () => {
    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(Schema.Array(DeferredOpSchema));
    // @effect-diagnostics-next-line unstableApiUsage:off
    const traces = Effect.runSync(Arbitrary.sampleEffect(arb, { count: 100, seed: 303 }));

    const oracleLines = traces.map((ops) => {
      const encoded = ops.map((op) => (op._tag === "Complete" ? `complete:${op.val}` : "poll")).join(",");
      return `deferred|${encoded}`;
    });
    const leanOutputs = runCoreOracle(oracleLines);

    for (let i = 0; i < traces.length; i += 1) {
      const ops = traces[i]!;
      const realOut = await Effect.runPromise(
        Effect.gen(function* () {
          const d = yield* Deferred.make<number, string>();
          const log: Array<string> = [];

          for (const op of ops) {
            if (op._tag === "Complete") {
              const ok = yield* Deferred.succeed(d, op.val);
              log.push(String(ok));
            } else {
              const polled = yield* Deferred.poll(d);
              if (Option.isSome(polled)) {
                const v = yield* polled.value;
                log.push(`some:${v}`);
              } else {
                log.push("none");
              }
            }
          }
          return log.join(",");
        }),
      );
      expect(realOut).toBe(leanOutputs[i]);
    }
  });

  it("Semaphore permit accounting matches Lean Core across 100 random traces", async () => {
    const CaseSchema = Schema.Struct({
      maxPermits: SmallPos,
      ops: Schema.Array(SemaphoreOpSchema),
    });
    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(CaseSchema);
    // @effect-diagnostics-next-line unstableApiUsage:off
    const cases = Effect.runSync(Arbitrary.sampleEffect(arb, { count: 100, seed: 404 }));

    const oracleLines = cases.map(({ maxPermits, ops }) => {
      const encoded = ops
        .map((op) => (op._tag === "Acquire" ? `acq:${op.n}` : `rel:${op.n}`))
        .join(",");
      return `semaphore|${maxPermits}|${encoded}`;
    });
    const leanOutputs = runCoreOracle(oracleLines);

    for (let i = 0; i < cases.length; i += 1) {
      const { maxPermits, ops } = cases[i]!;
      const realOut = await Effect.runPromise(
        Effect.gen(function* () {
          const sem = yield* Semaphore.make(maxPermits);
          const log: Array<string> = [];

          for (const op of ops) {
            if (op._tag === "Acquire") {
              const acquired = yield* sem.withPermitsIfAvailable(op.n)(Effect.succeed(true));
              // Track non-blocking tryAcquire via take/release semantics
              if (Option.isSome(acquired)) {
                // Re-acquire the permits permanently to mirror manual tryAcquire
                yield* sem.take(op.n);
                log.push("true");
              } else {
                log.push("false");
              }
            } else {
              const after = yield* sem.release(op.n);
              log.push(String(after));
            }
          }
          return log.join(",");
        }),
      );
      expect(realOut).toBe(leanOutputs[i]);
    }
  });

  it("Schedule.recurs repeat count matches Lean Core across 50 random bounds", async () => {
    const RecursSchema = Schema.Literals([0, 1, 2, 3, 4, 5, 6, 7]);
    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(RecursSchema);
    // @effect-diagnostics-next-line unstableApiUsage:off
    const bounds = Effect.runSync(Arbitrary.sampleEffect(arb, { count: 50, seed: 505 }));

    const oracleLines = bounds.map((n) => `schedule_recurs|${n}`);
    const leanOutputs = runCoreOracle(oracleLines);

    for (let i = 0; i < bounds.length; i += 1) {
      const n = bounds[i]!;
      const repeats = await Effect.runPromise(
        Effect.gen(function* () {
          let count = 0;
          yield* Effect.sync(() => {
            count += 1;
          }).pipe(Effect.repeat(Schedule.recurs(n)));
          // Effect.repeat runs initial + n repeats => total = n + 1, so repeats = count - 1
          return String(count - 1);
        }),
      );
      expect(repeats).toBe(leanOutputs[i]);
    }
  });

  it("Concurrency uninterruptibleMask + interruption + finalizer matches Lean Core", async () => {
    const leanOutputs = runCoreOracle([
      "concurrency|uninterruptible|critical",
      "concurrency|supervision|false",
      "concurrency|supervision|true",
    ]);

    // 1. uninterruptibleMask defers interruption until region exits, then runs finalizer
    const unintOut = await Effect.runPromise(
      Effect.gen(function* () {
        const log: Array<string> = [];
        let finRan = false;
        const entered = yield* Deferred.make<void>();
        const releaseRegion = yield* Deferred.make<void>();

        const fiber = yield* Effect.forkChild(
          Effect.uninterruptibleMask(() =>
            Effect.gen(function* () {
              yield* Deferred.succeed(entered, undefined);
              yield* Deferred.await(releaseRegion);
              log.push("critical");
            }),
          ).pipe(
            Effect.andThen(
              Effect.sync(() => {
                log.push("after");
              }),
            ),
            Effect.ensuring(
              Effect.sync(() => {
                finRan = true;
              }),
            ),
          ),
        );

        yield* Deferred.await(entered);
        const intFiber = yield* Effect.forkChild(Fiber.interrupt(fiber));
        yield* Effect.yieldNow;
        yield* Deferred.succeed(releaseRegion, undefined);
        yield* Fiber.await(intFiber);
        return `log:${log.join(",")}|fin:${finRan}`;
      }),
    );
    expect(unintOut).toBe(leanOutputs[0]);

    // 2. Supervised child (`forkChild`) is interrupted on parent exit; daemon (`forkDetach`) survives
    const checkSupervision = (daemon: boolean) =>
      Effect.runPromise(
        Effect.gen(function* () {
          const started = yield* Deferred.make<void>();
          const childInterrupted = yield* Deferred.make<boolean>();

          const parent = yield* Effect.forkDetach(
            Effect.gen(function* () {
              const childTask = Deferred.succeed(started, undefined).pipe(
                Effect.andThen(Effect.never),
                Effect.onInterrupt(() => Deferred.succeed(childInterrupted, true)),
              );
              if (daemon) {
                const df = yield* Effect.forkDetach(childTask);
                yield* Deferred.await(started);
                return df;
              }
              const cf = yield* Effect.forkChild(childTask);
              yield* Deferred.await(started);
              return cf;
            }),
          );

          const childFiber = yield* Fiber.join(parent);
          yield* Effect.yieldNow;
          const polled = yield* Deferred.poll(childInterrupted);
          const signaled = Option.isSome(polled);
          if (!signaled) {
            yield* Fiber.interrupt(childFiber);
          }
          return `signaled:${signaled}`;
        }),
      );

    expect(await checkSupervision(false)).toBe(leanOutputs[1]);
    expect(await checkSupervision(true)).toBe(leanOutputs[2]);
  });
});
