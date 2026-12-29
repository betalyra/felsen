import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { Arbitrary, Effect, Schema } from "effect";
import { describe, expect, it } from "vitest";
import { verifyDifferential } from "../src/index.js";

const ORACLE_BIN = path.resolve(
  path.dirname(fileURLToPath(import.meta.url)),
  "../lean/.lake/build/bin/ts-oracle",
);

function runTsOracle(lines: ReadonlyArray<string>): ReadonlyArray<string> {
  if (!fs.existsSync(ORACLE_BIN)) {
    throw new Error(`Missing ts-oracle binary at ${ORACLE_BIN}. Run \`lake -d packages/core/lean build\`.`);
  }
  const res = spawnSync(ORACLE_BIN, [], {
    input: lines.join("\n") + "\n",
    encoding: "utf8",
  });
  expect(res.status).toBe(0);
  return res.stdout
    .trimEnd()
    .split("\n")
    .filter((l) => l.length > 0)
    .map((l) => (l.startsWith("out:") ? l.slice(4) : l));
}

describe("Differential Conformance: real V8/JS runtime vs Lean 4 Felsen", () => {
  it("Felsen.BigInt tsDiv & tsMod match V8 BigInt / and % across 200 random signed pairs", () => {
    const numSchema = Schema.Literals([-100, -17, -7, -2, -1, 0, 1, 2, 7, 17, 100]);
    const divSchema = Schema.Literals([-13, -7, -3, -2, -1, 1, 2, 3, 7, 13]);
    const pairSchema = Schema.Struct({ a: numSchema, b: divSchema });
    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(pairSchema);
    const pairs = Effect.runSync(
      // @effect-diagnostics-next-line unstableApiUsage:off
      Arbitrary.sampleEffect(arb, 200),
    );

    const oracleLines = pairs.map((p) => `divmod|${p.a}|${p.b}`);
    const leanOutputs = runTsOracle(oracleLines);

    const jsOutputs = pairs.map((p) => {
      const a = BigInt(p.a);
      const b = BigInt(p.b);
      return `${a / b},${a % b}`;
    });

    expect(jsOutputs).toEqual(leanOutputs);
  });

  it("Felsen.Array.at_ matches V8 Array.prototype.at across 200 random arrays & signed indices", () => {
    const elemSchema = Schema.Literals([-5, 0, 3, 42]);
    const idxSchema = Schema.Literals([-6, -3, -2, -1, 0, 1, 2, 5]);
    const caseSchema = Schema.Struct({ xs: Schema.Array(elemSchema), idx: idxSchema });
    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(caseSchema);
    const cases = Effect.runSync(
      // @effect-diagnostics-next-line unstableApiUsage:off
      Arbitrary.sampleEffect(arb, 200),
    );

    const oracleLines = cases.map((c) => `at|${c.xs.join(",")}|${c.idx}`);
    const leanOutputs = runTsOracle(oracleLines);

    const jsOutputs = cases.map((c) => {
      const v = c.xs.at(c.idx);
      return v === undefined ? "none" : `some:${v}`;
    });

    expect(jsOutputs).toEqual(leanOutputs);
  });

  it("Felsen.Array.slice matches V8 Array.prototype.slice across 200 random arrays & signed bounds", () => {
    const elemSchema = Schema.Literals([1, 2, 3, 4, 5]);
    const boundSchema = Schema.Literals([-6, -3, -1, 0, 1, 2, 4, 8]);
    const caseSchema = Schema.Struct({
      xs: Schema.Array(elemSchema),
      start: boundSchema,
      end: boundSchema,
    });
    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(caseSchema);
    const cases = Effect.runSync(
      // @effect-diagnostics-next-line unstableApiUsage:off
      Arbitrary.sampleEffect(arb, 200),
    );

    const oracleLines = cases.map((c) => `slice|${c.xs.join(",")}|${c.start}|${c.end}`);
    const leanOutputs = runTsOracle(oracleLines);

    const jsOutputs = cases.map((c) => c.xs.slice(c.start, c.end).join(","));

    expect(jsOutputs).toEqual(leanOutputs);
  });

  it("Felsen.Record set/get/remove matches V8 Map across 100 random traces", () => {
    const keySchema = Schema.Literals(["a", "b", "c"]);
    const valSchema = Schema.Literals([-1, 0, 10, 99]);
    const opSchema = Schema.Union([
      Schema.Struct({ tag: Schema.Literal("set"), k: keySchema, v: valSchema }),
      Schema.Struct({ tag: Schema.Literal("del"), k: keySchema }),
      Schema.Struct({ tag: Schema.Literal("get"), k: keySchema }),
    ]);
    // @effect-diagnostics-next-line unstableApiUsage:off
    const arb = Arbitrary.schema(Schema.Array(opSchema));
    const traces = Effect.runSync(
      // @effect-diagnostics-next-line unstableApiUsage:off
      Arbitrary.sampleEffect(arb, 100),
    );

    const oracleLines = traces.map(
      (ops) =>
        `record|${ops.map((o) => (o.tag === "set" ? `set:${o.k}:${o.v}` : `${o.tag}:${o.k}`)).join(",")}`,
    );
    const leanOutputs = runTsOracle(oracleLines);

    const jsOutputs = traces.map((ops) => {
      const m = new Map<string, number>();
      const outs: Array<string> = [];
      for (const op of ops) {
        if (op.tag === "set") m.set(op.k, op.v);
        else if (op.tag === "del") m.delete(op.k);
        else {
          const v = m.get(op.k);
          outs.push(v === undefined ? "none" : `some:${v}`);
        }
      }
      return outs.join(",");
    });

    expect(jsOutputs).toEqual(leanOutputs);
  });

  it("verifyDifferential helper verifies 300 signed divmod traces in 1 call", () => {
    const res = verifyDifferential({
      oracleBin: ORACLE_BIN,
      inputSchema: Schema.Struct({
        a: Schema.Literals([-99, -7, -1, 0, 1, 7, 99]),
        b: Schema.Literals([-5, -2, -1, 1, 2, 5]),
      }),
      encodeInput: ({ a, b }) => `divmod|${a}|${b}`,
      runTs: ({ a, b }) => `${BigInt(a) / BigInt(b)},${BigInt(a) % BigInt(b)}`,
      count: 300,
      seed: 123,
      stdoutPrefix: "out:",
    });
    expect(res).toEqual({ ok: true, tested: 300 });
  });
});
