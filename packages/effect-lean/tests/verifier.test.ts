import path from "node:path";
import { Effect } from "effect";
import ts from "typescript";
import { describe, expect, it } from "vitest";
import { lintSourceFile, lintSourceFileEffect } from "../src/subset-linter.js";
import { emitLeanModule, emitLeanModuleEffect } from "../src/ts2lean.js";

function createVirtualProgram(code: string) {
  const verifiedDir = path.resolve("/virtual/src/verified");
  const fileName = path.join(verifiedDir, "sample.ts");

  const host = ts.createCompilerHost({
    target: ts.ScriptTarget.ES2023,
    module: ts.ModuleKind.NodeNext,
    strict: true,
    noLib: true,
  });

  const origGetSourceFile = host.getSourceFile.bind(host);
  host.getSourceFile = (name, langVersion) => {
    if (path.resolve(name) === fileName) {
      return ts.createSourceFile(name, code, langVersion, true);
    }
    return origGetSourceFile(name, langVersion);
  };
  host.fileExists = (name) => path.resolve(name) === fileName;

  const program = ts.createProgram([fileName], { strict: true, noLib: true }, host);
  const sf = program.getSourceFile(fileName)!;
  return { verifiedDir, program, sf };
}

function lintSnippet(code: string): ReadonlyArray<{ rule: string; message: string }> {
  const { verifiedDir, program, sf } = createVirtualProgram(code);
  const diagnostics: Array<{ file: string; line: number; column: number; rule: string; message: string }> = [];
  lintSourceFile(sf, program.getTypeChecker(), verifiedDir, diagnostics);
  return diagnostics.map((d) => ({ rule: d.rule, message: d.message }));
}

describe("subset-linter", () => {
  it("accepts clean verifiable Effect-TS code", () => {
    const violations = lintSnippet(`
      import { Effect } from "effect";
      export type Counter = { readonly value: bigint };
      export function addOne(c: Counter): bigint {
        return c.value + 1n;
      }
    `);
    expect(violations).toEqual([]);
  });

  it("rejects any and unknown", () => {
    const violations = lintSnippet(`
      export function f(x: any): unknown {
        return x;
      }
    `);
    expect(violations.map((v) => v.rule)).toContain("no-any-or-unknown");
  });

  it("rejects type assertions (`as` and `!`)", () => {
    const violations = lintSnippet(`
      export function f(x: string): string {
        const y = x as string;
        return y!;
      }
    `);
    expect(violations.filter((v) => v.rule === "no-type-assertion").length).toBe(2);
  });

  it("rejects throw and try/catch", () => {
    const violations = lintSnippet(`
      export function f(x: bigint): bigint {
        try {
          if (x < 0n) { throw x; }
          return x;
        } catch (e) {
          return 0n;
        }
      }
    `);
    expect(violations.filter((v) => v.rule === "no-throw-or-try").length).toBe(2);
  });

  it("rejects mutation (`let`, assignment, `++`)", () => {
    const violations = lintSnippet(`
      export function f(x: bigint): bigint {
        let acc = x;
        acc = acc + 1n;
        acc++;
        return acc;
      }
    `);
    expect(violations.filter((v) => v.rule === "no-mutation").length).toBeGreaterThanOrEqual(3);
  });

  it("rejects classes, loops, and async/await", () => {
    const violations = lintSnippet(`
      export class Bad {}
      export async function f(xs: ReadonlyArray<bigint>): Promise<bigint> {
        for (const x of xs) {
          await x;
        }
        return 0n;
      }
    `);
    const rules = new Set(violations.map((v) => v.rule));
    expect(rules.has("no-class")).toBe(true);
    expect(rules.has("no-loops")).toBe(true);
    expect(rules.has("no-async-await")).toBe(true);
  });

  it("rejects JS number type and numeric literals", () => {
    const violations = lintSnippet(`
      export function f(x: number): number {
        return x + 1;
      }
    `);
    expect(violations.filter((v) => v.rule === "no-number-type").length).toBe(3);
  });

  it("rejects null, undefined, and non-readonly properties", () => {
    const violations = lintSnippet(`
      export type Bad = { value: bigint };
      export function f(): null {
        return null;
      }
    `);
    const rules = new Set(violations.map((v) => v.rule));
    expect(rules.has("readonly-properties")).toBe(true);
    expect(rules.has("no-null-or-undefined")).toBe(true);
  });

  it("rejects non-allowlisted imports and missing return types", () => {
    const violations = lintSnippet(`
      import fs from "node:fs";
      export function f(x: bigint) {
        return x;
      }
    `);
    const rules = new Set(violations.map((v) => v.rule));
    expect(rules.has("allowlisted-imports")).toBe(true);
    expect(rules.has("explicit-return-type")).toBe(true);
  });
});

describe("ts2lean emitter", () => {
  it("emits deterministic Lean 4 code for structs, unions, and pure functions", () => {
    const { program, sf } = createVirtualProgram(`
      export type State =
        | { readonly _tag: "Idle" }
        | { readonly _tag: "Active"; readonly count: bigint };

      export function getCount(s: State): bigint {
        switch (s._tag) {
          case "Active":
            return s.count;
          default:
            return 0n;
        }
      }
    `);

    const checker = program.getTypeChecker();
    const out1 = emitLeanModule(sf, checker, "Generated.Sample");
    const out2 = emitLeanModule(sf, checker, "Generated.Sample");
    expect(out1).toBe(out2);
    expect(out1).toContain("import EffectLean.Prelude");
    expect(out1).toContain("inductive State where");
    expect(out1).toContain("| Active (count : Int)");
    expect(out1).toContain("def getCount (s : State) : Int :=");
  });

  it("lowers multi-service R1 | R2 and .pipe(Effect.catchTag, Effect.map)", () => {
    const { program, sf } = createVirtualProgram(`
      import { Context, Effect } from "effect";

      export type Err =
        | { readonly _tag: "NotFound"; readonly id: string }
        | { readonly _tag: "Denied" };

      export interface RepoService {
        readonly load: (id: string) => Effect.Effect<bigint, Err>;
      }
      export interface AuditService {
        readonly record: (msg: string) => Effect.Effect<void, Err>;
      }

      export const Repo = Context.Service<RepoService>("Repo");
      export const Audit = Context.Service<AuditService>("Audit");

      export const loadWithFallback = Effect.fnUntraced(function* (
        id: string,
      ): Effect.fn.Return<bigint, Err, RepoService | AuditService> {
        const repo = yield* Repo;
        const audit = yield* Audit;
        yield* audit.record(id);
        return yield* repo.load(id).pipe(
          Effect.catchTag("NotFound", () => Effect.succeed(0n)),
          Effect.map((n) => n + 1n),
        );
      });
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.Multi");
    expect(out).toContain("EffectM (RepoService × AuditService) Err Int");
    expect(out).toContain("let repo := env.1");
    expect(out).toContain("let audit := env.2");
    expect(out).toContain("| Except.error (.NotFound _");
    expect(out).toContain("Except.ok ((n + (1 : Int)))");
  });

  it("lowers Option and ReadonlyArray combinators (every, some, filter, map, reduce)", () => {
    const { program, sf } = createVirtualProgram(`
      import { Option } from "effect";

      export function sumPositive(xs: ReadonlyArray<bigint>): bigint {
        return xs
          .filter((x) => x > 0n)
          .map((x) => x * 2n)
          .reduce((acc, x) => acc + x, 0n);
      }

      export function allNonNeg(xs: ReadonlyArray<bigint>): boolean {
        return xs.every((x) => x >= 0n);
      }

      export function unwrapOrZero(opt: Option.Option<bigint>): bigint {
        return Option.match(opt, {
          onNone: () => 0n,
          onSome: (v) => v,
        });
      }
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.Collections");
    expect(out).toContain(".filter (fun x => (x > (0 : Int)))");
    expect(out).toContain(".map (fun x => (x * (2 : Int)))");
    expect(out).toContain(".foldl (fun acc x => (acc + x)) (0 : Int)");
    expect(out).toContain(".all (fun x => (x >= (0 : Int)))");
    expect(out).toContain("| Option.none => (0 : Int)");
    expect(out).toContain("| Option.some v => v");
  });

  it("lowers Effect.Schema refinements to Lean Prop boundary preconditions", () => {
    const { program, sf } = createVirtualProgram(`
      import { Schema } from "effect";

      export const PositiveAmountSchema = Schema.BigInt.pipe(
        Schema.check(Schema.makeFilter((n) => n > 0n)),
      );

      export const RangeSchema = Schema.Struct({
        min: Schema.BigInt,
        max: Schema.BigInt,
      }).pipe(
        Schema.check(Schema.makeFilter((r) => r.min >= 0n && r.min <= r.max)),
      );
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.Schemas");
    expect(out).toContain("def PositiveAmountSchemaValid (n : Int) : Prop :=");
    expect(out).toContain("(n > (0 : Int))");
    expect(out).toContain("structure Range where");
    expect(out).toContain("def RangeSchemaValid (r : Range) : Prop :=");
    expect(out).toContain("((r.min ≥ (0 : Int)) ∧ (r.min ≤ r.max))");
  });

  it("fails with typed UnsupportedSyntaxError and SubsetViolationError via Effect APIs", () => {
    const { verifiedDir, program, sf } = createVirtualProgram(`
      export function bad(x: number): number {
        return x % 2;
      }
    `);

    const lintErr = Effect.runSync(
      Effect.flip(lintSourceFileEffect(sf, program.getTypeChecker(), verifiedDir)),
    );
    expect(lintErr._tag).toBe("SubsetViolationError");
    expect(lintErr.diagnostics.length).toBeGreaterThan(0);

    const emitErr = Effect.runSync(
      Effect.flip(emitLeanModuleEffect(sf, program.getTypeChecker(), "Generated.Bad")),
    );
    expect(emitErr._tag).toBe("UnsupportedSyntaxError");
    expect(emitErr.line).toBeGreaterThan(0);
  });
});
