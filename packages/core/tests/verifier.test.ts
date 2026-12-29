import path from "node:path";
import { Effect } from "effect";
import ts from "typescript";
import { describe, expect, it } from "vitest";
import { lintSourceFile, lintSourceFileEffect } from "../src/subset-linter.js";
import {
  checkGeneratedBlockTamper,
  computeTheoremCoverage,
  parseAxiomCheckOutput,
  scanLeanFileForForbiddenTokens,
} from "../src/proof-checker.js";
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
      export function bad(x: number): boolean {
        return x instanceof Object;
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

    const { program: divProg, sf: divSf } = createVirtualProgram(`
      export function divMod(a: bigint, b: bigint): bigint {
        return a / b + (a % b);
      }
    `);
    const divOut = emitLeanModule(divSf, divProg.getTypeChecker(), "Generated.DivMod");
    expect(divOut).toContain("(Int.tdiv a b)");
    expect(divOut).toContain("(Int.tmod a b)");
  });

  it("lowers Effect.ensuring and Effect.onError in .pipe(...) to EffectRuntime", () => {
    const { program, sf } = createVirtualProgram(`
      import { Effect } from "effect";

      export function withCleanup(
        body: Effect.Effect<bigint, string>,
        cleanup: Effect.Effect<void, never>,
      ): Effect.Effect<bigint, string> {
        return body.pipe(
          Effect.onError(() => cleanup),
          Effect.ensuring(cleanup),
        );
      }
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.Cleanup");
    expect(out).toContain("EffectRuntime.onError");
    expect(out).toContain("EffectRuntime.ensuring");
  });

  it("lowers Effect Match.value / Match.tag / Match.exhaustive and cross-file imports", () => {
    const { program, sf } = createVirtualProgram(`
      import { Match } from "effect";
      import { type Status } from "./payment.js";

      export type Shape =
        | { readonly _tag: "Circle"; readonly radius: bigint }
        | { readonly _tag: "Point" };

      export function radiusOrZero(s: Shape): bigint {
        return Match.value(s).pipe(
          Match.tag("Circle", (c) => c.radius),
          Match.tag("Point", () => 0n),
          Match.exhaustive,
        );
      }
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.Shapes");
    expect(out).toContain("import Generated.Payment");
    expect(out).toContain("open Generated.Payment");
    expect(out).toContain("| .Circle c_radius =>");
    expect(out).toContain("| .Point =>");
  });

  it("enforces switch-exhaustive on discriminated unions without default", () => {
    const violations = lintSnippet(`
      export type Color =
        | { readonly _tag: "Red" }
        | { readonly _tag: "Green" }
        | { readonly _tag: "Blue" };

      export function isRed(c: Color): boolean {
        switch (c._tag) {
          case "Red":
            return true;
          case "Green":
            return false;
        }
        return false;
      }
    `);
    expect(violations.map((v) => v.rule)).toContain("switch-exhaustive");
  });

  it("proof-checker detects sorry, admit, custom axioms, and non-standard kernel axioms", () => {
    const scan = scanLeanFileForForbiddenTokens(
      "Bad.lean",
      `
      -- comment mentioning sorry is allowed
      axiom cheat : False
      theorem t1 : True := by sorry
      theorem t2 : True := trivial
      `,
    );
    expect(scan.theorems).toEqual(["t1", "t2"]);
    expect(scan.violations.length).toBe(2);

    const badAxioms = parseAxiomCheckOutput(
      `'Good.t' depends on axioms: [propext, Classical.choice, Quot.sound]\n` +
        `'Bad.t' depends on axioms: [propext, sorryAx, cheat]\n`,
    );
    expect(badAxioms).toEqual([{ theoremName: "Bad.t", forbiddenAxioms: ["sorryAx", "cheat"] }]);
  });

  it("lowers object spread updates, tuples, destructuring, and Effect.forEach / Effect.all", () => {
    const { program, sf } = createVirtualProgram(`
      import { Effect } from "effect";

      export interface Box {
        readonly x: bigint;
        readonly label: string;
      }

      export function bumpBox(b: Box): Box {
        const { x } = b;
        return { ...b, x: x + 1n };
      }

      export function swapPair(p: readonly [bigint, string]): readonly [string, bigint] {
        const [n, s] = p;
        return [s, n];
      }

      export function mapAndPair(
        xs: ReadonlyArray<bigint>,
        b: Effect.Effect<string, string>,
      ): Effect.Effect<readonly [ReadonlyArray<bigint>, string], string> {
        return Effect.all([Effect.forEach(xs, (n) => Effect.succeed(n + 1n)), b]);
      }
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.ModernTs");
    expect(out).toContain("{ b with x := (x + (1 : Int)) }");
    expect(out).toContain("def swapPair (p : (Int × String)) : (String × Int) :=");
    expect(out).toContain("let (n, s) := p");
    expect(out).toContain("(s, n)");
    expect(out).toContain("(xs.mapM (fun n => Except.ok ((n + (1 : Int)))))");
    expect(out).toContain("pure (__t0, __t1)");
  });

  it("detects tampered generated blocks and computes theorem coverage", () => {
    const proof = [
      `import TsLean.Prelude`,
      `/- BEGIN GENERATED: foo.ts -/`,
      `namespace Generated.Foo`,
      `def add (a b : Int) : Int := a + b`,
      `end Generated.Foo`,
      `/- END GENERATED: foo.ts -/`,
      `theorem add_comm (a b : Int) : add a b = add b a := by omega`,
    ].join("\n");

    const ok = checkGeneratedBlockTamper(
      "FooProofs.lean",
      proof,
      "foo.ts",
      "namespace Generated.Foo\ndef add (a b : Int) : Int := a + b\nend Generated.Foo",
    );
    expect(ok).toBeUndefined();

    const tampered = checkGeneratedBlockTamper(
      "FooProofs.lean",
      proof,
      "foo.ts",
      "namespace Generated.Foo\ndef add (a b : Int) : Int := a - b\nend Generated.Foo",
    );
    expect(tampered).toBeDefined();
    expect(tampered?.reason).toContain("stale or hand-tampered");

    const cov = computeTheoremCoverage(["add", "unusedHelper"], proof);
    expect(cov.covered).toEqual(["add"]);
    expect(cov.uncovered).toEqual(["unusedHelper"]);
  });

  it("lowers imperative Array.push, indexed for/while loops, break, i++, and Map into total Id.run do", () => {
    const { program, sf } = createVirtualProgram(`
      export function takePositive(xs: ReadonlyArray<bigint>): Array<bigint> {
        const out: Array<bigint> = [];
        for (let i = 0; i < xs.length; i++) {
          if (xs[i] <= 0n) {
            break;
          }
          out.push(xs[i]);
        }
        return out;
      }

      export function buildMap(xs: ReadonlyArray<string>): boolean {
        const seen = new Map<string, boolean>();
        for (const k of xs) {
          seen.set(k, true);
        }
        return seen.has("ok");
      }
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.Imperative");
    expect(out).toContain("Id.run do");
    expect(out).toContain("let mut out := []");
    expect(out).toContain("in xs.zipIdx do");
    expect(out).toContain("out := out ++ [__elem_xs_i]");
    expect(out).toContain("break");
    expect(out).toContain("let mut seen := []");
    expect(out).toContain("seen := (k, true) :: seen.filter (fun p => p.1 != k)");
    expect(out).toContain("(seen.any (fun p => p.1 == \"ok\"))");
  });

  it("lowers stateful ES6 classes into Lean structures and pure state-transition functions", () => {
    const { program, sf } = createVirtualProgram(`
      export class Counter {
        count: bigint;
        constructor(initial: bigint) {
          this.count = initial;
        }
        get(): bigint {
          return this.count;
        }
        add(delta: bigint): bigint {
          this.count = this.count + delta;
          return this.count;
        }
        reset(): void {
          this.count = 0n;
        }
      }
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.Counter");
    expect(out).toContain("structure Counter where");
    expect(out).toContain("count : Int");
    expect(out).toContain("def make (initial : Int) : Counter :=");
    expect(out).toContain("def get (self : Counter) : Int :=");
    expect(out).toContain("def add (self : Counter) (delta : Int) : (Int × Counter) :=");
    expect(out).toContain("__self := { __self with count := (__self.count + delta) }");
    expect(out).toContain("return (__self.count, __self)");
    expect(out).toContain("def reset (self : Counter) : Counter :=");
    expect(out).toContain("__self := { __self with count := (0 : Int) }");
    expect(out).toContain("return __self");
  });

  it("lowers T | undefined, optional properties, optional chaining, BitVec32 bitwise ops, and @partial_fixpoint", () => {
    const { program, sf } = createVirtualProgram(`
      export type BitVec32 = bigint;

      export interface Profile {
        readonly name: string;
        readonly nick?: string;
      }

      export function displayNick(p: Profile | undefined): string {
        if (p === undefined) {
          return "anon";
        }
        return p?.name ?? "anon";
      }

      export function maskXor(a: BitVec32, m: BitVec32): BitVec32 {
        return (~(a & m)) ^ (a | m);
      }

      /** @partial_fixpoint */
      export function searchUp(i: bigint): bigint | undefined {
        if (i === 10n) {
          return i;
        }
        return searchUp(i + 1n);
      }
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.Modern");
    expect(out).toContain("nick : Option String");
    expect(out).toContain("(p : Option Profile)");
    expect(out).toContain("(p.isNone)");
    expect(out).toContain("((p.map (fun __o => __o.name)).getD \"anon\")");
    expect(out).toContain("def maskXor (a : BitVec 32) (m : BitVec 32) : BitVec 32 :=");
    expect(out).toContain("(((~~~((a &&& m)))) ^^^ ((a ||| m)))");
    expect(out).toContain("def searchUp (i : Int) : Option Int :=");
    expect(out).toContain("partial_fixpoint");
  });
});
