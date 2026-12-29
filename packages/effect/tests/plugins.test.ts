import ts from "typescript";
import { describe, expect, it } from "vitest";
import {
  effectCoreLintPlugin,
  effectCoreLoweringPlugin,
  effectLintPlugin,
  emitLeanModule,
  lintSourceFile,
  type LintDiagnostic,
  withEffectCoreDialect,
  withEffectDialect,
} from "../src/index.js";

function makeProgramFromCode(code: string): { sourceFile: ts.SourceFile; checker: ts.TypeChecker } {
  const fileName = "/virtual/verified/concurrent.ts";
  const host = ts.createCompilerHost({ target: ts.ScriptTarget.ES2023, strict: true, noEmit: true });
  const orig = host.getSourceFile.bind(host);
  host.getSourceFile = (f, lang) =>
    f === fileName ? ts.createSourceFile(f, code, lang, true) : orig(f, lang);
  const program = ts.createProgram([fileName], { target: ts.ScriptTarget.ES2023, strict: true, noEmit: true }, host);
  return { sourceFile: program.getSourceFile(fileName)!, checker: program.getTypeChecker() };
}

describe("@felsen/effect pluggable Core lowering & lint plugins", () => {
  it("allowlists Fiber, Ref, Scope, STM, Stream imports via effectCoreLintPlugin", () => {
    const code = `
      import { Ref, Scope, STM, Stream } from "effect";
      export function noop(x: bigint): bigint {
        return x;
      }
    `;
    const { sourceFile, checker } = makeProgramFromCode(code);
    const defaultDiags: Array<LintDiagnostic> = [];
    lintSourceFile(sourceFile, checker, "/virtual/verified", defaultDiags);
    expect(defaultDiags.some((d) => d.rule === "allowlisted-imports")).toBe(true);

    const pluginDiags: Array<LintDiagnostic> = [];
    lintSourceFile(sourceFile, checker, "/virtual/verified", pluginDiags, {
      plugins: [effectCoreLintPlugin],
    });
    expect(pluginDiags).toEqual([]);
  });

  it("lowers concurrent/scoped/STM/Stream TS calls directly into FelsenEffect.Core ASTs", () => {
    const code = `
      declare const Scope: { addFinalizer(s: string, fin: string): string; close(s: string): string };
      declare const Ref: { get(r: string): bigint; set(r: string, v: bigint): string };
      declare const STM: { readTRef(id: bigint): string; writeTRef(id: bigint, v: bigint): string };
      declare const Stream: { fromIterable(xs: ReadonlyArray<bigint>): string; take(s: string, n: bigint): string; runCollect(s: string): ReadonlyArray<bigint> };
      declare const Effect: { fork(body: bigint): string };

      export function scopeStep(s: string): string {
        return Scope.close(Scope.addFinalizer(s, "cleanup"));
      }
      export function streamTake(xs: ReadonlyArray<bigint>, n: bigint): ReadonlyArray<bigint> {
        return Stream.runCollect(Stream.take(Stream.fromIterable(xs), n));
      }
      export function forkAndRead(r: string): string {
        return Effect.fork(Ref.get(r));
      }
      export function stmStep(id: bigint, v: bigint): string {
        return STM.writeTRef(id, v);
      }
    `;
    const { sourceFile, checker } = makeProgramFromCode(code);
    const lean = emitLeanModule(
      sourceFile,
      checker,
      "Generated.Concurrent",
      withEffectCoreDialect(),
    );

    expect(lean).toContain("import FelsenEffect");
    expect(lean).toContain("FelsenEffect.Core.Scope.addFinalizer");
    expect(lean).toContain("FelsenEffect.Core.Scope.close");
    expect(lean).toContain("FelsenEffect.Core.Stream.fromList");
    expect(lean).toContain("FelsenEffect.Core.Stream.take");
    expect(lean).toContain("FelsenEffect.Core.Stream.runCollect");
    expect(lean).toContain("FelsenEffect.Core.Instr.fork");
    expect(lean).toContain("FelsenEffect.Core.Ref.get");
    expect(lean).toContain("FelsenEffect.Core.STM.writeTRef");
    expect(effectCoreLoweringPlugin.name).toBe("effect-core");
  });

  it("enforces zero Effect imports in vanilla dialect until effectLintPlugin is attached", () => {
    const code = `
      import { Effect } from "effect";
      export function ok(x: bigint): Effect.Effect<bigint> {
        return Effect.succeed(x);
      }
    `;
    const { sourceFile, checker } = makeProgramFromCode(code);
    const vanillaDiags: Array<LintDiagnostic> = [];
    lintSourceFile(sourceFile, checker, "/virtual/verified", vanillaDiags, { dialect: "vanilla" });
    expect(vanillaDiags.some((d) => d.rule === "allowlisted-imports")).toBe(true);

    const effectDiags: Array<LintDiagnostic> = [];
    lintSourceFile(sourceFile, checker, "/virtual/verified", effectDiags, {
      dialect: "vanilla",
      plugins: [effectLintPlugin],
    });
    expect(effectDiags).toEqual([]);
  });

  it("allows and lowers Data.TaggedError classes via @felsen/effect plugins while keeping vanilla dialect strict", () => {
    const code = `
      import { Data } from "effect";

      export class InsufficientFunds extends Data.TaggedError("InsufficientFunds")<{
        readonly requested: bigint;
        readonly available: bigint;
      }> {}
    `;
    const { sourceFile, checker } = makeProgramFromCode(code);

    const vanillaDiags: Array<LintDiagnostic> = [];
    lintSourceFile(sourceFile, checker, "/virtual/verified", vanillaDiags, { dialect: "vanilla" });
    expect(vanillaDiags.some((d) => d.rule === "no-class")).toBe(true);

    const effectDiags: Array<LintDiagnostic> = [];
    lintSourceFile(sourceFile, checker, "/virtual/verified", effectDiags, {
      dialect: "effect",
      plugins: [effectLintPlugin],
    });
    expect(effectDiags).toEqual([]);

    const lean = emitLeanModule(
      sourceFile,
      checker,
      "Generated.Errors",
      withEffectDialect(),
    );
    expect(lean).toContain("structure InsufficientFunds where");
    expect(lean).toContain("requested : Int");
    expect(lean).toContain("available : Int");
  });
});
