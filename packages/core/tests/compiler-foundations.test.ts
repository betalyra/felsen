import path from "node:path";
import { Effect } from "effect";
import ts from "typescript";
import { describe, expect, it } from "vitest";
import { formatLakeRequiresToml } from "../src/features.js";
import { lintSourceFile } from "../src/subset-linter.js";
import { emitLeanModule, emitLeanModuleEffect } from "../src/ts2lean.js";

function createVirtualProgram(sourceText: string): {
  program: ts.Program;
  sf: ts.SourceFile;
} {
  const filePath = path.resolve("/virtual/sample.ts");
  const options: ts.CompilerOptions = {
    target: ts.ScriptTarget.ES2023,
    module: ts.ModuleKind.NodeNext,
    moduleResolution: ts.ModuleResolutionKind.NodeNext,
    strict: true,
    noEmit: true,
  };
  const host = ts.createCompilerHost(options);
  const origGetSourceFile = host.getSourceFile.bind(host);
  host.getSourceFile = (name, lang) => {
    if (path.resolve(name) === filePath) {
      return ts.createSourceFile(filePath, sourceText, lang, true);
    }
    return origGetSourceFile(name, lang);
  };
  const program = ts.createProgram([filePath], options, host);
  const sf = program.getSourceFile(filePath)!;
  return { program, sf };
}

describe("compiler foundations: aliasing soundness, Tarjan SCC ordering & transitive extraction", () => {
  it("rejects mutable collection aliasing (`const b = a; b.push(1)`) as unsound", () => {
    const { program, sf } = createVirtualProgram(`
      export function aliasedPush(x: bigint): Array<bigint> {
        const a: Array<bigint> = [];
        const b = a;
        b.push(x);
        return a;
      }
    `);

    const err = Effect.runSync(
      Effect.flip(emitLeanModuleEffect(sf, program.getTypeChecker(), "Generated.Aliased")),
    );
    expect(err._tag).toBe("UnsupportedSyntaxError");
    expect(err.construct).toContain("aliasing");
  });

  it("rejects nested closure capturing a mutated local variable", () => {
    const { program, sf } = createVirtualProgram(`
      export function capturedMut(xs: ReadonlyArray<bigint>): Array<bigint> {
        let bonus = 0n;
        const f = (n: bigint): bigint => n + bonus;
        bonus = 1n;
        return xs.map(f);
      }
    `);

    const err = Effect.runSync(
      Effect.flip(emitLeanModuleEffect(sf, program.getTypeChecker(), "Generated.Capture")),
    );
    expect(err._tag).toBe("UnsupportedSyntaxError");
    expect(err.construct).toContain("captured by a nested closure");
  });

  it("topologically reorders helper functions declared below their callers via Tarjan SCC", () => {
    const { program, sf } = createVirtualProgram(`
      export function doublePlusOne(x: bigint): bigint {
        return addOne(doubleVal(x));
      }

      export function addOne(n: bigint): bigint {
        return n + 1n;
      }

      export function doubleVal(n: bigint): bigint {
        return n * 2n;
      }
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.Topo");
    const idxAddOne = out.indexOf("def addOne");
    const idxDoubleVal = out.indexOf("def doubleVal");
    const idxCaller = out.indexOf("def doublePlusOne");
    expect(idxAddOne).toBeGreaterThan(-1);
    expect(idxDoubleVal).toBeGreaterThan(-1);
    expect(idxCaller).toBeGreaterThan(idxAddOne);
    expect(idxCaller).toBeGreaterThan(idxDoubleVal);
  });

  it("detects mutually recursive functions as an SCC and wraps them in Lean `mutual ... end`", () => {
    const { program, sf } = createVirtualProgram(`
      export function isEven(n: bigint): boolean {
        if (n <= 0n) {
          return true;
        }
        return isOdd(n - 1n);
      }

      export function isOdd(n: bigint): boolean {
        if (n <= 0n) {
          return false;
        }
        return isEven(n - 1n);
      }
    `);

    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.Mutual");
    expect(out).toContain("mutual\n\ndef isEven");
    expect(out).toContain("def isOdd");
    expect(out).toContain("termination_by n.toNat");
    expect(out).toContain("\nend\n");
  });

  it("transitively discovers dependencies from a single root symbol in real effect@4.2.2/src/Cause.ts", () => {
    const causePath = path.resolve(
      process.cwd(),
      "node_modules/.pnpm/effect@4.2.2/node_modules/effect/src/Cause.ts",
    );
    const program = ts.createProgram([causePath], {
      target: ts.ScriptTarget.ES2023,
      module: ts.ModuleKind.NodeNext,
      moduleResolution: ts.ModuleResolutionKind.NodeNext,
      strict: true,
      skipLibCheck: true,
      noEmit: true,
    });
    const sf = program.getSourceFile(causePath)!;
    // Request ONLY `hasFails` — Tarjan SCC + followReexports must automatically pull in
    // `Reason`, `Cause`, and `isFailReason` in exact dependency order!
    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.TransitiveCause", {
      symbols: new Set(["hasFails"]),
      followReexports: true,
    });

    const idxReason = out.indexOf("inductive Reason");
    const idxCause = out.indexOf("structure Cause");
    const idxGuard = out.indexOf("def isFailReason");
    const idxHasFails = out.indexOf("def hasFails");
    expect(idxReason).toBeGreaterThan(-1);
    expect(idxCause).toBeGreaterThan(idxReason);
    expect(idxGuard).toBeGreaterThan(idxCause);
    expect(idxHasFails).toBeGreaterThan(idxGuard);
  });

  it("gates JS number & FloatLib emission behind opt-in features: ['float']", () => {
    const { program, sf } = createVirtualProgram(`
export function addScaled(a: number, b: number): number {
  return a + b * 0.5;
}
`);
    const checker = program.getTypeChecker();

    // Default (no features): JS `number` is rejected by the linter
    const defaultDiags: Array<{ rule: string }> = [];
    lintSourceFile(sf, checker, "/virtual", defaultDiags, { dialect: "vanilla" });
    expect(defaultDiags.some((d) => d.rule === "no-number-type")).toBe(true);

    // With `features: ["float"]`: linter allows `number` & literals, emitter imports FloatLib
    const floatDiags: Array<{ rule: string }> = [];
    lintSourceFile(sf, checker, "/virtual", floatDiags, {
      dialect: "vanilla",
      features: ["float"],
    });
    expect(floatDiags).toHaveLength(0);

    const out = emitLeanModule(sf, checker, "Generated.FloatMath", {
      preludeModule: "TsLean.Prelude",
      preludeNamespace: "TsLean",
      features: ["float"],
    });
    expect(out).toContain("import TsLeanFloat.Prelude");
    expect(out).toContain(
      "def addScaled (a : FloatLib.Floats.Binary64) (b : FloatLib.Floats.Binary64) : FloatLib.Floats.Binary64 :=",
    );
    expect(formatLakeRequiresToml(["float"])).toContain('name = "floatlib"');
  });
});
