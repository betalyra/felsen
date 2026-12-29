import fs from "node:fs";
import { createRequire } from "node:module";
import os from "node:os";
import path from "node:path";
import { Effect, Schema } from "effect";
import ts from "typescript";
import { describe, expect, it } from "vitest";
import {
  FELSEN_CONFIG_FILENAME,
  loadFelsenConfig,
  registerProofRootInLakefile,
  renderInitLakefileToml,
} from "../src/config.js";
import {
  findCounterexample,
  formatCounterexampleDiagnostic,
  parseLeanProofFailure,
} from "../src/counterexample.js";
import { formatLakeRequiresToml } from "../src/features.js";
import { scanLeanFileForForbiddenTokens } from "../src/proof-checker.js";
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
    const req = createRequire(import.meta.url);
    const effectDir = path.dirname(req.resolve("effect/package.json"));
    const causePath = path.join(effectDir, "src", "Cause.ts");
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
      preludeModule: "Felsen.Prelude",
      preludeNamespace: "Felsen",
      features: ["float"],
    });
    expect(out).toContain("import FelsenFloat.Prelude");
    expect(out).toContain(
      "def addScaled (a : FloatLib.Floats.Binary64) (b : FloatLib.Floats.Binary64) : FloatLib.Floats.Binary64 :=",
    );
    expect(formatLakeRequiresToml(["float"])).toContain('name = "floatlib"');
  });

  it("lowers everyday Vanilla TS: template literals, string/bigint switch, array HOFs, and float division", () => {
    const { program, sf } = createVirtualProgram(`
export function describeScore(name: string, score: bigint): string {
  return \`\${name}: \${score} pts\`;
}

export function tierLabel(tier: string): bigint {
  switch (tier) {
    case "gold":
      return 3n;
    case "silver":
      return 2n;
    default:
      return 1n;
  }
}

export function arrayOps(xs: ReadonlyArray<bigint>, ys: ReadonlyArray<bigint>): ReadonlyArray<bigint> {
  const found = xs.find((x) => x > 0n);
  const hasZero = xs.includes(0n);
  const doubled = xs.flatMap((x) => [x, x]);
  return hasZero && found !== undefined ? doubled.concat(ys).reverse() : ys;
}

export function half(x: number): number {
  return x / 2;
}
`);
    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.VanillaPlus", {
      preludeModule: "Felsen.Prelude",
      preludeNamespace: "Felsen",
      features: ["float"],
    });
    expect(out).toContain('(name ++ ": " ++ (toString score) ++ " pts")');
    expect(out).toContain('match tier with\n  | "gold" =>');
    expect(out).toContain(".find?");
    expect(out).toContain(".contains");
    expect(out).toContain(".flatMap");
    expect(out).toContain("++ ys).reverse");
    expect(out).toContain("(x / (2 : FloatLib.Floats.Binary64))");
  });

  it("parses Lean proof failures and formats shrunk TypeScript counterexamples", () => {
    const leanErr = [
      "src/verified/PricingProofs.lean:42:4: error: omega could not prove the goal:",
      "a b : Int",
      "⊢ a + b = a",
    ].join("\n");
    const parsed = parseLeanProofFailure(leanErr);
    expect(parsed).toHaveLength(1);
    expect(parsed[0]!.line).toBe(42);
    expect(parsed[0]!.goal).toBe("a + b = a");

    const ce = findCounterexample(
      Schema.Struct({ a: Schema.Int, b: Schema.Int }),
      ({ a, b }) => a + b === a,
      { count: 100, seed: 7 },
    );
    expect(ce.found).toBe(true);
    const report = formatCounterexampleDiagnostic("add_preserves_left", ce);
    expect(report).toContain("Counterexample found for `add_preserves_left`");
    expect(report).toContain("minimal input");
  });

  it("lowers String methods and Map/Set size & delete operations", () => {
    const { program, sf } = createVirtualProgram(`
export function normalizeTag(s: string): boolean {
  const clean = s.trim().toLowerCase();
  const parts = clean.split(":");
  return clean.startsWith("ts") && clean.endsWith("lean") && clean.includes(":") && parts.length > 1;
}

export function mapStats(m: ReadonlyMap<string, bigint>, s: ReadonlySet<string>): bigint {
  return m.size + s.size;
}
`);
    const out = emitLeanModule(sf, program.getTypeChecker(), "Generated.StdlibOps", {
      preludeModule: "Felsen.Prelude",
      preludeNamespace: "Felsen",
    });
    expect(out).toContain(".trimAscii.toString");
    expect(out).toContain(".toLower");
    expect(out).toContain('.splitOn ":"');
    expect(out).toContain('.startsWith "ts"');
    expect(out).toContain('.endsWith "lean"');
    expect(out).toContain("(Int.ofNat m.size)");
    expect(out).toContain("(Int.ofNat s.size)");
  });

  it("loads felsen.config.json and renders init lakefile.toml for vanilla, float, and effect", () => {
    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "felsen-cfg-"));
    try {
      fs.writeFileSync(
        path.join(tmpDir, FELSEN_CONFIG_FILENAME),
        JSON.stringify({ dialect: "vanilla", features: ["float"], verifiedDir: "src/verified" }),
        "utf8",
      );
      const loaded = loadFelsenConfig(tmpDir);
      expect(loaded?.dialect).toBe("vanilla");
      expect(loaded?.features).toEqual(["float"]);
      expect(loaded?.verifiedDir).toBe("src/verified");

      const floatLake = renderInitLakefileToml({
        projectName: "MyApp",
        dialect: "vanilla",
        features: ["float"],
      });
      expect(floatLake).toContain('name = "FelsenFloat"');

      const effectLake = renderInitLakefileToml({
        projectName: "MyEffectApp",
        dialect: "effect",
        features: [],
      });
      expect(effectLake).toContain('name = "FelsenEffect"');
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  });

  it("supports opt-in --feature imperative, Record<K, V>, String.replace, and Effect Schema refinements", () => {
    const { program, sf } = createVirtualProgram(`
export function sumPositives(xs: ReadonlyArray<bigint>): bigint {
  let acc = 0n;
  for (const x of xs) {
    if (x > 0n) {
      acc += x;
    }
  }
  return acc;
}

export function lookupCount(table: Record<string, bigint>, key: string): bigint {
  const clean = key.replace("-", "_");
  return table.get(clean) ?? 0n;
}
`);
    const checker = program.getTypeChecker();

    // Default linter forbids loops & let mutation
    const strictDiags: Array<{ rule: string }> = [];
    lintSourceFile(sf, checker, "/virtual", strictDiags, { dialect: "vanilla" });
    expect(strictDiags.some((d) => d.rule === "no-loops")).toBe(true);
    expect(strictDiags.some((d) => d.rule === "no-mutation")).toBe(true);

    // With `features: ["imperative"]`, bounded for...of + let mutation pass lint & lower to Id.run do
    const impDiags: Array<{ rule: string }> = [];
    lintSourceFile(sf, checker, "/virtual", impDiags, {
      dialect: "vanilla",
      features: ["imperative"],
    });
    expect(impDiags).toHaveLength(0);

    const out = emitLeanModule(sf, checker, "Generated.ImperativeTest", {
      preludeModule: "Felsen.Prelude",
      preludeNamespace: "Felsen",
      features: ["imperative"],
    });
    expect(out).toContain("Id.run do");
    expect(out).toContain("Std.ExtHashMap String Int");
    expect(out).toContain('.replace "-" "_"');

    // Effect Schema built-in check refinements -> Lean Prop boundary preconditions
    const { program: schemaProg, sf: schemaSf } = createVirtualProgram(`
declare const Schema: any;
export const PositivePercent = Schema.BigInt.pipe(
  Schema.check(Schema.isGreaterThan(0n), Schema.isLessThanOrEqualTo(100n))
);
export const NonEmptyLabel = Schema.String.pipe(
  Schema.check(Schema.isNonEmpty())
);
`);
    const schemaOut = emitLeanModule(schemaSf, schemaProg.getTypeChecker(), "Generated.SchemaRefinements");
    expect(schemaOut).toContain("def PositivePercentValid (x : Int) : Prop :=");
    expect(schemaOut).toContain("(x > 0) ∧ (x ≤ 100)");
    expect(schemaOut).toContain("def NonEmptyLabelValid (x : String) : Prop :=");
    expect(schemaOut).toContain("(x.length > 0)");
  });

  it("blocks native_decide / @[implemented_by] / nested-comment escapes and auto-registers lakefile roots", () => {
    const scan = scanLeanFileForForbiddenTokens(
      "Bad.lean",
      [
        "/- outer /- nested sorry -/ still comment sorry -/",
        "theorem t1 : 1 = 1 := by native_decide",
        "@[implemented_by foo] def bar : Int := 0",
      ].join("\n"),
    );
    expect(scan.violations.some((v) => v.reason.includes("native_decide"))).toBe(true);
    expect(scan.violations.some((v) => v.reason.includes("implemented_by"))).toBe(true);
    expect(scan.violations.some((v) => v.reason.includes("sorry"))).toBe(false);

    const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "felsen-roots-"));
    try {
      const lakePath = path.join(tmpDir, "lakefile.toml");
      fs.writeFileSync(
        lakePath,
        renderInitLakefileToml({ projectName: "Demo", dialect: "effect", features: [] }),
        "utf8",
      );
      expect(registerProofRootInLakefile(lakePath, "BillingProofs")).toBe(true);
      expect(registerProofRootInLakefile(lakePath, "BillingProofs")).toBe(false);
      const text = fs.readFileSync(lakePath, "utf8");
      expect(text).toContain('name = "Felsen"');
      expect(text).toContain('name = "FelsenEffect"');
      expect(text).toContain('roots = ["ExampleProofs", "BillingProofs"]');
    } finally {
      fs.rmSync(tmpDir, { recursive: true, force: true });
    }
  });
});
