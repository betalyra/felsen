#!/usr/bin/env node
import fs from "node:fs";
import path from "node:path";
import process from "node:process";
import {
  checkGeneratedBlockTamper,
  checkProofsIntegrityEffect,
  CliUsageError,
  computeTheoremCoverage,
  DEFAULT_LEAN_TOOLCHAIN,
  type DialectId,
  emitLeanForProgramEffect,
  emitLeanModuleEffect,
  emitLeanNamespaceBlockEffect,
  emitOracleForSourceFileEffect,
  type FeatureId,
  FileSystemError,
  formatLakeRequiresToml,
  getDialectPreset,
  isFeatureId,
  lintVerifiedProgramEffect,
  loadFelsenConfig,
  loadTsProgramEffect,
  type ProofViolation,
  registerProofRootInLakefile,
  renderInitLakefileToml,
  renderStarterExampleFiles,
  resolveDialectEmitOptions,
  resolveFeaturePlugins,
  startWatchMode,
  toPascalCase,
  FELSEN_CONFIG_FILENAME,
  writeFileIfChangedEffect,
} from "@felsen/core";
import {
  effectCoreLintPlugin,
  effectCoreLoweringPlugin,
} from "@felsen/effect";
import { Effect } from "effect";
import ts from "typescript";

type CliDialect = DialectId | "effect-core";

interface CliArgs {
  readonly command: "init" | "lint" | "emit" | "oracle" | "scaffold" | "check-proofs" | "watch";
  readonly dialect: CliDialect;
  readonly features: ReadonlyArray<FeatureId>;
  readonly verifiedDir: string;
  readonly outDir?: string;
  readonly lakeDir: string;
  readonly verifyAxioms: boolean;
  readonly checkTamper: boolean;
  readonly requireCoverage: boolean;
  readonly modulePrefix: string;
  readonly tsconfig: string;
  readonly file?: string;
  readonly out?: string;
  readonly module?: string;
  readonly prelude?: string;
  readonly followReexports: boolean;
  readonly fn?: string;
  readonly importModule?: string;
  readonly namespace?: string;
  readonly symbols?: ReadonlySet<string>;
}

const USAGE =
  "Usage: felsen <init|lint|emit|oracle|scaffold|check-proofs|watch> [--dialect vanilla|effect|effect-core] [--feature float] [--verified-dir src/verified] [--out-dir .felsen/Generated] [--file path.ts --symbols a,b --out out.lean --module Mod.Name] [--fn name --import Mod --namespace Ns]";

function detectDefaultDialect(cwd: string): DialectId {
  const pkgPath = path.join(cwd, "package.json");
  if (fs.existsSync(pkgPath)) {
    try {
      const raw = JSON.parse(fs.readFileSync(pkgPath, "utf8")) as {
        dependencies?: Record<string, string>;
        devDependencies?: Record<string, string>;
        peerDependencies?: Record<string, string>;
      };
      if (
        raw.dependencies?.effect !== undefined ||
        raw.devDependencies?.effect !== undefined ||
        raw.peerDependencies?.effect !== undefined
      ) {
        return "effect";
      }
      return "vanilla";
    } catch {
      // fall through
    }
  }
  return "vanilla";
}

const parseFlagsEffect = (
  rest: ReadonlyArray<string>,
  acc: CliArgs,
): Effect.Effect<CliArgs, CliUsageError> => {
  const [flag, value, ...tail] = rest;
  if (flag === undefined) return Effect.succeed(acc);
  if (value === undefined) {
    return Effect.fail(new CliUsageError({ message: `Missing value for flag ${flag}\n${USAGE}` }));
  }

  switch (flag) {
    case "--dialect":
      if (value !== "vanilla" && value !== "effect" && value !== "effect-core") {
        return Effect.fail(
          new CliUsageError({
            message: `Invalid --dialect "${value}" (expected "vanilla", "effect", or "effect-core")\n${USAGE}`,
          }),
        );
      }
      return parseFlagsEffect(tail, { ...acc, dialect: value });
    case "--feature": {
      const requested = value
        .split(",")
        .map((s) => s.trim())
        .filter(Boolean);
      const invalid = requested.filter((f) => !isFeatureId(f));
      if (invalid.length > 0 || requested.length === 0) {
        return Effect.fail(
          new CliUsageError({
            message: `Invalid --feature "${value}" (supported features: float, imperative)\n${USAGE}`,
          }),
        );
      }
      return parseFlagsEffect(tail, {
        ...acc,
        features: Array.from(new Set([...acc.features, ...(requested as ReadonlyArray<FeatureId>)])),
      });
    }
    case "--verified-dir":
      return parseFlagsEffect(tail, { ...acc, verifiedDir: value });
    case "--out-dir":
      return parseFlagsEffect(tail, { ...acc, outDir: value });
    case "--module-prefix":
      return parseFlagsEffect(tail, { ...acc, modulePrefix: value });
    case "--tsconfig":
      return parseFlagsEffect(tail, { ...acc, tsconfig: value });
    case "--file":
      return parseFlagsEffect(tail, { ...acc, file: value });
    case "--out":
      return parseFlagsEffect(tail, { ...acc, out: value });
    case "--module":
      return parseFlagsEffect(tail, { ...acc, module: value });
    case "--prelude":
      return parseFlagsEffect(tail, { ...acc, prelude: value });
    case "--follow-reexports":
      return parseFlagsEffect(tail, { ...acc, followReexports: value === "true" });
    case "--fn":
      return parseFlagsEffect(tail, { ...acc, fn: value });
    case "--import":
      return parseFlagsEffect(tail, { ...acc, importModule: value });
    case "--namespace":
      return parseFlagsEffect(tail, { ...acc, namespace: value });
    case "--lake-dir":
      return parseFlagsEffect(tail, { ...acc, lakeDir: value });
    case "--verify-axioms":
      return parseFlagsEffect(tail, { ...acc, verifyAxioms: value === "true" });
    case "--check-tamper":
      return parseFlagsEffect(tail, { ...acc, checkTamper: value === "true" });
    case "--require-coverage":
      return parseFlagsEffect(tail, { ...acc, requireCoverage: value === "true" });
    case "--symbols":
      return parseFlagsEffect(tail, {
        ...acc,
        symbols: new Set(value.split(",").map((s) => s.trim()).filter(Boolean)),
      });
    default:
      return Effect.fail(new CliUsageError({ message: `Unknown flag: ${flag}\n${USAGE}` }));
  }
};

const parseArgsEffect = Effect.fn("felsen.parseArgs")(function* (
  cwd: string,
  argv: ReadonlyArray<string>,
): Effect.fn.Return<CliArgs, CliUsageError> {
  const command = argv[2];
  if (
    command !== "init" &&
    command !== "lint" &&
    command !== "emit" &&
    command !== "oracle" &&
    command !== "scaffold" &&
    command !== "check-proofs" &&
    command !== "watch"
  ) {
    return yield* new CliUsageError({ message: USAGE });
  }

  const fileCfg = loadFelsenConfig(cwd);
  return yield* parseFlagsEffect(argv.slice(3), {
    command,
    dialect: fileCfg?.dialect ?? detectDefaultDialect(cwd),
    features: fileCfg?.features ?? [],
    verifiedDir: fileCfg?.verifiedDir ?? "src/verified",
    ...(fileCfg?.outDir !== undefined ? { outDir: fileCfg.outDir } : {}),
    lakeDir: fileCfg?.lakeDir ?? ".",
    verifyAxioms: false,
    checkTamper: false,
    requireCoverage: false,
    followReexports: false,
    modulePrefix: fileCfg?.modulePrefix ?? "Generated",
    tsconfig: fileCfg?.tsconfig ?? "tsconfig.json",
  });
});

const runCli = Effect.fn("felsen.cli")(function* (cwd: string, argv: ReadonlyArray<string>) {
  const args = yield* parseArgsEffect(cwd, argv);
  const baseDialect: DialectId = args.dialect === "vanilla" ? "vanilla" : "effect";
  const isEffectCore = args.dialect === "effect-core";
  const preset = getDialectPreset(baseDialect);
  const effectiveOutDir = args.outDir ?? preset.defaultOutDir;

  // Initialize a project with felsen.config.json, lean-toolchain, lakefile.toml, and src/verified/
  if (args.command === "init") {
    const projectName = toPascalCase(path.basename(cwd));
    const configPath = path.join(cwd, FELSEN_CONFIG_FILENAME);
    const toolchainPath = path.join(cwd, "lean-toolchain");
    const lakefilePath = path.join(cwd, "lakefile.toml");
    const verifiedPath = path.resolve(cwd, args.verifiedDir);

    const configPayload = {
      dialect: args.dialect,
      ...(args.features.length > 0 ? { features: args.features } : {}),
      verifiedDir: args.verifiedDir,
      lakeDir: args.lakeDir,
    };
    yield* writeFileIfChangedEffect(configPath, `${JSON.stringify(configPayload, null, 2)}\n`);
    if (!fs.existsSync(toolchainPath)) {
      yield* writeFileIfChangedEffect(toolchainPath, `${DEFAULT_LEAN_TOOLCHAIN}\n`);
    }
    if (!fs.existsSync(lakefilePath)) {
      yield* writeFileIfChangedEffect(
        lakefilePath,
        renderInitLakefileToml({
          projectName,
          dialect: baseDialect,
          features: args.features,
          verifiedDir: args.verifiedDir,
        }),
      );
    }
    const exampleTsPath = path.join(verifiedPath, "example.ts");
    const exampleProofPath = path.join(verifiedPath, "ExampleProofs.lean");
    if (!fs.existsSync(exampleTsPath) && !fs.existsSync(exampleProofPath)) {
      const starter = renderStarterExampleFiles({
        dialect: baseDialect,
        modulePrefix: args.modulePrefix,
      });
      yield* writeFileIfChangedEffect(exampleTsPath, starter.tsContent);
      yield* writeFileIfChangedEffect(exampleProofPath, starter.leanContent);
    }
    yield* Effect.sync(() => {
      fs.mkdirSync(verifiedPath, { recursive: true });
      process.stdout.write(
        `Initialized felsen project (${args.dialect}${args.features.length > 0 ? `, features: ${args.features.join(", ")}` : ""}):\n` +
          `  - ${FELSEN_CONFIG_FILENAME}\n` +
          `  - lean-toolchain (${DEFAULT_LEAN_TOOLCHAIN})\n` +
          `  - lakefile.toml\n` +
          `  - ${args.verifiedDir}/example.ts & ExampleProofs.lean\n`,
      );
    });
    return;
  }

  // Proof-integrity gate: ban sorry/admit/axiom/unsafe, check kernel `#print axioms`,
  // optionally verify generated blocks aren't tampered and check exported-symbol theorem coverage
  if (args.command === "check-proofs") {
    const proofDir = path.resolve(cwd, args.verifiedDir);
    const lakeDir = path.resolve(cwd, args.lakeDir);
    const summary = yield* checkProofsIntegrityEffect({
      proofDir,
      lakeDir,
      verifyKernelAxioms: args.verifyAxioms,
    });
    const extraViolations: Array<ProofViolation> = [];

    if (args.checkTamper || args.requireCoverage) {
      const program = yield* loadTsProgramEffect(lakeDir, args.tsconfig);
      const checker = program.getTypeChecker();
      const emitOpts = resolveDialectEmitOptions(baseDialect, {
        modulePrefix: args.modulePrefix,
        ...(args.features.length > 0 ? { features: args.features } : {}),
        ...(isEffectCore ? { plugins: [effectCoreLoweringPlugin] } : {}),
      });

      for (const sf of program.getSourceFiles()) {
        if (sf.isDeclarationFile) continue;
        const resolved = path.resolve(sf.fileName);
        if (!resolved.startsWith(proofDir + path.sep)) continue;
        const baseName = path.basename(resolved);
        const stem = path.basename(resolved, ".ts");
        const modulePart = toPascalCase(stem);
        const proofPath = path.join(path.dirname(resolved), `${modulePart}Proofs.lean`);
        if (!fs.existsSync(proofPath)) continue;

        const proofContent = fs.readFileSync(proofPath, "utf8");
        if (args.checkTamper) {
          const freshBlock = yield* emitLeanNamespaceBlockEffect(
            sf,
            checker,
            `${args.modulePrefix}.${modulePart}`,
            emitOpts,
          );
          const tamper = checkGeneratedBlockTamper(proofPath, proofContent, baseName, freshBlock);
          if (tamper) extraViolations.push(tamper);
        }

        if (args.requireCoverage) {
          const exportedFns: Array<string> = [];
          sf.statements.forEach((stmt) => {
            const isExported =
              ts.canHaveModifiers(stmt) &&
              (ts.getModifiers(stmt)?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false);
            if (!isExported) return;
            if (ts.isFunctionDeclaration(stmt) && stmt.name) {
              exportedFns.push(stmt.name.text);
            }
          });
          const cov = computeTheoremCoverage(exportedFns, proofContent);
          cov.uncovered.forEach((sym) => {
            extraViolations.push({
              file: proofPath,
              line: 1,
              reason: `Exported verified function '${sym}' from ${baseName} has no theorem referencing it.`,
            });
          });
        }
      }
    }

    const allViolations = [...summary.violations, ...extraViolations];
    if (allViolations.length > 0) {
      yield* Effect.sync(() => {
        allViolations.forEach((v) => {
          process.stderr.write(`${path.relative(cwd, v.file)}:${v.line} [proof-integrity] ${v.reason}\n`);
        });
        process.exitCode = 1;
      });
      return;
    }
    yield* Effect.sync(() => {
      const tamperTag = args.checkTamper ? ", tamper-checked" : "";
      process.stdout.write(
        `Proof integrity passed: ${summary.theoremsChecked} theorem(s) across ${summary.filesChecked} file(s), 0 sorry/admit/custom axioms${tamperTag}.\n`,
      );
    });
    return;
  }

  // Standalone watch mode (zero Vite dependency)
  if (args.command === "watch") {
    yield* Effect.sync(() => {
      void startWatchMode({
        cwd,
        verifiedDir: args.verifiedDir,
        outDir: effectiveOutDir,
        modulePrefix: args.modulePrefix,
        tsconfig: args.tsconfig,
        lakeDir: args.lakeDir,
        dialect: baseDialect,
        ...(args.features.length > 0 ? { features: args.features } : {}),
      });
    });
    return;
  }

  // Scaffold a collocated `<Name>Proofs.lean` file with inline BEGIN/END GENERATED markers
  if (args.command === "scaffold") {
    if (!args.file) {
      return yield* new CliUsageError({
        message: "felsen scaffold requires --file <path/to/module.ts>",
      });
    }
    const resolvedFile = path.resolve(cwd, args.file);
    const baseName = path.basename(resolvedFile);
    const stem = path.basename(resolvedFile, ".ts");
    const modulePart = toPascalCase(stem);
    const proofPath = path.join(path.dirname(resolvedFile), `${modulePart}Proofs.lean`);

    if (fs.existsSync(proofPath)) {
      yield* Effect.sync(() => {
        process.stdout.write(`Proof file already exists (not overwritten): ${path.relative(cwd, proofPath)}\n`);
      });
      return;
    }

    const preludeModule = args.prelude ?? preset.preludeModule;
    const featureImports = resolveFeaturePlugins(args.features).loweringPlugins.flatMap(
      (p) => p.extraImports ?? [],
    );
    const scaffoldContent = [
      `import ${preludeModule}`,
      ...featureImports.map((imp) => `import ${imp}`),
      ``,
      `/- BEGIN GENERATED: ${baseName} -/`,
      `/- END GENERATED: ${baseName} -/`,
      ``,
      `namespace ${modulePart}Proofs`,
      ``,
      `open ${args.modulePrefix}.${modulePart}`,
      ``,
      `-- Add theorems over ${args.modulePrefix}.${modulePart} here`,
      ``,
      `end ${modulePart}Proofs`,
      ``,
    ].join("\n");

    yield* writeFileIfChangedEffect(proofPath, scaffoldContent);
    const lakefilePath = path.resolve(cwd, args.lakeDir, "lakefile.toml");
    const registered = registerProofRootInLakefile(lakefilePath, `${modulePart}Proofs`);
    yield* Effect.sync(() => {
      process.stdout.write(
        `Scaffolded ${path.relative(cwd, proofPath)}${registered ? ` (added "${modulePart}Proofs" to lakefile.toml)` : ""}\n`,
      );
      if (args.features.length > 0) {
        process.stdout.write(
          `\nAdd to your lakefile.toml for enabled feature(s) (${args.features.join(", ")}):\n\n${formatLakeRequiresToml(args.features)}\n`,
        );
      }
    });
    return;
  }

  // Auto-generate a Lean 4 stdin/stdout differential oracle for a verified function
  if (args.command === "oracle") {
    if (!args.file || !args.fn || !args.importModule || !args.namespace || !args.out) {
      return yield* new CliUsageError({
        message: "felsen oracle requires --file, --fn, --import, --namespace, and --out",
      });
    }
    const resolvedFile = path.resolve(cwd, args.file);
    const program = ts.createProgram([resolvedFile], {
      target: ts.ScriptTarget.ES2023,
      module: ts.ModuleKind.NodeNext,
      moduleResolution: ts.ModuleResolutionKind.NodeNext,
      strict: true,
      skipLibCheck: true,
      noEmit: true,
    });
    const sourceFile = program.getSourceFile(resolvedFile);
    if (!sourceFile) {
      return yield* new FileSystemError({
        path: resolvedFile,
        operation: "read",
        message: "Could not load TypeScript source file",
      });
    }

    const content = yield* emitOracleForSourceFileEffect(sourceFile, {
      fnName: args.fn,
      importModule: args.importModule,
      openNamespace: args.namespace,
    });
    const outPath = path.resolve(cwd, args.out);
    yield* writeFileIfChangedEffect(outPath, content);
    yield* Effect.sync(() => {
      process.stdout.write(
        `Generated oracle ${path.relative(cwd, resolvedFile)} (${args.fn}) -> ${path.relative(cwd, outPath)}\n`,
      );
    });
    return;
  }

  // Selective single-file extraction mode (e.g. extracting from `node_modules/effect/src/Option.ts`)
  if (args.command === "emit" && args.file) {
    const resolvedFile = path.resolve(cwd, args.file);
    const program = ts.createProgram([resolvedFile], {
      target: ts.ScriptTarget.ES2023,
      module: ts.ModuleKind.NodeNext,
      moduleResolution: ts.ModuleResolutionKind.NodeNext,
      strict: true,
      skipLibCheck: true,
      noEmit: true,
    });
    const sourceFile = program.getSourceFile(resolvedFile);
    if (!sourceFile) {
      return yield* new FileSystemError({
        path: resolvedFile,
        operation: "read",
        message: "Could not load TypeScript source file",
      });
    }

    const moduleName = args.module ?? `${args.modulePrefix}.Extracted`;
    const emitOptions = resolveDialectEmitOptions(baseDialect, {
      ...(args.symbols ? { symbols: args.symbols } : {}),
      ...(args.prelude ? { preludeModule: args.prelude } : {}),
      ...(args.followReexports ? { followReexports: true } : {}),
      ...(args.features.length > 0 ? { features: args.features } : {}),
      ...(isEffectCore ? { plugins: [effectCoreLoweringPlugin] } : {}),
    });
    const content = yield* emitLeanModuleEffect(
      sourceFile,
      program.getTypeChecker(),
      moduleName,
      emitOptions,
    );

    const outPath = path.resolve(cwd, args.out ?? path.join(effectiveOutDir, "Extracted.lean"));
    yield* writeFileIfChangedEffect(outPath, content);
    yield* Effect.sync(() => {
      process.stdout.write(
        `Emitted ${path.relative(cwd, resolvedFile)} -> ${path.relative(cwd, outPath)} (${moduleName})\n`,
      );
    });
    return;
  }

  const verifiedDir = path.resolve(cwd, args.verifiedDir);
  const outDir = path.resolve(cwd, effectiveOutDir);

  const program = yield* loadTsProgramEffect(cwd, args.tsconfig);
  yield* lintVerifiedProgramEffect(program, verifiedDir, {
    dialect: baseDialect,
    ...(args.features.length > 0 ? { features: args.features } : {}),
    ...(isEffectCore ? { plugins: [effectCoreLintPlugin] } : {}),
  });

  if (args.command === "lint") {
    yield* Effect.sync(() => {
      process.stdout.write("Verifiable subset lint passed (0 violations).\n");
    });
    return;
  }

  const emitOptions = resolveDialectEmitOptions(baseDialect, {
    modulePrefix: args.modulePrefix,
    ...(args.prelude ? { preludeModule: args.prelude } : {}),
    ...(args.symbols ? { symbols: args.symbols } : {}),
    ...(args.features.length > 0 ? { features: args.features } : {}),
    ...(isEffectCore ? { plugins: [effectCoreLoweringPlugin] } : {}),
  });
  const emitted = yield* emitLeanForProgramEffect(program, verifiedDir, outDir, emitOptions);

  yield* Effect.sync(() => {
    emitted.forEach((item) => {
      const relSrc = path.relative(cwd, item.sourceFile);
      const relLean = path.relative(cwd, item.leanFile);
      process.stdout.write(`Emitted ${relSrc} -> ${relLean} (${item.moduleName})\n`);
    });
  });
});

const cwd = process.cwd();

const mainProgram = runCli(cwd, process.argv).pipe(
  Effect.catchTags({
    CliUsageError: (err) =>
      Effect.sync(() => {
        process.stderr.write(`${err.message}\n`);
        process.exitCode = 1;
      }),
    TsConfigNotFoundError: (err) =>
      Effect.sync(() => {
        process.stderr.write(`Could not find ${err.tsconfigName} from ${err.cwd}\n`);
        process.exitCode = 1;
      }),
    TsConfigParseError: (err) =>
      Effect.sync(() => {
        process.stderr.write(`Failed to parse ${err.configPath}: ${err.message}\n`);
        process.exitCode = 1;
      }),
    SubsetViolationError: (err) =>
      Effect.sync(() => {
        err.diagnostics.forEach((d) => {
          const rel = path.relative(cwd, d.file);
          process.stderr.write(`${rel}:${d.line}:${d.column} [${d.rule}] ${d.message}\n`);
        });
        process.stderr.write(`\nFound ${err.diagnostics.length} verifiable-subset violation(s).\n`);
        process.exitCode = 1;
      }),
    UnsupportedSyntaxError: (err) =>
      Effect.sync(() => {
        const rel = path.relative(cwd, err.file);
        process.stderr.write(
          `${rel}:${err.line}:${err.column} [unsupported-syntax] Unsupported ${err.construct}: ${err.snippet}\n`,
        );
        process.exitCode = 1;
      }),
    FileSystemError: (err) =>
      Effect.sync(() => {
        process.stderr.write(`Filesystem ${err.operation} error at ${err.path}: ${err.message}\n`);
        process.exitCode = 1;
      }),
  }),
);

Effect.runSync(mainProgram);
