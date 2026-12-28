#!/usr/bin/env node
import path from "node:path";
import process from "node:process";
import { Effect } from "effect";
import { CliUsageError } from "./errors.js";
import { loadTsProgramEffect } from "./program.js";
import { lintVerifiedProgramEffect } from "./subset-linter.js";
import { emitLeanForProgramEffect } from "./ts2lean.js";

interface CliArgs {
  readonly command: "lint" | "emit";
  readonly verifiedDir: string;
  readonly outDir: string;
  readonly modulePrefix: string;
  readonly tsconfig: string;
}

const USAGE =
  "Usage: effect-lean <lint|emit> [--verified-dir src/verified] [--out-dir .effect-lean/Generated] [--module-prefix Generated] [--tsconfig tsconfig.json]";

const parseFlagsEffect = (
  rest: ReadonlyArray<string>,
  acc: CliArgs,
): Effect.Effect<CliArgs, CliUsageError> => {
  const [flag, value, ...tail] = rest;
  if (flag === undefined) {
    return Effect.succeed(acc);
  }
  if (value === undefined) {
    return Effect.fail(new CliUsageError({ message: `Missing value for flag ${flag}\n${USAGE}` }));
  }

  switch (flag) {
    case "--verified-dir":
      return parseFlagsEffect(tail, { ...acc, verifiedDir: value });
    case "--out-dir":
      return parseFlagsEffect(tail, { ...acc, outDir: value });
    case "--module-prefix":
      return parseFlagsEffect(tail, { ...acc, modulePrefix: value });
    case "--tsconfig":
      return parseFlagsEffect(tail, { ...acc, tsconfig: value });
    default:
      return Effect.fail(new CliUsageError({ message: `Unknown flag: ${flag}\n${USAGE}` }));
  }
};

const parseArgsEffect = Effect.fn("effect-lean.parseArgs")(function* (
  argv: ReadonlyArray<string>,
): Effect.fn.Return<CliArgs, CliUsageError> {
  const command = argv[2];
  if (command !== "lint" && command !== "emit") {
    return yield* new CliUsageError({ message: USAGE });
  }

  return yield* parseFlagsEffect(argv.slice(3), {
    command,
    verifiedDir: "src/verified",
    outDir: ".effect-lean/Generated",
    modulePrefix: "Generated",
    tsconfig: "tsconfig.json",
  });
});

const runCli = Effect.fn("effect-lean.cli")(function* (cwd: string, argv: ReadonlyArray<string>) {
  const args = yield* parseArgsEffect(argv);
  const verifiedDir = path.resolve(cwd, args.verifiedDir);
  const outDir = path.resolve(cwd, args.outDir);

  const program = yield* loadTsProgramEffect(cwd, args.tsconfig);
  yield* lintVerifiedProgramEffect(program, verifiedDir);

  if (args.command === "lint") {
    yield* Effect.sync(() => {
      process.stdout.write("Verifiable subset lint passed (0 violations).\n");
    });
    return;
  }

  const emitted = yield* emitLeanForProgramEffect(program, verifiedDir, outDir, {
    modulePrefix: args.modulePrefix,
  });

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
