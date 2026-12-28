import { type ChildProcess, spawn } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { Effect } from "effect";
import ts from "typescript";
import {
  type DialectId,
  emitLeanForProgramEffect,
  emitSingleSourceFileEffect,
  type FileSystemError,
  getDialectPreset,
  LakeLspClient,
  type LintDiagnostic,
  lintSourceFileEffect,
  lintVerifiedProgramEffect,
  parseTsConfigEffect,
  resolveDialectEmitOptions,
  type SubsetViolationError,
  toPascalCase,
  type TsConfigNotFoundError,
  type TsConfigParseError,
  type UnsupportedSyntaxError,
} from "@tslean/core";

export interface LakeRunResult {
  readonly ok: boolean;
  readonly output: string;
  readonly aborted?: boolean;
}

export type LakeRunner = (
  cwd: string,
  targets?: ReadonlyArray<string>,
  signal?: AbortSignal,
) => Promise<LakeRunResult>;

export interface EffectLeanViteOptions {
  /** Dialect preset ("vanilla" for pure TS / TsLean.Prelude, "effect" for Effect-TS / EffectLean.Prelude) */
  readonly dialect?: DialectId;
  /** Directory containing verifiable TS modules & collocated proofs (default: "src/verified") */
  readonly verifiedDir?: string;
  /** Output directory for auto-generated Lean modules (default: ".effect-lean/Generated") */
  readonly outDir?: string;
  /** Lean namespace prefix for generated modules (default: "Generated") */
  readonly modulePrefix?: string;
  /** Path to tsconfig.json relative to Vite root (default: "tsconfig.json") */
  readonly tsconfig?: string;
  /** Whether to run `lake build` automatically after emit / proof edits (default: true) */
  readonly runLake?: boolean;
  /** Optional Lake build targets for full builds. Single-file edits auto-target `<Name>Proofs`. */
  readonly lakeTargets?: ReadonlyArray<string>;
  /** Working directory for `lake build` relative to Vite root (default: ".") */
  readonly lakeDir?: string;
  /** Use persistent `lake serve` LSP client in dev mode for sub-200ms proof checks (default: true) */
  readonly useLsp?: boolean;
  /** Custom Lake runner (useful for testing) */
  readonly lakeRunner?: LakeRunner;
}

export interface ViteLoggerLike {
  info(msg: string): void;
  warn(msg: string): void;
  error(msg: string): void;
}

export interface ViteWatcherLike {
  add(paths: string | ReadonlyArray<string>): void;
  on(event: string, listener: (filePath: string) => void): void;
}

export interface ViteServerLike {
  readonly config: {
    readonly root: string;
    readonly logger: ViteLoggerLike;
  };
  readonly watcher: ViteWatcherLike;
  readonly ws: {
    send(payload: {
      type: "error";
      err: { message: string; stack: string };
    }): void;
  };
  readonly httpServer?: {
    on(event: string, listener: () => void): void;
  } | null;
}

export interface VitePluginLike {
  readonly name: string;
  configResolved?(config: {
    readonly root: string;
    readonly command: "build" | "serve";
    readonly logger: ViteLoggerLike;
  }): void;
  buildStart?(): Promise<void>;
  configureServer?(server: ViteServerLike): void;
}

export function defaultLakeRunner(
  cwd: string,
  targets?: ReadonlyArray<string>,
  signal?: AbortSignal,
): Promise<LakeRunResult> {
  return new Promise((resolve) => {
    if (signal?.aborted) {
      resolve({ ok: true, output: "", aborted: true });
      return;
    }

    const args = targets && targets.length > 0 ? ["build", ...targets] : ["build"];
    const child: ChildProcess = spawn("lake", args, {
      cwd,
      stdio: ["ignore", "pipe", "pipe"],
    });

    let aborted = false;
    const onAbort = (): void => {
      aborted = true;
      child.kill("SIGTERM");
    };
    signal?.addEventListener("abort", onAbort, { once: true });

    const chunks: Array<string> = [];
    child.stdout?.on("data", (d: Buffer) => chunks.push(d.toString("utf8")));
    child.stderr?.on("data", (d: Buffer) => chunks.push(d.toString("utf8")));

    child.on("error", (err) => {
      signal?.removeEventListener("abort", onAbort);
      resolve({ ok: false, output: err.message, aborted });
    });

    child.on("close", (code) => {
      signal?.removeEventListener("abort", onAbort);
      resolve({ ok: code === 0, output: chunks.join("").trim(), aborted });
    });
  });
}

interface IncrementalProgramCache {
  readonly invalidateConfig: () => void;
  readonly getProgramEffect: (
    changedFile?: string,
  ) => Effect.Effect<ts.Program, TsConfigNotFoundError | TsConfigParseError>;
}

function makeIncrementalProgramCache(
  root: string,
  tsconfigName: string,
): IncrementalProgramCache {
  const dtsCache = new Map<string, ts.SourceFile>();
  let state: {
    parsedConfig?: ts.ParsedCommandLine;
    host?: ts.CompilerHost;
    oldProgram?: ts.Program;
  } = {};

  const invalidateConfig = (): void => {
    state = {};
  };

  const getProgramEffect = (
    changedFile?: string,
  ): Effect.Effect<ts.Program, TsConfigNotFoundError | TsConfigParseError> =>
    Effect.gen(function* () {
      if (!state.parsedConfig || !state.host) {
        const parsedConfig = yield* parseTsConfigEffect(root, tsconfigName);
        const baseHost = ts.createCompilerHost(parsedConfig.options);
        const origGetSourceFile = baseHost.getSourceFile.bind(baseHost);

        baseHost.getSourceFile = (fileName, languageVersion, onError, shouldCreateNew) => {
          if (fileName.endsWith(".d.ts")) {
            const cached = dtsCache.get(fileName);
            if (cached) return cached;
            const sf = origGetSourceFile(fileName, languageVersion, onError, shouldCreateNew);
            if (sf) dtsCache.set(fileName, sf);
            return sf;
          }
          return origGetSourceFile(fileName, languageVersion, onError, shouldCreateNew);
        };

        state = { ...state, parsedConfig, host: baseHost };
      }

      const { parsedConfig, host, oldProgram } = state;
      if (
        changedFile &&
        !parsedConfig!.fileNames.some((f) => path.resolve(f) === path.resolve(changedFile))
      ) {
        invalidateConfig();
        return yield* getProgramEffect();
      }

      const program = ts.createProgram(parsedConfig!.fileNames, parsedConfig!.options, host, oldProgram);
      state = { ...state, oldProgram: program };
      return program;
    });

  return { invalidateConfig, getProgramEffect };
}

type SyncError =
  | TsConfigNotFoundError
  | TsConfigParseError
  | SubsetViolationError
  | UnsupportedSyntaxError
  | FileSystemError;

function formatDiagnostics(root: string, diagnostics: ReadonlyArray<LintDiagnostic>): string {
  return diagnostics
    .map((d) => `${path.relative(root, d.file)}:${d.line}:${d.column} [${d.rule}] ${d.message}`)
    .join("\n");
}

function formatSyncError(root: string, err: SyncError): string {
  switch (err._tag) {
    case "TsConfigNotFoundError":
      return `[effect-lean] Could not find ${err.tsconfigName} from ${err.cwd}`;
    case "TsConfigParseError":
      return `[effect-lean] Failed to parse ${err.configPath}: ${err.message}`;
    case "SubsetViolationError":
      return `[effect-lean] Verifiable subset lint failed:\n${formatDiagnostics(root, err.diagnostics)}`;
    case "UnsupportedSyntaxError":
      return `[effect-lean] ${path.relative(root, err.file)}:${err.line}:${err.column} Unsupported ${err.construct}: ${err.snippet}`;
    case "FileSystemError":
      return `[effect-lean] Filesystem ${err.operation} error at ${err.path}: ${err.message}`;
  }
}

export function effectLean(options: EffectLeanViteOptions = {}): VitePluginLike {
  const dialect = options.dialect ?? "effect";
  const preset = getDialectPreset(dialect);
  const verifiedRel = options.verifiedDir ?? "src/verified";
  const outRel = options.outDir ?? preset.defaultOutDir;
  const modulePrefix = options.modulePrefix ?? "Generated";
  const emitOptions = resolveDialectEmitOptions(dialect, { modulePrefix });
  const tsconfigName = options.tsconfig ?? "tsconfig.json";
  const shouldRunLake = options.runLake ?? true;
  const lakeRel = options.lakeDir ?? ".";
  const useLspInDev = (options.useLsp ?? true) && options.lakeRunner === undefined;
  const lakeRunner = options.lakeRunner ?? defaultLakeRunner;

  let root = process.cwd();
  let isBuild = false;
  let programCache: IncrementalProgramCache | undefined;
  let lspClient: LakeLspClient | undefined;
  let logger: ViteLoggerLike = {
    info: (m) => process.stdout.write(`${m}\n`),
    warn: (m) => process.stderr.write(`${m}\n`),
    error: (m) => process.stderr.write(`${m}\n`),
  };

  let activeLakeAbort: AbortController | undefined;
  let lakeInFlight = false;
  let pendingTargets: ReadonlyArray<string> | undefined | null = null;
  let activeServer: ViteServerLike | undefined;

  function reportError(msg: string): void {
    logger.error(msg);
    if (activeServer) {
      activeServer.ws.send({
        type: "error",
        err: { message: msg, stack: "" },
      });
    }
  }

  async function runLakeBuild(
    throwOnFailure: boolean,
    targets?: ReadonlyArray<string>,
  ): Promise<void> {
    if (!shouldRunLake) return;

    if (lakeInFlight) {
      pendingTargets = targets;
      activeLakeAbort?.abort();
      return;
    }

    lakeInFlight = true;
    const controller = new AbortController();
    activeLakeAbort = controller;
    const startedAt = performance.now();

    try {
      const lakeCwd = path.resolve(root, lakeRel);
      const effectiveTargets = targets ?? options.lakeTargets;
      const targetLabel =
        effectiveTargets && effectiveTargets.length > 0 ? ` ${effectiveTargets.join(" ")}` : "";
      logger.info(`[effect-lean] Running lake build${targetLabel}...`);

      const res = await lakeRunner(lakeCwd, effectiveTargets, controller.signal);
      if (res.aborted) return;

      const elapsedMs = Math.round(performance.now() - startedAt);
      if (res.ok) {
        logger.info(`[effect-lean] Lean proofs verified${targetLabel} (${elapsedMs}ms).`);
      } else {
        const msg = `[effect-lean] Lean proof check failed (${elapsedMs}ms):\n${res.output}`;
        reportError(msg);
        if (throwOnFailure) {
          throw new Error(msg);
        }
      }
    } finally {
      lakeInFlight = false;
      activeLakeAbort = undefined;
      if (pendingTargets !== null) {
        const nextTargets = pendingTargets;
        pendingTargets = null;
        await runLakeBuild(false, nextTargets);
      }
    }
  }

  async function checkFileWithLsp(leanFile: string, content: string): Promise<void> {
    if (!shouldRunLake) return;
    if (!lspClient) {
      lspClient = new LakeLspClient(path.resolve(root, lakeRel));
    }
    const label = path.basename(leanFile);
    const res = await lspClient.checkFile(leanFile, content);
    if (res.ok) {
      logger.info(`[effect-lean] LSP verified ${label} (${res.elapsedMs}ms).`);
    } else {
      const msg = `[effect-lean] Lean proof check failed in ${label} (${res.elapsedMs}ms):\n${res.output}`;
      reportError(msg);
    }
  }

  const syncTypeScriptEffect = Effect.fn("effect-lean.vite.syncTypeScript")(function* (opts: {
    readonly forceLake: boolean;
    readonly changedFile?: string;
  }): Effect.fn.Return<
    {
      readonly shouldRunLake: boolean;
      readonly targets?: ReadonlyArray<string>;
      readonly emittedLeanFile?: string;
      readonly emittedContent?: string;
    },
    SyncError
  > {
    const startedAt = performance.now();
    const verifiedDir = path.resolve(root, verifiedRel);
    const outDir = path.resolve(root, outRel);

    if (!programCache) {
      programCache = makeIncrementalProgramCache(root, tsconfigName);
    }

    const program = yield* programCache.getProgramEffect(opts.changedFile);

    if (opts.changedFile) {
      const resolvedPath = path.resolve(opts.changedFile);
      const sourceFile = program.getSourceFile(resolvedPath);
      if (!sourceFile) {
        return { shouldRunLake: opts.forceLake };
      }

      const checker = program.getTypeChecker();
      yield* lintSourceFileEffect(sourceFile, checker, verifiedDir);
      const emitted = yield* emitSingleSourceFileEffect(sourceFile, checker, outDir, emitOptions);

      const stem = path.basename(resolvedPath, ".ts");
      const target = `${toPascalCase(stem)}Proofs`;

      if (emitted.changed) {
        const elapsedMs = Math.round(performance.now() - startedAt);
        logger.info(`[effect-lean] Emitted ${emitted.moduleName} (${elapsedMs}ms)`);
      }

      return {
        shouldRunLake: opts.forceLake || emitted.changed,
        targets: [target],
        emittedLeanFile: emitted.leanFile,
        emittedContent: emitted.content,
      };
    }

    yield* lintVerifiedProgramEffect(program, verifiedDir);
    const emitted = yield* emitLeanForProgramEffect(program, verifiedDir, outDir, emitOptions);
    const changed = emitted.filter((e) => e.changed);

    if (changed.length > 0) {
      const elapsedMs = Math.round(performance.now() - startedAt);
      logger.info(
        `[effect-lean] Emitted ${changed.length} Lean module(s) in ${elapsedMs}ms: ${changed.map((c) => c.moduleName).join(", ")}`,
      );
    }

    return { shouldRunLake: opts.forceLake || changed.length > 0 };
  });

  async function syncTypeScript(opts: {
    forceLake: boolean;
    throwOnFailure: boolean;
    changedFile?: string;
  }): Promise<void> {
    const outcome = Effect.runSync(
      syncTypeScriptEffect(opts).pipe(
        Effect.match({
          onFailure: (err) => ({ ok: false as const, message: formatSyncError(root, err) }),
          onSuccess: (val) => ({ ok: true as const, val }),
        }),
      ),
    );

    if (!outcome.ok) {
      reportError(outcome.message);
      if (opts.throwOnFailure) {
        throw new Error(outcome.message);
      }
      return;
    }

    if (outcome.val.shouldRunLake) {
      if (
        !isBuild &&
        useLspInDev &&
        outcome.val.emittedLeanFile &&
        outcome.val.emittedContent !== undefined
      ) {
        await checkFileWithLsp(outcome.val.emittedLeanFile, outcome.val.emittedContent);
      } else {
        await runLakeBuild(opts.throwOnFailure, outcome.val.targets);
      }
    }
  }

  return {
    name: "effect-lean",

    configResolved(config) {
      root = config.root;
      isBuild = config.command === "build";
      logger = config.logger;
      programCache = makeIncrementalProgramCache(root, tsconfigName);
    },

    async buildStart() {
      await syncTypeScript({ forceLake: true, throwOnFailure: isBuild });
    },

    configureServer(server) {
      activeServer = server;
      const verifiedDir = path.resolve(root, verifiedRel);
      server.watcher.add(verifiedDir);

      server.httpServer?.on("close", () => {
        lspClient?.dispose();
      });

      server.watcher.on("change", (filePath: string) => {
        const resolved = path.resolve(filePath);
        if (!resolved.startsWith(verifiedDir + path.sep)) return;

        if (resolved.endsWith(".ts")) {
          void syncTypeScript({ forceLake: false, throwOnFailure: false, changedFile: resolved });
        } else if (resolved.endsWith(".lean")) {
          if (useLspInDev) {
            const content = fs.existsSync(resolved) ? fs.readFileSync(resolved, "utf8") : "";
            void checkFileWithLsp(resolved, content);
          } else {
            const target = path.basename(resolved, ".lean");
            void runLakeBuild(false, [target]);
          }
        }
      });

      const onStructuralChange = (filePath: string): void => {
        const resolved = path.resolve(filePath);
        if (!resolved.startsWith(verifiedDir + path.sep)) return;
        programCache?.invalidateConfig();
        if (resolved.endsWith(".ts")) {
          void syncTypeScript({ forceLake: false, throwOnFailure: false });
        } else if (resolved.endsWith(".lean")) {
          void runLakeBuild(false);
        }
      };

      server.watcher.on("add", onStructuralChange);
      server.watcher.on("unlink", onStructuralChange);
    },
  };
}

export const tsLean = (options: EffectLeanViteOptions = {}): VitePluginLike =>
  effectLean({ dialect: "vanilla", ...options });

export default effectLean;
