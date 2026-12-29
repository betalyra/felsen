import fs from "node:fs";
import path from "node:path";
import process from "node:process";
import { Effect } from "effect";
import ts from "typescript";
import { parseLeanProofFailure } from "./counterexample.js";
import { type DialectId, resolveDialectEmitOptions } from "./dialect.js";
import { type FeatureId } from "./features.js";
import { LakeLspClient } from "./lsp-client.js";
import { parseTsConfigEffect } from "./program.js";
import { lintSourceFileEffect } from "./subset-linter.js";
import { emitSingleSourceFileEffect } from "./ts2lean.js";

export interface WatchOptions {
  readonly cwd: string;
  readonly verifiedDir: string;
  readonly outDir: string;
  readonly modulePrefix: string;
  readonly tsconfig: string;
  readonly lakeDir: string;
  readonly dialect?: DialectId;
  readonly features?: ReadonlyArray<FeatureId>;
}

/**
 * Standalone `felsen watch` mode (zero Vite dependency):
 * Watches `src/verified/` for `.ts` and `.lean` edits, runs incremental
 * `ts.Program` lint + emit (~10ms), and verifies proofs via persistent `lake serve` (~200ms).
 */
export async function startWatchMode(opts: WatchOptions): Promise<void> {
  const verifiedDir = path.resolve(opts.cwd, opts.verifiedDir);
  const outDir = path.resolve(opts.cwd, opts.outDir);
  const lakeCwd = path.resolve(opts.cwd, opts.lakeDir);

  const dtsCache = new Map<string, ts.SourceFile>();
  const parsedConfig = Effect.runSync(parseTsConfigEffect(opts.cwd, opts.tsconfig));
  const host = ts.createCompilerHost(parsedConfig.options);
  const origGetSourceFile = host.getSourceFile.bind(host);
  host.getSourceFile = (fileName, langVersion, onError, shouldCreateNew) => {
    if (fileName.endsWith(".d.ts")) {
      const cached = dtsCache.get(fileName);
      if (cached) return cached;
      const sf = origGetSourceFile(fileName, langVersion, onError, shouldCreateNew);
      if (sf) dtsCache.set(fileName, sf);
      return sf;
    }
    return origGetSourceFile(fileName, langVersion, onError, shouldCreateNew);
  };

  let oldProgram: ts.Program | undefined;
  const lsp = new LakeLspClient(lakeCwd);

  process.stdout.write(`[felsen watch] Starting persistent lake serve in ${lakeCwd}...\n`);
  await lsp.start();
  process.stdout.write(`[felsen watch] Watching ${path.relative(opts.cwd, verifiedDir)} (Ctrl+C to stop)\n`);

  const handleFile = async (fileName: string): Promise<void> => {
    const resolved = path.join(verifiedDir, fileName);
    if (!fs.existsSync(resolved)) return;

    if (resolved.endsWith(".ts")) {
      const t0 = performance.now();
      const program = ts.createProgram(parsedConfig.fileNames, parsedConfig.options, host, oldProgram);
      oldProgram = program;
      const sf = program.getSourceFile(resolved);
      if (!sf) return;

      const checker = program.getTypeChecker();
      const emitOptions = resolveDialectEmitOptions(opts.dialect ?? "effect", {
        modulePrefix: opts.modulePrefix,
        ...(opts.features ? { features: opts.features } : {}),
      });
      const emitOutcome = Effect.runSync(
        Effect.gen(function* () {
          yield* lintSourceFileEffect(sf, checker, verifiedDir, {
            ...(opts.dialect ? { dialect: opts.dialect } : {}),
            ...(opts.features ? { features: opts.features } : {}),
          });
          return yield* emitSingleSourceFileEffect(sf, checker, outDir, emitOptions);
        }).pipe(
          Effect.match({
            onFailure: (err) => ({ ok: false as const, err }),
            onSuccess: (res) => ({ ok: true as const, res }),
          }),
        ),
      );

      if (!emitOutcome.ok) {
        process.stderr.write(`[felsen watch] Error (${emitOutcome.err._tag})\n`);
        return;
      }

      if (emitOutcome.res.changed) {
        const emitMs = Math.round(performance.now() - t0);
        process.stdout.write(
          `[felsen watch] Emitted ${emitOutcome.res.moduleName} (${emitMs}ms)\n`,
        );
        const check = await lsp.checkFile(emitOutcome.res.leanFile, emitOutcome.res.content);
        if (check.ok) {
          process.stdout.write(
            `[felsen watch] ✓ ${path.basename(emitOutcome.res.leanFile)} verified (${check.elapsedMs}ms)\n`,
          );
        } else {
          const parsed = parseLeanProofFailure(check.output);
          const goalSummary = parsed
            .filter((d) => d.goal !== undefined)
            .map((d) => `  line ${d.line}: unsolved goal ⊢ ${d.goal}`)
            .join("\n");
          process.stderr.write(
            `[felsen watch] ✗ ${path.basename(emitOutcome.res.leanFile)} failed (${check.elapsedMs}ms):\n${check.output}${goalSummary ? `\n[felsen watch] Failing goal(s):\n${goalSummary}\n` : "\n"}`,
          );
        }
      }
    } else if (resolved.endsWith(".lean")) {
      const content = fs.readFileSync(resolved, "utf8");
      const check = await lsp.checkFile(resolved, content);
      if (check.ok) {
        process.stdout.write(
          `[felsen watch] ✓ ${path.basename(resolved)} verified (${check.elapsedMs}ms)\n`,
        );
      } else {
        process.stderr.write(
          `[felsen watch] ✗ ${path.basename(resolved)} failed (${check.elapsedMs}ms):\n${check.output}\n`,
        );
      }
    }
  };

  const watcher = fs.watch(verifiedDir, (_event, fileName) => {
    if (fileName) {
      void handleFile(fileName);
    }
  });

  const shutdown = (): void => {
    watcher.close();
    lsp.dispose();
    process.exit(0);
  };
  process.on("SIGINT", shutdown);
  process.on("SIGTERM", shutdown);
}
