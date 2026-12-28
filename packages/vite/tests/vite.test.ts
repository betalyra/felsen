import { EventEmitter } from "node:events";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { afterEach, describe, expect, it, vi } from "vitest";
import { effectLean, type ViteServerLike } from "../src/index.js";

const tempDirs: Array<string> = [];

function makeTempProject(tsCode: string): { root: string; verifiedFile: string; proofFile: string } {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "effect-lean-vite-"));
  tempDirs.push(root);

  const verifiedDir = path.join(root, "src", "verified");
  fs.mkdirSync(verifiedDir, { recursive: true });

  fs.writeFileSync(
    path.join(root, "tsconfig.json"),
    JSON.stringify({
      compilerOptions: {
        target: "ES2023",
        module: "NodeNext",
        moduleResolution: "NodeNext",
        strict: true,
        noEmit: true,
      },
      include: ["src/**/*.ts"],
    }),
    "utf8",
  );

  const verifiedFile = path.join(verifiedDir, "counter.ts");
  fs.writeFileSync(verifiedFile, tsCode, "utf8");

  const proofFile = path.join(verifiedDir, "CounterProofs.lean");
  fs.writeFileSync(proofFile, "import Generated.Counter\n", "utf8");

  return { root, verifiedFile, proofFile };
}

function makeFakeServer(root: string): {
  server: ViteServerLike;
  emitter: EventEmitter;
  wsErrors: Array<string>;
  watched: Array<string>;
} {
  const emitter = new EventEmitter();
  const wsErrors: Array<string> = [];
  const watched: Array<string> = [];

  const server: ViteServerLike = {
    config: {
      root,
      logger: {
        info: () => {},
        warn: () => {},
        error: () => {},
      },
    },
    watcher: {
      add: (p) => {
        if (Array.isArray(p)) watched.push(...p);
        else watched.push(p as string);
      },
      on: (event, listener) => {
        emitter.on(event, listener);
      },
    },
    ws: {
      send: (payload) => {
        wsErrors.push(payload.err.message);
      },
    },
  };

  return { server, emitter, wsErrors, watched };
}

afterEach(() => {
  while (tempDirs.length > 0) {
    const dir = tempDirs.pop()!;
    fs.rmSync(dir, { recursive: true, force: true });
  }
});

describe("effect-lean/vite plugin", () => {
  it("emits Lean code and runs Lake on buildStart", async () => {
    const { root } = makeTempProject(`
      export function double(n: bigint): bigint {
        return n + n;
      }
    `);

    const lakeRunner = vi.fn(async () => ({ ok: true, output: "Build completed" }));
    const plugin = effectLean({ lakeRunner });

    plugin.configResolved?.({
      root,
      command: "build",
      logger: { info: () => {}, warn: () => {}, error: () => {} },
    });

    await plugin.buildStart?.();

    const emittedPath = path.join(root, ".effect-lean", "Generated", "Counter.lean");
    expect(fs.existsSync(emittedPath)).toBe(true);
    expect(fs.readFileSync(emittedPath, "utf8")).toContain("def double (n : Int) : Int :=");
    expect(lakeRunner).toHaveBeenCalledTimes(1);
  });

  it("throws on lint violation or Lean proof failure during `vite build`", async () => {
    const { root } = makeTempProject(`
      export function bad(n: number): number {
        return n + 1;
      }
    `);

    const lakeRunner = vi.fn(async () => ({ ok: true, output: "" }));
    const plugin = effectLean({ lakeRunner });
    plugin.configResolved?.({
      root,
      command: "build",
      logger: { info: () => {}, warn: () => {}, error: () => {} },
    });

    await expect(plugin.buildStart?.()).rejects.toThrow(/Verifiable subset lint failed/);
    expect(lakeRunner).not.toHaveBeenCalled();
  });

  it("watches .ts and collocated .lean files in dev mode and skips Lake when emit is unchanged", async () => {
    const { root, verifiedFile, proofFile } = makeTempProject(`
      export function inc(n: bigint): bigint {
        return n + 1n;
      }
    `);

    const lakeRunner = vi.fn(async () => ({ ok: true, output: "" }));
    const plugin = effectLean({ lakeRunner });
    const { server, emitter, watched } = makeFakeServer(root);

    plugin.configResolved?.({
      root,
      command: "serve",
      logger: server.config.logger,
    });
    plugin.configureServer?.(server);
    await plugin.buildStart?.();

    expect(watched).toContain(path.join(root, "src", "verified"));
    expect(lakeRunner).toHaveBeenCalledTimes(1);

    // Triggering change with identical TS output should NOT re-run Lake
    emitter.emit("change", verifiedFile);
    await new Promise((r) => setTimeout(r, 50));
    expect(lakeRunner).toHaveBeenCalledTimes(1);

    // Editing TS semantics re-emits and triggers targeted Lake build
    fs.writeFileSync(
      verifiedFile,
      `
      export function inc(n: bigint): bigint {
        return n + 2n;
      }
      `,
      "utf8",
    );
    emitter.emit("change", verifiedFile);
    await new Promise((r) => setTimeout(r, 50));
    expect(lakeRunner).toHaveBeenCalledTimes(2);
    expect(lakeRunner).toHaveBeenLastCalledWith(root, ["CounterProofs"], expect.any(AbortSignal));

    // Editing collocated .lean proof triggers targeted Lake build directly
    emitter.emit("change", proofFile);
    await new Promise((r) => setTimeout(r, 50));
    expect(lakeRunner).toHaveBeenCalledTimes(3);
    expect(lakeRunner).toHaveBeenLastCalledWith(root, ["CounterProofs"], expect.any(AbortSignal));
  });

  it("cancels stale in-flight Lake runs on rapid edits and pushes errors to Vite HMR overlay", async () => {
    const { root, proofFile } = makeTempProject(`
      export function id(n: bigint): bigint {
        return n;
      }
    `);

    let concurrent = 0;
    let maxConcurrent = 0;
    let abortedCount = 0;
    let calls = 0;

    const lakeRunner = vi.fn(async (_cwd: string, _targets?: ReadonlyArray<string>, signal?: AbortSignal) => {
      calls += 1;
      const myCall = calls;
      concurrent += 1;
      maxConcurrent = Math.max(maxConcurrent, concurrent);

      const aborted = await new Promise<boolean>((resolve) => {
        const timer = setTimeout(() => resolve(false), 40);
        signal?.addEventListener(
          "abort",
          () => {
            clearTimeout(timer);
            abortedCount += 1;
            resolve(true);
          },
          { once: true },
        );
      });

      concurrent -= 1;
      if (aborted) return { ok: true, output: "", aborted: true };
      return myCall === 1
        ? { ok: true, output: "" }
        : { ok: false, output: "error: proof failed" };
    });

    const plugin = effectLean({ lakeRunner });
    const { server, emitter, wsErrors } = makeFakeServer(root);

    plugin.configResolved?.({
      root,
      command: "serve",
      logger: server.config.logger,
    });
    plugin.configureServer?.(server);
    await plugin.buildStart?.();

    // Fire 3 rapid proof edits while Lake is running
    emitter.emit("change", proofFile);
    emitter.emit("change", proofFile);
    emitter.emit("change", proofFile);

    await new Promise((r) => setTimeout(r, 150));

    expect(maxConcurrent).toBe(1);
    expect(abortedCount).toBeGreaterThanOrEqual(1);
    expect(wsErrors.some((m) => m.includes("proof failed"))).toBe(true);
  });

  it("splices generated Lean code directly into collocated proof file markers for instant LSP reload", async () => {
    const { root, proofFile } = makeTempProject(`
      export function triple(n: bigint): bigint {
        return n + n + n;
      }
    `);

    fs.writeFileSync(
      proofFile,
      [
        "import EffectLean.Prelude",
        "",
        "/- BEGIN GENERATED: counter.ts -/",
        "-- stale",
        "/- END GENERATED: counter.ts -/",
        "",
        "-- hand-written proof stays untouched",
        "theorem keep_me : True := trivial",
        "",
      ].join("\n"),
      "utf8",
    );

    const lakeRunner = vi.fn(async () => ({ ok: true, output: "" }));
    const plugin = effectLean({ lakeRunner });
    plugin.configResolved?.({
      root,
      command: "build",
      logger: { info: () => {}, warn: () => {}, error: () => {} },
    });

    await plugin.buildStart?.();

    const updated = fs.readFileSync(proofFile, "utf8");
    expect(updated).toContain("def triple (n : Int) : Int :=");
    expect(updated).toContain("theorem keep_me : True := trivial");
    expect(updated).not.toContain("-- stale");
  });
});
