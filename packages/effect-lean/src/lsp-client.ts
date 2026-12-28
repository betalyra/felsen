import { type ChildProcess, spawn } from "node:child_process";
import { pathToFileURL } from "node:url";

export interface LspDiagnostic {
  readonly line: number;
  readonly column: number;
  readonly severity: number;
  readonly message: string;
}

export interface LspCheckResult {
  readonly ok: boolean;
  readonly diagnostics: ReadonlyArray<LspDiagnostic>;
  readonly output: string;
  readonly elapsedMs: number;
}

interface JsonRpcMessage {
  readonly jsonrpc?: string;
  readonly id?: number;
  readonly method?: string;
  readonly params?: Record<string, unknown>;
  readonly result?: unknown;
  readonly error?: { readonly code: number; readonly message: string };
}

interface PendingCheck {
  readonly uri: string;
  readonly startedAt: number;
  readonly resolve: (result: LspCheckResult) => void;
  readonly timer: ReturnType<typeof setTimeout>;
}

/**
 * Persistent JSON-RPC LSP client talking directly to `lake serve` over stdio
 * (`Content-Length` framing). Keeps Lean's environment warm across saves for
 * sub-200ms incremental proof verification during `vite dev`.
 */
export class LakeLspClient {
  private child: ChildProcess | undefined;
  private buffer: Buffer = Buffer.alloc(0);
  private nextId = 1;
  private initialized = false;
  private initPromise: Promise<void> | undefined;
  private readonly openedVersions = new Map<string, number>();
  private readonly latestDiagnostics = new Map<string, ReadonlyArray<LspDiagnostic>>();
  private readonly pendingRequests = new Map<number, (msg: JsonRpcMessage) => void>();
  private readonly pendingChecks = new Map<string, PendingCheck>();

  constructor(
    private readonly cwd: string,
    private readonly timeoutMs = 15_000,
  ) {}

  async start(): Promise<void> {
    if (this.initialized) return;
    if (this.initPromise) return this.initPromise;

    this.initPromise = this.spawnAndInitialize();
    return this.initPromise;
  }

  private async spawnAndInitialize(): Promise<void> {
    const child = spawn("lake", ["serve"], {
      cwd: this.cwd,
      stdio: ["pipe", "pipe", "pipe"],
    });
    this.child = child;

    child.stdout?.on("data", (chunk: Buffer) => {
      this.handleStdout(chunk);
    });

    child.on("exit", () => {
      this.initialized = false;
      this.initPromise = undefined;
      this.child = undefined;
      for (const [, check] of this.pendingChecks) {
        clearTimeout(check.timer);
        check.resolve({
          ok: false,
          diagnostics: [],
          output: "lake serve exited unexpectedly",
          elapsedMs: Math.round(performance.now() - check.startedAt),
        });
      }
      this.pendingChecks.clear();
    });

    const rootUri = pathToFileURL(this.cwd).toString();
    await this.sendRequest("initialize", {
      processId: process.pid,
      rootUri,
      capabilities: {
        textDocument: {
          publishDiagnostics: {},
        },
      },
    });

    this.sendNotification("initialized", {});
    this.initialized = true;
  }

  async checkFile(filePath: string, content: string): Promise<LspCheckResult> {
    await this.start();

    const uri = pathToFileURL(filePath).toString();
    const startedAt = performance.now();

    // Cancel any previous pending check for this same file
    const prev = this.pendingChecks.get(uri);
    if (prev) {
      clearTimeout(prev.timer);
      prev.resolve({
        ok: true,
        diagnostics: [],
        output: "",
        elapsedMs: Math.round(performance.now() - prev.startedAt),
      });
      this.pendingChecks.delete(uri);
    }

    this.latestDiagnostics.set(uri, []);

    const prevVersion = this.openedVersions.get(uri);
    if (prevVersion === undefined) {
      this.openedVersions.set(uri, 1);
      this.sendNotification("textDocument/didOpen", {
        textDocument: {
          uri,
          languageId: "lean4",
          version: 1,
          text: content,
        },
      });
    } else {
      const nextVersion = prevVersion + 1;
      this.openedVersions.set(uri, nextVersion);
      this.sendNotification("textDocument/didChange", {
        textDocument: { uri, version: nextVersion },
        contentChanges: [{ text: content }],
      });
    }

    return new Promise<LspCheckResult>((resolve) => {
      const timer = setTimeout(() => {
        this.pendingChecks.delete(uri);
        resolve(this.buildResult(uri, startedAt));
      }, this.timeoutMs);

      this.pendingChecks.set(uri, { uri, startedAt, resolve, timer });
    });
  }

  dispose(): void {
    for (const [, check] of this.pendingChecks) {
      clearTimeout(check.timer);
    }
    this.pendingChecks.clear();
    if (this.child) {
      try {
        this.sendNotification("exit", {});
      } catch {
        // ignore write errors during shutdown
      }
      this.child.kill("SIGTERM");
      this.child = undefined;
    }
    this.initialized = false;
    this.initPromise = undefined;
  }

  private buildResult(uri: string, startedAt: number): LspCheckResult {
    const diagnostics = this.latestDiagnostics.get(uri) ?? [];
    const errors = diagnostics.filter((d) => d.severity === 1);
    const output = errors
      .map((d) => `line ${d.line}:${d.column}: ${d.message}`)
      .join("\n");
    return {
      ok: errors.length === 0,
      diagnostics,
      output,
      elapsedMs: Math.round(performance.now() - startedAt),
    };
  }

  private sendMessage(payload: Record<string, unknown>): void {
    const body = Buffer.from(JSON.stringify({ jsonrpc: "2.0", ...payload }), "utf8");
    const header = Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, "utf8");
    this.child?.stdin?.write(Buffer.concat([header, body]));
  }

  private sendNotification(method: string, params: Record<string, unknown>): void {
    this.sendMessage({ method, params });
  }

  private sendRequest(method: string, params: Record<string, unknown>): Promise<JsonRpcMessage> {
    const id = this.nextId;
    this.nextId += 1;
    return new Promise((resolve) => {
      this.pendingRequests.set(id, resolve);
      this.sendMessage({ id, method, params });
    });
  }

  private handleStdout(chunk: Buffer): void {
    this.buffer = Buffer.concat([this.buffer, chunk]);

    for (;;) {
      const headerEnd = this.buffer.indexOf("\r\n\r\n");
      if (headerEnd === -1) return;

      const headerStr = this.buffer.subarray(0, headerEnd).toString("ascii");
      const match = /Content-Length:\s*(\d+)/i.exec(headerStr);
      if (!match) {
        this.buffer = this.buffer.subarray(headerEnd + 4);
        continue;
      }

      const contentLength = Number(match[1]);
      const bodyStart = headerEnd + 4;
      if (this.buffer.length < bodyStart + contentLength) return;

      const bodyStr = this.buffer.subarray(bodyStart, bodyStart + contentLength).toString("utf8");
      this.buffer = this.buffer.subarray(bodyStart + contentLength);

      try {
        const msg = JSON.parse(bodyStr) as JsonRpcMessage;
        this.dispatchMessage(msg);
      } catch {
        // Ignore malformed frame
      }
    }
  }

  private dispatchMessage(msg: JsonRpcMessage): void {
    if (msg.id !== undefined && msg.method === undefined) {
      const cb = this.pendingRequests.get(msg.id);
      if (cb) {
        this.pendingRequests.delete(msg.id);
        cb(msg);
      }
      return;
    }

    if (msg.method === "textDocument/publishDiagnostics" && msg.params) {
      const uri = msg.params["uri"];
      const rawDiags = msg.params["diagnostics"];
      if (typeof uri === "string" && Array.isArray(rawDiags)) {
        const parsed: ReadonlyArray<LspDiagnostic> = rawDiags.map((d: Record<string, unknown>) => {
          const range = (d["range"] as Record<string, Record<string, number>> | undefined) ?? {};
          const start = range["start"] ?? { line: 0, character: 0 };
          return {
            line: (start["line"] ?? 0) + 1,
            column: (start["character"] ?? 0) + 1,
            severity: typeof d["severity"] === "number" ? d["severity"] : 1,
            message: typeof d["message"] === "string" ? d["message"] : String(d["message"] ?? ""),
          };
        });
        this.latestDiagnostics.set(uri, parsed);
      }
      return;
    }

    if (msg.method === "$/lean/fileProgress" && msg.params) {
      const textDoc = msg.params["textDocument"] as Record<string, unknown> | undefined;
      const uri = textDoc?.["uri"];
      const processing = msg.params["processing"];
      if (typeof uri === "string" && Array.isArray(processing) && processing.length === 0) {
        const pending = this.pendingChecks.get(uri);
        if (pending) {
          clearTimeout(pending.timer);
          this.pendingChecks.delete(uri);
          // Give Lean one micro-tick for any trailing publishDiagnostics frame
          setTimeout(() => {
            pending.resolve(this.buildResult(uri, pending.startedAt));
          }, 10);
        }
      }
    }
  }
}
