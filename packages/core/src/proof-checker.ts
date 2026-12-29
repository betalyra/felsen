import { spawnSync } from "node:child_process";
import fs from "node:fs";
import path from "node:path";
import { Effect } from "effect";
import { FileSystemError } from "./errors.js";

export interface ProofViolation {
  readonly file: string;
  readonly line: number;
  readonly reason: string;
}

export interface ProofCheckSummary {
  readonly filesChecked: number;
  readonly theoremsChecked: number;
  readonly violations: ReadonlyArray<ProofViolation>;
}

const STANDARD_LEAN_AXIOMS = new Set(["propext", "Classical.choice", "Quot.sound"]);

function isAllowedAxiom(axiomName: string): boolean {
  if (STANDARD_LEAN_AXIOMS.has(axiomName)) return true;
  // Lean 4's built-in `Std.Tactic.BVDecide` emits a verified LRAT reflection axiom `._native.bv_decide.ax_*`
  if (axiomName.includes("._native.bv_decide.ax_")) return true;
  return false;
}

const FORBIDDEN_PATTERNS: ReadonlyArray<{ readonly regex: RegExp; readonly reason: string }> = [
  { regex: /\bsorry\b/, reason: "Contains forbidden `sorry` placeholder" },
  { regex: /\badmit\b/, reason: "Contains forbidden `admit` tactic" },
  { regex: /\bnative_decide\b/, reason: "Contains forbidden `native_decide` (bypasses Lean kernel verification)" },
  { regex: /@\[[^\]]*\b(?:implemented_by|extern)\b/, reason: "Uses `@[implemented_by]` / `@[extern]` which bypasses Lean kernel semantics" },
  { regex: /^\s*axiom\b/, reason: "Declares custom `axiom` (use a Lean `class`/`structure` + model instance instead)" },
  { regex: /\bunsafe\b/, reason: "Uses `unsafe` declaration" },
];

function escapeRegExp(str: string): string {
  return str.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
}

function stripLeanComments(source: string): string {
  // Properly handle Lean 4 nested block comments `/- ... -/` and line comments `-- ...`
  // while preserving line numbers (`\n`).
  let out = "";
  let i = 0;
  let depth = 0;
  while (i < source.length) {
    const ch = source[i]!;
    const next = source[i + 1];
    if (depth === 0 && ch === "-" && next === "-") {
      while (i < source.length && source[i] !== "\n") {
        i += 1;
      }
      continue;
    }
    if (ch === "/" && next === "-") {
      depth += 1;
      out += "  ";
      i += 2;
      continue;
    }
    if (depth > 0 && ch === "-" && next === "/") {
      depth -= 1;
      out += "  ";
      i += 2;
      continue;
    }
    if (depth > 0) {
      out += ch === "\n" ? "\n" : " ";
      i += 1;
      continue;
    }
    out += ch;
    i += 1;
  }
  return out;
}

export function scanLeanFileForForbiddenTokens(
  filePath: string,
  content: string,
): { readonly theorems: ReadonlyArray<string>; readonly violations: ReadonlyArray<ProofViolation> } {
  const cleaned = stripLeanComments(content);
  const lines = cleaned.split("\n");
  const violations: Array<ProofViolation> = [];
  const theorems: Array<string> = [];
  const nsStack: Array<string> = [];

  lines.forEach((line, idx) => {
    FORBIDDEN_PATTERNS.forEach(({ regex, reason }) => {
      if (regex.test(line)) {
        violations.push({ file: filePath, line: idx + 1, reason });
      }
    });

    const nsOpen = /^\s*namespace\s+([A-Za-z0-9_.]+)/.exec(line);
    if (nsOpen?.[1]) {
      nsStack.push(nsOpen[1]);
    } else {
      const nsClose = /^\s*end\s+([A-Za-z0-9_.]+)/.exec(line);
      if (nsClose?.[1] && nsStack.length > 0 && nsStack[nsStack.length - 1] === nsClose[1]) {
        nsStack.pop();
      }
    }

    const thmMatch = /^\s*(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)/.exec(line);
    if (thmMatch?.[1]) {
      const isPrivate = /^\s*private\s+/.test(line);
      const fqName = nsStack.length > 0 ? `${nsStack.join(".")}.${thmMatch[1]}` : thmMatch[1];
      theorems.push(isPrivate ? `__private__:${fqName}` : fqName);
    }
  });

  return { theorems, violations };
}

function collectLeanFiles(dir: string): ReadonlyArray<string> {
  if (!fs.existsSync(dir)) return [];
  return fs.readdirSync(dir, { withFileTypes: true }).flatMap((entry) => {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      if (entry.name === ".lake" || entry.name === "node_modules") return [];
      return collectLeanFiles(full);
    }
    return entry.name.endsWith(".lean") ? [full] : [];
  });
}

export function parseAxiomCheckOutput(
  stdout: string,
): ReadonlyArray<{ readonly theoremName: string; readonly forbiddenAxioms: ReadonlyArray<string> }> {
  const results: Array<{ theoremName: string; forbiddenAxioms: ReadonlyArray<string> }> = [];
  const regex = /^'([^']+)' depends on axioms: \[([^\]]*)\]/gm;
  let match = regex.exec(stdout);
  while (match !== null) {
    const theoremName = match[1]!;
    const axioms = match[2]!
      .split(",")
      .map((s) => s.trim())
      .filter(Boolean);
    const forbiddenAxioms = axioms.filter((a) => !isAllowedAxiom(a));
    if (forbiddenAxioms.length > 0) {
      results.push({ theoremName, forbiddenAxioms });
    }
    match = regex.exec(stdout);
  }
  return results;
}

export const checkProofsIntegrityEffect = Effect.fn("felsen.checkProofs")(function* (opts: {
  readonly proofDir: string;
  readonly lakeDir?: string;
  readonly verifyKernelAxioms?: boolean;
}): Effect.fn.Return<ProofCheckSummary, FileSystemError> {
  const leanFiles = collectLeanFiles(opts.proofDir);

  const fileScans = yield* Effect.forEach(leanFiles, (file) =>
    Effect.try({
      try: () => ({
        file,
        ...scanLeanFileForForbiddenTokens(file, fs.readFileSync(file, "utf8")),
      }),
      catch: (err) =>
        new FileSystemError({
          path: file,
          operation: "read",
          message: err instanceof Error ? err.message : String(err),
        }),
    }),
  );

  const staticViolations = fileScans.flatMap((s) => s.violations);
  const totalTheorems = fileScans.reduce((acc, s) => acc + s.theorems.length, 0);

  if (staticViolations.length > 0 || !opts.verifyKernelAxioms || !opts.lakeDir) {
    return {
      filesChecked: leanFiles.length,
      theoremsChecked: totalTheorems,
      violations: staticViolations,
    };
  }

  // Optional kernel-level `#print axioms` verification via `lake env lean --stdin`
  const kernelViolations: Array<ProofViolation> = [];
  for (const scan of fileScans) {
    if (scan.theorems.length === 0) continue;
    const relNoExt = path.relative(opts.lakeDir, scan.file).replace(/\.lean$/, "");
    const dottedCandidate = relNoExt.split(path.sep).join(".");
    const baseCandidate = path.basename(scan.file, ".lean");
    const oleanRoot = path.join(opts.lakeDir, ".lake", "build", "lib", "lean");
    const modName = fs.existsSync(path.join(oleanRoot, `${relNoExt}.olean`))
      ? dottedCandidate
      : baseCandidate;
    const publicTheorems = scan.theorems.filter((t) => !t.startsWith("__private__:"));
    if (publicTheorems.length === 0) continue;

    const snippet = [
      `import ${modName}`,
      ...publicTheorems.map((t) => `#print axioms ${t}`),
    ].join("\n");

    const res = spawnSync("lake", ["env", "lean", "--stdin"], {
      cwd: opts.lakeDir,
      input: snippet,
      encoding: "utf8",
    });

    if (res.error || res.status !== 0) {
      const detail = res.error
        ? res.error.message
        : (res.stderr || res.stdout || `exit code ${res.status ?? "unknown"}`).trim();
      kernelViolations.push({
        file: scan.file,
        line: 1,
        reason: `Kernel axiom verification failed for module '${modName}' (fail-closed): ${detail}`,
      });
      continue;
    }

    const badAxioms = parseAxiomCheckOutput(res.stdout);
    badAxioms.forEach((b) => {
      kernelViolations.push({
        file: scan.file,
        line: 1,
        reason: `Theorem '${b.theoremName}' depends on non-standard axiom(s): ${b.forbiddenAxioms.join(", ")}`,
      });
    });
  }

  return {
    filesChecked: leanFiles.length,
    theoremsChecked: totalTheorems,
    violations: [...staticViolations, ...kernelViolations],
  };
});

export interface TheoremCoverageReport {
  readonly covered: ReadonlyArray<string>;
  readonly uncovered: ReadonlyArray<string>;
}

/**
 * Verifies that the inline `BEGIN/END GENERATED` block in a collocated `*Proofs.lean` file
 * matches a freshly emitted Lean namespace block byte-for-byte (detects staleness or hand-tampering).
 */
export function checkGeneratedBlockTamper(
  proofPath: string,
  proofContent: string,
  tsBaseName: string,
  freshNamespaceBlock: string,
): ProofViolation | undefined {
  const beginMarker = `/- BEGIN GENERATED: ${tsBaseName} -/`;
  const endMarker = `/- END GENERATED: ${tsBaseName} -/`;
  const beginIdx = proofContent.indexOf(beginMarker);
  const endIdx = proofContent.indexOf(endMarker);
  if (beginIdx === -1 || endIdx === -1 || endIdx <= beginIdx) {
    return undefined;
  }
  const actual = proofContent.slice(beginIdx + beginMarker.length, endIdx).trim();
  const expected = freshNamespaceBlock.trim();
  if (actual !== expected) {
    const line = proofContent.slice(0, beginIdx).split("\n").length;
    return {
      file: proofPath,
      line,
      reason: `Generated Lean block for ${tsBaseName} is stale or hand-tampered (re-run felsen emit).`,
    };
  }
  return undefined;
}

/**
 * Computes which exported TypeScript symbols are referenced in hand-written Lean proofs
 * (outside the `BEGIN/END GENERATED` block and comments).
 */
export function computeTheoremCoverage(
  exportedSymbols: ReadonlyArray<string>,
  proofContent: string,
): TheoremCoverageReport {
  const withoutGenerated = proofContent.replace(
    /\/- BEGIN GENERATED:[^-]+-\/[\s\S]*?\/- END GENERATED:[^-]+-\//g,
    "",
  );
  const cleaned = stripLeanComments(withoutGenerated);
  const covered: Array<string> = [];
  const uncovered: Array<string> = [];
  for (const sym of exportedSymbols) {
    const re = new RegExp(`\\b${escapeRegExp(sym)}\\b`);
    if (re.test(cleaned)) {
      covered.push(sym);
    } else {
      uncovered.push(sym);
    }
  }
  return { covered, uncovered };
}
