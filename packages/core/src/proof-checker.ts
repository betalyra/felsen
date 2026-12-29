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

const FORBIDDEN_PATTERNS: ReadonlyArray<{ readonly regex: RegExp; readonly reason: string }> = [
  { regex: /\bsorry\b/, reason: "Contains forbidden `sorry` placeholder" },
  { regex: /\badmit\b/, reason: "Contains forbidden `admit` tactic" },
  { regex: /^\s*axiom\b/, reason: "Declares custom `axiom` (use a Lean `class`/`structure` + model instance instead)" },
  { regex: /\bunsafe\b/, reason: "Uses `unsafe` declaration" },
];

function stripLeanComments(source: string): string {
  // Remove block comments `/- ... -/` (non-nested) and line comments `-- ...`
  return source
    .replace(/\/-[\s\S]*?-\//g, (match) => match.replace(/[^\n]/g, " "))
    .replace(/--[^\n]*/g, "");
}

export function scanLeanFileForForbiddenTokens(
  filePath: string,
  content: string,
): { readonly theorems: ReadonlyArray<string>; readonly violations: ReadonlyArray<ProofViolation> } {
  const cleaned = stripLeanComments(content);
  const lines = cleaned.split("\n");
  const violations: Array<ProofViolation> = [];
  const theorems: Array<string> = [];

  lines.forEach((line, idx) => {
    FORBIDDEN_PATTERNS.forEach(({ regex, reason }) => {
      if (regex.test(line)) {
        violations.push({ file: filePath, line: idx + 1, reason });
      }
    });

    const thmMatch = /^\s*(?:private\s+)?(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_']*)/.exec(line);
    if (thmMatch?.[1]) {
      theorems.push(thmMatch[1]);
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
    const forbiddenAxioms = axioms.filter((a) => !STANDARD_LEAN_AXIOMS.has(a));
    if (forbiddenAxioms.length > 0) {
      results.push({ theoremName, forbiddenAxioms });
    }
    match = regex.exec(stdout);
  }
  return results;
}

export const checkProofsIntegrityEffect = Effect.fn("effect-lean.checkProofs")(function* (opts: {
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
    const content = fs.readFileSync(scan.file, "utf8");
    const nsMatch = /^\s*namespace\s+([A-Za-z0-9_.]+)/m.exec(content);
    const modName = path.basename(scan.file, ".lean");
    const nsPrefix = nsMatch?.[1] ? `${nsMatch[1]}.` : "";
    const publicTheorems = scan.theorems.filter(
      (t) => !new RegExp(`^\\s*private\\s+(?:theorem|lemma)\\s+${t}\\b`, "m").test(content),
    );
    if (publicTheorems.length === 0) continue;

    const snippet = [
      `import ${modName}`,
      ...publicTheorems.map((t) => `#print axioms ${nsPrefix}${t}`),
    ].join("\n");

    const res = spawnSync("lake", ["env", "lean", "--stdin"], {
      cwd: opts.lakeDir,
      input: snippet,
      encoding: "utf8",
    });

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
      reason: `Generated Lean block for ${tsBaseName} is stale or hand-tampered (re-run tslean emit).`,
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
    const re = new RegExp(`\\b${sym}\\b`);
    if (re.test(cleaned)) {
      covered.push(sym);
    } else {
      uncovered.push(sym);
    }
  }
  return { covered, uncovered };
}
