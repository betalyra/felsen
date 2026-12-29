import { type Effect } from "effect";
import ts from "typescript";
import { UnsupportedSyntaxError } from "../errors.js";
import type { FeatureId } from "../features.js";

export interface LoweringPluginHelpers {
  readonly emitExpr: (expr: ts.Expression, ctx: EmitContext) => EmitEffect<string>;
  readonly wrapArg: (lean: string) => string;
}

export interface LoweringPlugin {
  readonly name: string;
  readonly extraImports?: ReadonlyArray<string>;
  /** Override the Lean type emitted for TS `number` (defaults to `"Int"` when unset). */
  readonly numberType?: string;
  readonly lowerCall?: (
    expr: ts.CallExpression,
    ctx: EmitContext,
    helpers: LoweringPluginHelpers,
  ) => EmitEffect<string | undefined>;
  readonly lowerClass?: (
    stmt: ts.ClassDeclaration,
    ctx: EmitContext,
  ) => EmitEffect<string | undefined>;
}

export interface EmitOptions {
  /** Root namespace prefix for generated Lean modules (default: "Generated") */
  readonly modulePrefix?: string;
  /** Lean prelude module to import (default: "FelsenEffect.Prelude") */
  readonly preludeModule?: string;
  /** Lean namespace opened from the prelude (default: "FelsenEffect") */
  readonly preludeNamespace?: string;
  /** Optional allowlist of exported symbol names to emit (selective extraction). */
  readonly symbols?: ReadonlySet<string>;
  /** Follow `export const f = internal.f` re-exports into their defining local TS files. */
  readonly followReexports?: boolean;
  /** Opt-in toolchain features (e.g. `["float"]` for FloatLib-backed `number` verification). */
  readonly features?: ReadonlyArray<FeatureId>;
  /** Optional dialect lowering plugins (e.g. Effect Core concurrency/STM/Stream lowering). */
  readonly plugins?: ReadonlyArray<LoweringPlugin>;
}

export interface EmitResult {
  readonly sourceFile: string;
  readonly leanFile: string;
  readonly moduleName: string;
  readonly content: string;
  readonly changed: boolean;
}

export interface VariantField {
  readonly name: string;
  readonly leanType: string;
}

export interface UnionVariant {
  readonly tag: string;
  readonly fields: ReadonlyArray<VariantField>;
}

export interface UnionInfo {
  readonly typeName: string;
  readonly typeParams?: ReadonlyArray<string>;
  readonly variants: ReadonlyMap<string, UnionVariant>;
}

export interface StructInfo {
  readonly typeName: string;
  readonly typeParams?: ReadonlyArray<string>;
  readonly fields: ReadonlyArray<VariantField>;
  readonly hasFunctionField: boolean;
}

export interface EmitContext {
  readonly sourceFile: ts.SourceFile;
  readonly checker: ts.TypeChecker;
  readonly unions: ReadonlyMap<string, UnionInfo>;
  readonly structs: ReadonlyMap<string, StructInfo>;
  readonly serviceTags: ReadonlyMap<string, string>;
  readonly serviceProjections: ReadonlyMap<string, string>;
  readonly fieldRewrites: ReadonlyMap<string, string>;
  readonly inGenerator: boolean;
  readonly effectMode: "pure" | "except" | "effectM";
  readonly errorTypeName?: string;
  readonly valueTypeName?: string;
  readonly plugins?: ReadonlyArray<LoweringPlugin>;
}

export type EmitEffect<A> = Effect.Effect<A, UnsupportedSyntaxError>;

const LEAN_RESERVED = new Set([
  "from",
  "to",
  "type",
  "in",
  "do",
  "match",
  "where",
  "with",
  "end",
  "def",
  "let",
  "if",
  "then",
  "else",
  "return",
  "fun",
  "structure",
  "inductive",
  "import",
  "namespace",
  "open",
  "theorem",
  "lemma",
  "by",
  "case",
  "have",
  "show",
  "class",
  "instance",
  "abbrev",
  "section",
  "variable",
  "for",
  "unless",
  "try",
  "catch",
  "finally",
  "throw",
  "mut",
]);

export function leanIdent(name: string): string {
  return LEAN_RESERVED.has(name) ? `${name}_` : name;
}

export function toPascalCase(stem: string): string {
  return stem
    .split(/[^a-zA-Z0-9]+/)
    .filter(Boolean)
    .map((part) => part[0]!.toUpperCase() + part.slice(1))
    .join("");
}

export function indent(text: string, spaces: number): string {
  const pad = " ".repeat(spaces);
  return text
    .split("\n")
    .map((line) => (line.length > 0 ? pad + line : line))
    .join("\n");
}

export function wrapArg(expr: string): string {
  if (
    (expr.startsWith("(") && expr.endsWith(")")) ||
    (expr.startsWith("{") && expr.endsWith("}")) ||
    (expr.startsWith("[") && expr.endsWith("]")) ||
    !expr.includes(" ")
  ) {
    return expr;
  }
  return `(${expr})`;
}

export function propertyNameText(name: ts.PropertyName): string {
  if (ts.isIdentifier(name) || ts.isStringLiteral(name) || ts.isNumericLiteral(name)) {
    return name.text;
  }
  return name.getText();
}

export function isNamespaceCall(
  expr: ts.Expression,
  ns: string,
  method: string,
): expr is ts.CallExpression {
  return (
    ts.isCallExpression(expr) &&
    ts.isPropertyAccessExpression(expr.expression) &&
    ts.isIdentifier(expr.expression.expression) &&
    expr.expression.expression.text === ns &&
    expr.expression.name.text === method
  );
}

export function unsupported(
  sourceFile: ts.SourceFile,
  node: ts.Node,
  construct: string,
): UnsupportedSyntaxError {
  const pos = sourceFile.getLineAndCharacterOfPosition(node.getStart(sourceFile));
  return new UnsupportedSyntaxError({
    file: sourceFile.fileName,
    line: pos.line + 1,
    column: pos.character + 1,
    construct,
    snippet: node.getText(sourceFile).slice(0, 120),
  });
}
