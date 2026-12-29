import path from "node:path";
import { Effect } from "effect";
import ts from "typescript";
import { type DialectId } from "./dialect.js";
import { type LintDiagnostic, SubsetViolationError } from "./errors.js";
import { type FeatureId, resolveFeaturePlugins } from "./features.js";

export type { LintDiagnostic };

export interface LintPlugin {
  readonly name: string;
  readonly allowedEffectImports?: ReadonlyArray<string>;
  readonly allowNumber?: boolean;
  readonly allowImperative?: boolean;
  readonly allowClass?: (node: ts.ClassDeclaration, sourceFile: ts.SourceFile) => boolean;
  readonly checkNode?: (
    node: ts.Node,
    sourceFile: ts.SourceFile,
    report: (node: ts.Node, rule: string, message: string) => void,
  ) => void;
}

export interface LintOptions {
  readonly dialect?: DialectId;
  readonly features?: ReadonlyArray<FeatureId>;
  readonly plugins?: ReadonlyArray<LintPlugin>;
}

const ALLOWLISTED_EFFECT_IMPORTS = new Set([
  "Effect",
  "Context",
  "Option",
  "Schema",
  "SchemaTransformation",
  "Match",
]);

const MUTATING_BINARY_OPS = new Set<ts.SyntaxKind>([
  ts.SyntaxKind.EqualsToken,
  ts.SyntaxKind.PlusEqualsToken,
  ts.SyntaxKind.MinusEqualsToken,
  ts.SyntaxKind.AsteriskEqualsToken,
  ts.SyntaxKind.SlashEqualsToken,
  ts.SyntaxKind.PercentEqualsToken,
  ts.SyntaxKind.AsteriskAsteriskEqualsToken,
  ts.SyntaxKind.LessThanLessThanEqualsToken,
  ts.SyntaxKind.GreaterThanGreaterThanEqualsToken,
  ts.SyntaxKind.GreaterThanGreaterThanGreaterThanEqualsToken,
  ts.SyntaxKind.AmpersandEqualsToken,
  ts.SyntaxKind.BarEqualsToken,
  ts.SyntaxKind.CaretEqualsToken,
  ts.SyntaxKind.BarBarEqualsToken,
  ts.SyntaxKind.AmpersandAmpersandEqualsToken,
  ts.SyntaxKind.QuestionQuestionEqualsToken,
]);

export const lintVerifiedProgramEffect = Effect.fn("felsen.lintVerifiedProgram")(function* (
  program: ts.Program,
  verifiedDir: string,
  options?: LintOptions,
): Effect.fn.Return<void, SubsetViolationError> {
  const diagnostics = lintVerifiedProgram(program, verifiedDir, options);
  if (diagnostics.length > 0) {
    return yield* new SubsetViolationError({ diagnostics: [...diagnostics] });
  }
});

export const lintSourceFileEffect = Effect.fn("felsen.lintSourceFile")(function* (
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  verifiedDir: string,
  options?: LintOptions,
): Effect.fn.Return<void, SubsetViolationError> {
  const diagnostics: Array<LintDiagnostic> = [];
  lintSourceFile(sourceFile, checker, verifiedDir, diagnostics, options);
  if (diagnostics.length > 0) {
    return yield* new SubsetViolationError({ diagnostics });
  }
});

export function lintVerifiedProgram(
  program: ts.Program,
  verifiedDir: string,
  options?: LintOptions,
): ReadonlyArray<LintDiagnostic> {
  const checker = program.getTypeChecker();
  const normalizedVerifiedDir = path.resolve(verifiedDir);
  const diagnostics: Array<LintDiagnostic> = [];

  for (const sourceFile of program.getSourceFiles()) {
    if (sourceFile.isDeclarationFile) continue;
    const resolvedPath = path.resolve(sourceFile.fileName);
    if (!resolvedPath.startsWith(normalizedVerifiedDir + path.sep)) continue;

    lintSourceFile(sourceFile, checker, normalizedVerifiedDir, diagnostics, options);
  }

  return diagnostics;
}

export function lintSourceFile(
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  verifiedDir: string,
  diagnostics: Array<LintDiagnostic>,
  options?: LintOptions,
): void {
  const effectivePlugins = [
    ...resolveFeaturePlugins(options?.features).lintPlugins,
    ...(options?.plugins ?? []),
  ];
  const allowNumber = effectivePlugins.some((p) => p.allowNumber === true);
  const allowImperative = effectivePlugins.some((p) => p.allowImperative === true);
  const allowedEffectImports = new Set(
    options?.dialect === "vanilla" ? [] : ALLOWLISTED_EFFECT_IMPORTS,
  );
  effectivePlugins.forEach((p) => {
    p.allowedEffectImports?.forEach((imp) => allowedEffectImports.add(imp));
  });
  const report = (node: ts.Node, rule: string, message: string): void => {
    const pos = sourceFile.getLineAndCharacterOfPosition(node.getStart(sourceFile));
    diagnostics.push({
      file: sourceFile.fileName,
      line: pos.line + 1,
      column: pos.character + 1,
      rule,
      message,
    });
  };

  const visit = (node: ts.Node): void => {
    if (node.kind === ts.SyntaxKind.AnyKeyword) {
      report(node, "no-any-or-unknown", "`any` is forbidden in verified modules.");
    }
    effectivePlugins.forEach((p) => {
      p.checkNode?.(node, sourceFile, report);
    });
    if (node.kind === ts.SyntaxKind.UnknownKeyword) {
      report(node, "no-any-or-unknown", "`unknown` is forbidden in verified modules. Validate boundaries with Effect Schema outside the verified folder.");
    }

    if (node.kind === ts.SyntaxKind.NumberKeyword && !allowNumber) {
      report(node, "no-number-type", "JS `number` (IEEE 754 float64) is forbidden in verified modules. Use `bigint` instead.");
    }
    if (ts.isNumericLiteral(node) && !allowNumber) {
      const parent = node.parent;
      const isLengthCompare =
        parent !== undefined &&
        ts.isBinaryExpression(parent) &&
        ((ts.isPropertyAccessExpression(parent.left) && parent.left.name.text === "length") ||
          (ts.isPropertyAccessExpression(parent.right) && parent.right.name.text === "length"));
      if (!isLengthCompare) {
        report(node, "no-number-type", `Numeric literal \`${node.getText(sourceFile)}\` is forbidden in verified modules. Use a bigint literal (e.g. \`${node.getText(sourceFile)}n\`).`);
      }
    }

    if (node.kind === ts.SyntaxKind.NullKeyword) {
      report(node, "no-null-or-undefined", "`null` is forbidden in verified modules. Use `T | undefined` or a tagged union instead.");
    }

    if (ts.isAsExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node)) {
      report(node, "no-type-assertion", "Type assertions (`as`, `<T>x`, `!`) are forbidden in verified modules.");
    }

    if (ts.isThrowStatement(node)) {
      report(node, "no-throw-or-try", "`throw` is forbidden in verified modules. Use `Effect.fail(...)` with a typed error.");
    }
    if (ts.isTryStatement(node)) {
      report(node, "no-throw-or-try", "`try/catch/finally` is forbidden in verified modules. Handle errors via Effect.");
    }

    if (ts.isClassDeclaration(node)) {
      const allowedByPlugin = effectivePlugins.some((p) => p.allowClass?.(node, sourceFile));
      if (!allowedByPlugin) {
        report(node, "no-class", "`class` is forbidden in verified modules. Use readonly types, pure functions, and `Context.Service`.");
      }
    }
    if (ts.isClassExpression(node)) {
      report(node, "no-class", "`class` is forbidden in verified modules. Use readonly types, pure functions, and `Context.Service`.");
    }

    if (
      ts.isDoStatement(node) ||
      ts.isForInStatement(node) ||
      (!allowImperative &&
        (ts.isForStatement(node) || ts.isWhileStatement(node) || ts.isForOfStatement(node)))
    ) {
      report(node, "no-loops", "Imperative loops are forbidden in verified modules.");
    }

    if (ts.isAwaitExpression(node)) {
      report(node, "no-async-await", "`await` is forbidden in verified modules. Use `Effect.gen` and `yield*`.");
    }
    if (ts.canHaveModifiers(node)) {
      const mods = ts.getModifiers(node);
      if (mods?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) {
        report(node, "no-async-await", "`async` is forbidden in verified modules. Use `Effect.gen`.");
      }
    }

    if (ts.isVariableDeclarationList(node)) {
      const isConst = (node.flags & ts.NodeFlags.Const) !== 0;
      const isLet = (node.flags & ts.NodeFlags.Let) !== 0;
      if (!isConst && !(allowImperative && isLet)) {
        report(node, "no-mutation", "Only `const` declarations are allowed in verified modules (`let` and `var` are forbidden).");
      }
    }
    if (!allowImperative && ts.isBinaryExpression(node) && MUTATING_BINARY_OPS.has(node.operatorToken.kind)) {
      report(node, "no-mutation", "Assignment / mutation expressions are forbidden in verified modules.");
    }
    if (
      !allowImperative &&
      (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) &&
      (node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken)
    ) {
      report(node, "no-mutation", "Increment/decrement operators (`++`, `--`) are forbidden in verified modules.");
    }
    if (ts.isDeleteExpression(node)) {
      report(node, "no-mutation", "`delete` is forbidden in verified modules.");
    }

    if (ts.isImportDeclaration(node)) {
      const spec = node.moduleSpecifier;
      if (ts.isStringLiteral(spec)) {
        const mod = spec.text;
        if (mod === "effect") {
          const bindings = node.importClause?.namedBindings;
          if (!bindings || !ts.isNamedImports(bindings)) {
            report(node, "allowlisted-imports", "Only named imports (`Effect`, `Context`, `Option`, `Schema`) from \"effect\" are allowed in verified modules.");
          } else {
            for (const el of bindings.elements) {
              const importedName = el.propertyName?.text ?? el.name.text;
              if (!allowedEffectImports.has(importedName)) {
                report(
                  el,
                  "allowlisted-imports",
                  `Import \`${importedName}\` from "effect" is not in the verifiable allowlist (${[...allowedEffectImports].join(", ")}).`,
                );
              }
            }
          }
        } else if (mod.startsWith("./") || mod.startsWith("../")) {
          const targetDir = path.resolve(path.dirname(sourceFile.fileName), mod);
          if (!targetDir.startsWith(verifiedDir + path.sep) && targetDir !== verifiedDir) {
            report(node, "allowlisted-imports", `Relative import "${mod}" escapes the verified directory.`);
          }
        } else {
          report(node, "allowlisted-imports", `Import "${mod}" is not allowlisted in verified modules.`);
        }
      }
    }

    if (ts.isPropertySignature(node)) {
      const mods = ts.getModifiers(node);
      const hasReadonly = mods?.some((m) => m.kind === ts.SyntaxKind.ReadonlyKeyword) ?? false;
      if (!hasReadonly) {
        report(
          node,
          "readonly-properties",
          `Property \`${node.name.getText(sourceFile)}\` must be \`readonly\` in verified modules.`,
        );
      }
    }

    if (ts.isFunctionDeclaration(node) && hasExportModifier(node)) {
      if (!node.type) {
        report(node, "explicit-return-type", `Exported function \`${node.name?.text ?? "<anonymous>"}\` must declare an explicit return type.`);
      }
      checkNoInferredAnyParams(node.parameters, checker, report);
    }
    if (ts.isVariableStatement(node) && hasExportModifier(node)) {
      for (const decl of node.declarationList.declarations) {
        if (!decl.initializer) continue;
        if (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer)) {
          if (!decl.initializer.type) {
            report(decl, "explicit-return-type", `Exported function \`${decl.name.getText(sourceFile)}\` must declare an explicit return type.`);
          }
          checkNoInferredAnyParams(decl.initializer.parameters, checker, report);
        } else if (isEffectFnCall(decl.initializer)) {
          const genFn = getEffectFnGenerator(decl.initializer);
          if (genFn) {
            if (!genFn.type) {
              report(decl, "explicit-return-type", `Exported Effect.fn \`${decl.name.getText(sourceFile)}\` must declare an explicit return type (e.g. \`Effect.fn.Return<A, E, R>\`).`);
            }
            checkNoInferredAnyParams(genFn.parameters, checker, report);
          }
        }
      }
    }

    if (ts.isSwitchStatement(node)) {
      if (
        ts.isPropertyAccessExpression(node.expression) &&
        node.expression.name.text === "_tag"
      ) {
        const hasDefault = node.caseBlock.clauses.some(ts.isDefaultClause);
        if (!hasDefault) {
          const scrutineeType = checker.getTypeAtLocation(node.expression.expression);
          if (scrutineeType.isUnion()) {
            const expectedTags = scrutineeType.types.flatMap((part) => {
              const tagProp = part.getProperty("_tag");
              if (!tagProp) return [];
              const tagType = checker.getTypeOfSymbol(tagProp);
              return tagType.isStringLiteral() ? [tagType.value] : [];
            });
            const handledTags = new Set(
              node.caseBlock.clauses.flatMap((c) =>
                ts.isCaseClause(c) && ts.isStringLiteral(c.expression) ? [c.expression.text] : [],
              ),
            );
            const missing = expectedTags.filter((t) => !handledTags.has(t));
            if (missing.length > 0) {
              report(
                node,
                "switch-exhaustive",
                `Non-exhaustive switch on \`_tag\`; missing case(s): ${missing.join(", ")}.`,
              );
            }
          }
        }
      }
    }

    ts.forEachChild(node, visit);
  };

  visit(sourceFile);
}

function hasExportModifier(node: ts.HasModifiers): boolean {
  const mods = ts.getModifiers(node);
  return mods?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword) ?? false;
}

function checkNoInferredAnyParams(
  params: ts.NodeArray<ts.ParameterDeclaration>,
  checker: ts.TypeChecker,
  report: (node: ts.Node, rule: string, message: string) => void,
): void {
  for (const param of params) {
    if (!param.type) {
      report(param, "explicit-return-type", `Parameter \`${param.name.getText()}\` must have an explicit type annotation.`);
    } else {
      const t = checker.getTypeFromTypeNode(param.type);
      if ((t.flags & ts.TypeFlags.Any) !== 0) {
        report(param, "no-any-or-unknown", `Parameter \`${param.name.getText()}\` resolves to \`any\`.`);
      }
    }
  }
}

export function isEffectFnCall(expr: ts.Expression): expr is ts.CallExpression {
  if (!ts.isCallExpression(expr)) return false;
  if (
    ts.isPropertyAccessExpression(expr.expression) &&
    ts.isIdentifier(expr.expression.expression) &&
    expr.expression.expression.text === "Effect" &&
    expr.expression.name.text === "fnUntraced"
  ) {
    return true;
  }
  if (
    ts.isCallExpression(expr.expression) &&
    ts.isPropertyAccessExpression(expr.expression.expression) &&
    ts.isIdentifier(expr.expression.expression.expression) &&
    expr.expression.expression.expression.text === "Effect" &&
    expr.expression.expression.name.text === "fn"
  ) {
    return true;
  }
  return false;
}

export function getEffectFnGenerator(call: ts.CallExpression): ts.FunctionExpression | undefined {
  const first = call.arguments[0];
  if (first && ts.isFunctionExpression(first) && first.asteriskToken) {
    return first;
  }
  return undefined;
}
