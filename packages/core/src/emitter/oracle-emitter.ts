import path from "node:path";
import { Effect } from "effect";
import ts from "typescript";
import { UnsupportedSyntaxError } from "../errors.js";
import { getEffectFnGenerator, isEffectFnCall } from "../subset-linter.js";
import {
  collectInterface,
  collectTypeAlias,
  parseReturnType,
  typeNodeToLean,
} from "./type-lowering.js";
import {
  type StructInfo,
  type UnionInfo,
  unsupported,
} from "./types.js";

export interface OracleOptions {
  readonly fnName: string;
  readonly importModule: string;
  readonly openNamespace: string;
}

interface TargetFnInfo {
  readonly name: string;
  readonly params: ReadonlyArray<{ readonly name: string; readonly leanType: string }>;
  readonly returnMode: "pure" | "except";
  readonly okType: string;
  readonly errType?: string;
}

function extractTargetFn(
  sourceFile: ts.SourceFile,
  fnName: string,
): Effect.Effect<TargetFnInfo, UnsupportedSyntaxError> {
  return Effect.gen(function* () {
    for (const stmt of sourceFile.statements) {
      if (ts.isFunctionDeclaration(stmt) && stmt.name?.text === fnName) {
        const params = yield* Effect.forEach(stmt.parameters, (p) =>
          Effect.gen(function* () {
            const ty = p.type ? yield* typeNodeToLean(p.type, sourceFile) : "Unit";
            return { name: p.name.getText(sourceFile), leanType: ty };
          }),
        );
        const ret = yield* parseReturnType(stmt.type, sourceFile);
        return buildTargetInfo(fnName, params, ret, stmt, sourceFile);
      }

      if (ts.isVariableStatement(stmt)) {
        for (const decl of stmt.declarationList.declarations) {
          if (!ts.isIdentifier(decl.name) || decl.name.text !== fnName || !decl.initializer) continue;
          const fnNode =
            ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer)
              ? decl.initializer
              : isEffectFnCall(decl.initializer)
                ? getEffectFnGenerator(decl.initializer)
                : undefined;
          if (!fnNode) continue;

          const params = yield* Effect.forEach(fnNode.parameters, (p) =>
            Effect.gen(function* () {
              const ty = p.type ? yield* typeNodeToLean(p.type, sourceFile) : "Unit";
              return { name: p.name.getText(sourceFile), leanType: ty };
            }),
          );
          const ret = yield* parseReturnType(fnNode.type, sourceFile);
          return buildTargetInfo(fnName, params, ret, decl, sourceFile);
        }
      }
    }

    return yield* unsupported(sourceFile, sourceFile, `oracle target function "${fnName}" not found`);
  });
}

function buildTargetInfo(
  name: string,
  params: ReadonlyArray<{ readonly name: string; readonly leanType: string }>,
  ret: {
    readonly mode: "pure" | "except" | "effectM";
    readonly leanReturnType: string;
    readonly valueTypeName?: string;
    readonly errorTypeName?: string;
  },
  node: ts.Node,
  sourceFile: ts.SourceFile,
): TargetFnInfo {
  if (ret.mode === "except") {
    return {
      name,
      params,
      returnMode: "except",
      okType: ret.valueTypeName ?? "Int",
      ...(ret.errorTypeName ? { errType: ret.errorTypeName } : {}),
    };
  }
  if (ret.mode === "pure") {
    return { name, params, returnMode: "pure", okType: ret.leanReturnType };
  }
  // Fallback for unexpected effectM
  void node;
  void sourceFile;
  return { name, params, returnMode: "pure", okType: ret.leanReturnType };
}

function emitUnionParser(union: UnionInfo): string {
  const arms = [...union.variants.values()].map((v) => {
    if (v.fields.length === 0) {
      return `  | ["${v.tag}"] => some .${v.tag}`;
    }
    const rawVars = v.fields.map((_, i) => `raw${i}`);
    const parsedVars = v.fields.map((_, i) => `v${i}`);
    const listPat = `[${[`"${v.tag}"`, ...rawVars].join(", ")}]`;

    const parseChecks = v.fields.map((f, i) => {
      if (f.leanType === "Int") return `${rawVars[i]}.toInt?`;
      if (f.leanType === "Bool") return `(if ${rawVars[i]} == "true" then some true else if ${rawVars[i]} == "false" then some false else none)`;
      return `(some ${rawVars[i]})`;
    });

    const nested = parseChecks.reduceRight(
      (acc, expr, idx) =>
        `(match ${expr} with\n    | some ${parsedVars[idx]} => ${acc}\n    | none => none)`,
      `some (.${v.tag} ${parsedVars.join(" ")})`,
    );

    return `  | ${listPat} =>\n    ${nested}`;
  });

  return [
    `def parse${union.typeName} (tok : String) : Option ${union.typeName} :=`,
    `  match tok.splitOn ":" with`,
    ...arms,
    `  | _ => none`,
  ].join("\n");
}

function emitUnionFormatter(union: UnionInfo): string {
  const arms = [...union.variants.values()].map((v) => {
    if (v.fields.length === 0) {
      return `  | .${v.tag} => "${v.tag}"`;
    }
    const vars = v.fields.map((_, i) => `v${i}`);
    const interp = vars.map((x) => `{${x}}`).join(":");
    return `  | .${v.tag} ${vars.join(" ")} => s!"${v.tag}:${interp}"`;
  });

  return [
    `def format${union.typeName} : ${union.typeName} → String`,
    ...arms,
  ].join("\n");
}

function parserForType(leanType: string, unions: ReadonlyMap<string, UnionInfo>): string {
  if (unions.has(leanType)) return `parse${leanType}`;
  if (leanType === "Int") return `(fun s => s.toInt?)`;
  if (leanType === "Bool") return `(fun s => if s == "true" then some true else if s == "false" then some false else none)`;
  return `(fun s => some s)`;
}

function formatterForType(leanType: string, unions: ReadonlyMap<string, UnionInfo>): string {
  if (unions.has(leanType)) return `format${leanType}`;
  return `(fun x => toString x)`;
}

/**
 * Automatically generates a zero-dependency Lean 4 stdin/stdout executable oracle
 * for differential fuzzing (`Effect.Arbitrary` vs native Lean 4).
 */
export const emitOracleForSourceFileEffect = Effect.fn("ts2lean.emitOracle")(function* (
  sourceFile: ts.SourceFile,
  options: OracleOptions,
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const unions = new Map<string, UnionInfo>();
  const structs = new Map<string, StructInfo>();
  const interfacesByName = new Map<string, ts.InterfaceDeclaration>();

  sourceFile.statements.forEach((stmt) => {
    if (ts.isInterfaceDeclaration(stmt)) interfacesByName.set(stmt.name.text, stmt);
  });

  yield* Effect.forEach(sourceFile.statements, (stmt) =>
    Effect.gen(function* () {
      if (ts.isTypeAliasDeclaration(stmt)) {
        yield* collectTypeAlias(stmt, sourceFile, unions, structs, interfacesByName);
      } else if (ts.isInterfaceDeclaration(stmt)) {
        yield* collectInterface(stmt, sourceFile, structs);
      }
    }),
  );

  const fnInfo = yield* extractTargetFn(sourceFile, options.fnName);

  const parserDefs = [...unions.values()].map(emitUnionParser);
  const formatterDefs = [...unions.values()].map(emitUnionFormatter);

  const tokVars = fnInfo.params.map((_, i) => `tok${i}`);
  const argVars = fnInfo.params.map((_, i) => `arg${i}`);
  const callExpr = `${fnInfo.name} ${argVars.join(" ")}`;

  const okFmt = formatterForType(fnInfo.okType, unions);
  const errFmt = fnInfo.errType ? formatterForType(fnInfo.errType, unions) : `(fun e => toString e)`;

  const resultFormatting =
    fnInfo.returnMode === "except"
      ? `(match ${callExpr} with\n      | .ok v => s!"ok:{${okFmt} v}"\n      | .error e => s!"err:{${errFmt} e}")`
      : `s!"ok:{${okFmt} (${callExpr})}"`;

  const evalBody = fnInfo.params.reduceRight(
    (acc, p, idx) =>
      `(match ${parserForType(p.leanType, unions)} ${tokVars[idx]} with\n    | some ${argVars[idx]} => ${acc}\n    | none => "parse_error")`,
    resultFormatting,
  );

  return [
    `-- AUTO-GENERATED ORACLE FROM ${path.basename(sourceFile.fileName)} BY effect-lean oracle — DO NOT EDIT`,
    `import ${options.importModule}`,
    ``,
    `open ${options.openNamespace}`,
    ``,
    ...parserDefs.flatMap((d) => [d, ""]),
    ...formatterDefs.flatMap((d) => [d, ""]),
    `def evalLine (line : String) : String :=`,
    `  match line.trimAscii.toString.splitOn " " with`,
    `  | [${tokVars.join(", ")}] =>`,
    `    ${evalBody}`,
    `  | _ => "parse_error"`,
    ``,
    `def main : IO Unit := do`,
    `  let stdin ← IO.getStdin`,
    `  let content ← stdin.readToEnd`,
    `  for line in content.splitOn "\\n" do`,
    `    let trimmed := line.trimAscii.toString`,
    `    if !trimmed.isEmpty then`,
    `      IO.println (evalLine trimmed)`,
    ``,
  ].join("\n");
});
