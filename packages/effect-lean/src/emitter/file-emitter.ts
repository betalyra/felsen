import fs from "node:fs";
import path from "node:path";
import { Effect, Option } from "effect";
import ts from "typescript";
import { FileSystemError, type UnsupportedSyntaxError } from "../errors.js";
import { getEffectFnGenerator, isEffectFnCall } from "../subset-linter.js";
import {
  emitArrowOrFnExpr,
  emitEffectFnDecl,
  emitExpr,
  emitFunctionDecl,
} from "./expr-lowering.js";
import { tryEmitSchemaContract } from "./schema-lowering.js";
import {
  collectInterface,
  collectTypeAlias,
  emitInductive,
  emitStructure,
  extractContextServiceType,
  typeNodeToLean,
} from "./type-lowering.js";
import {
  type EmitContext,
  type EmitOptions,
  type EmitResult,
  indent,
  leanIdent,
  type StructInfo,
  toPascalCase,
  type UnionInfo,
} from "./types.js";

const readFileIfExistsEffect = (
  filePath: string,
): Effect.Effect<Option.Option<string>, FileSystemError> =>
  Effect.try({
    try: () =>
      fs.existsSync(filePath) ? Option.some(fs.readFileSync(filePath, "utf8")) : Option.none(),
    catch: (err) =>
      new FileSystemError({
        path: filePath,
        operation: "read",
        message: err instanceof Error ? err.message : String(err),
      }),
  });

export const writeFileIfChangedEffect = Effect.fn("ts2lean.writeFileIfChanged")(function* (
  filePath: string,
  content: string,
): Effect.fn.Return<boolean, FileSystemError> {
  const existing = yield* readFileIfExistsEffect(filePath);
  if (Option.isSome(existing) && existing.value === content) {
    return false;
  }
  yield* Effect.try({
    try: () => {
      fs.mkdirSync(path.dirname(filePath), { recursive: true });
      fs.writeFileSync(filePath, content, "utf8");
    },
    catch: (err) =>
      new FileSystemError({
        path: filePath,
        operation: "write",
        message: err instanceof Error ? err.message : String(err),
      }),
  });
  return true;
});

export const emitSingleSourceFileEffect = Effect.fn("ts2lean.emitSingleSourceFile")(function* (
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  leanOutDir: string,
  options: EmitOptions = {},
): Effect.fn.Return<EmitResult, UnsupportedSyntaxError | FileSystemError> {
  const resolvedPath = path.resolve(sourceFile.fileName);
  const baseName = path.basename(resolvedPath);
  const stem = path.basename(resolvedPath, ".ts");
  const modulePart = toPascalCase(stem);
  const modulePrefix = options.modulePrefix ?? "Generated";
  const moduleName = `${modulePrefix}.${modulePart}`;

  const siblingProofFile = path.join(path.dirname(resolvedPath), `${modulePart}Proofs.lean`);
  const beginMarker = `/- BEGIN GENERATED: ${baseName} -/`;
  const endMarker = `/- END GENERATED: ${baseName} -/`;

  const existingProof = yield* readFileIfExistsEffect(siblingProofFile);
  if (Option.isSome(existingProof)) {
    const proofText = existingProof.value;
    const beginIdx = proofText.indexOf(beginMarker);
    const endIdx = proofText.indexOf(endMarker);

    if (beginIdx !== -1 && endIdx !== -1 && endIdx > beginIdx) {
      const blockBody = yield* emitLeanNamespaceBlockEffect(sourceFile, checker, moduleName, options);
      const updatedProof =
        proofText.slice(0, beginIdx + beginMarker.length) +
        "\n" +
        blockBody.trimEnd() +
        "\n" +
        proofText.slice(endIdx);

      const changed = yield* writeFileIfChangedEffect(siblingProofFile, updatedProof);
      return {
        sourceFile: resolvedPath,
        leanFile: siblingProofFile,
        moduleName,
        content: updatedProof,
        changed,
      };
    }
  }

  const leanFile = path.join(leanOutDir, `${modulePart}.lean`);
  const content = yield* emitLeanModuleEffect(sourceFile, checker, moduleName, options);
  const changed = yield* writeFileIfChangedEffect(leanFile, content);

  return {
    sourceFile: resolvedPath,
    leanFile,
    moduleName,
    content,
    changed,
  };
});

export const emitLeanForProgramEffect = Effect.fn("ts2lean.emitProgram")(function* (
  program: ts.Program,
  verifiedDir: string,
  leanOutDir: string,
  options: EmitOptions = {},
): Effect.fn.Return<ReadonlyArray<EmitResult>, UnsupportedSyntaxError | FileSystemError> {
  const checker = program.getTypeChecker();
  const normalizedVerifiedDir = path.resolve(verifiedDir);
  const modulePrefix = options.modulePrefix ?? "Generated";

  const targetFiles = program.getSourceFiles().filter((sf) => {
    if (sf.isDeclarationFile) return false;
    return path.resolve(sf.fileName).startsWith(normalizedVerifiedDir + path.sep);
  });

  const results = yield* Effect.forEach(targetFiles, (sf) =>
    emitSingleSourceFileEffect(sf, checker, leanOutDir, options),
  );

  const standaloneResults = results.filter((r) =>
    path.resolve(r.leanFile).startsWith(path.resolve(leanOutDir) + path.sep),
  );
  if (standaloneResults.length > 0) {
    const rootSegment = modulePrefix.split(".").at(-1) ?? "Generated";
    const barrelPath = path.join(path.dirname(path.resolve(leanOutDir)), `${rootSegment}.lean`);
    const barrelContent =
      [
        `-- AUTO-GENERATED BY effect-lean — DO NOT EDIT`,
        ...standaloneResults.map((r) => `import ${r.moduleName}`).sort(),
      ].join("\n") + "\n";
    yield* writeFileIfChangedEffect(barrelPath, barrelContent);
  }

  return results;
});

export const emitLeanModuleEffect = Effect.fn("ts2lean.emitModule")(function* (
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  moduleName: string,
  options: EmitOptions = {},
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const preludeModule = options.preludeModule ?? "EffectLean.Prelude";
  const body = yield* emitLeanNamespaceBlockEffect(sourceFile, checker, moduleName, options);
  return [
    `-- AUTO-GENERATED FROM ${path.basename(sourceFile.fileName)} BY effect-lean — DO NOT EDIT`,
    `import ${preludeModule}`,
    ``,
    body.trimEnd(),
    ``,
  ].join("\n");
});

export const emitLeanNamespaceBlockEffect = Effect.fn("ts2lean.emitNamespaceBlock")(function* (
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  moduleName: string,
  options: EmitOptions = {},
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const preludeNamespace = options.preludeNamespace ?? "EffectLean";

  const unions = new Map<string, UnionInfo>();
  const structs = new Map<string, StructInfo>();
  const serviceTags = new Map<string, string>();

  yield* Effect.forEach(sourceFile.statements, (stmt) =>
    Effect.gen(function* () {
      if (ts.isTypeAliasDeclaration(stmt)) {
        yield* collectTypeAlias(stmt, sourceFile, unions, structs);
      } else if (ts.isInterfaceDeclaration(stmt)) {
        yield* collectInterface(stmt, sourceFile, structs);
      } else if (ts.isVariableStatement(stmt)) {
        stmt.declarationList.declarations.forEach((decl) => {
          if (ts.isIdentifier(decl.name) && decl.initializer) {
            const svcType = extractContextServiceType(decl.initializer);
            if (svcType) serviceTags.set(decl.name.text, svcType);
          }
        });
      }
    }),
  );

  const baseCtx: EmitContext = {
    sourceFile,
    checker,
    unions,
    structs,
    serviceTags,
    serviceProjections: new Map(),
    fieldRewrites: new Map(),
    inGenerator: false,
    effectMode: "pure",
  };

  const declBlocks = yield* Effect.forEach(sourceFile.statements, (stmt) =>
    emitTopLevelStatement(stmt, baseCtx),
  );

  return [
    `namespace ${moduleName}`,
    ``,
    `open ${preludeNamespace}`,
    ``,
    ...declBlocks.flat(),
    `end ${moduleName}`,
    ``,
  ].join("\n");
});

const emitTopLevelStatement = Effect.fnUntraced(function* (
  stmt: ts.Statement,
  baseCtx: EmitContext,
): Effect.fn.Return<ReadonlyArray<string>, UnsupportedSyntaxError> {
  if (ts.isImportDeclaration(stmt)) return [];

  if (ts.isTypeAliasDeclaration(stmt)) {
    const name = stmt.name.text;
    const union = baseCtx.unions.get(name);
    if (union) return [emitInductive(union), ""];
    const struct = baseCtx.structs.get(name);
    if (struct) return [emitStructure(struct), ""];
    const aliasLean = yield* typeNodeToLean(stmt.type, baseCtx.sourceFile);
    return [`abbrev ${name} := ${aliasLean}`, ""];
  }

  if (ts.isInterfaceDeclaration(stmt)) {
    const struct = baseCtx.structs.get(stmt.name.text);
    return struct ? [emitStructure(struct), ""] : [];
  }

  if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
    return [yield* emitFunctionDecl(stmt, baseCtx), ""];
  }

  if (ts.isVariableStatement(stmt)) {
    const chunks = yield* Effect.forEach(stmt.declarationList.declarations, (decl) =>
      Effect.gen(function* () {
        if (!ts.isIdentifier(decl.name) || !decl.initializer) return [];
        const name = decl.name.text;
        if (baseCtx.serviceTags.has(name)) return [];

        const schemaEmission = yield* tryEmitSchemaContract(name, decl.initializer, baseCtx);
        if (Option.isSome(schemaEmission)) {
          return schemaEmission.value.length > 0 ? [schemaEmission.value, ""] : [];
        }

        if (ts.isArrowFunction(decl.initializer) || ts.isFunctionExpression(decl.initializer)) {
          return [yield* emitArrowOrFnExpr(name, decl.initializer, baseCtx), ""];
        }
        if (isEffectFnCall(decl.initializer)) {
          const genFn = getEffectFnGenerator(decl.initializer);
          return genFn ? [yield* emitEffectFnDecl(name, genFn, baseCtx), ""] : [];
        }

        const typeAnnotation = decl.type
          ? ` : ${yield* typeNodeToLean(decl.type, baseCtx.sourceFile)}`
          : "";
        const expr = yield* emitExpr(decl.initializer, baseCtx);
        return [`def ${leanIdent(name)}${typeAnnotation} :=\n${indent(expr, 2)}`, ""];
      }),
    );
    return chunks.flat();
  }

  return [];
});

export function emitLeanModule(
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  moduleName: string,
  options: EmitOptions = {},
): string {
  return Effect.runSync(emitLeanModuleEffect(sourceFile, checker, moduleName, options));
}

export function emitLeanForProgram(
  program: ts.Program,
  verifiedDir: string,
  leanOutDir: string,
  options: EmitOptions = {},
): ReadonlyArray<EmitResult> {
  return Effect.runSync(emitLeanForProgramEffect(program, verifiedDir, leanOutDir, options));
}
