import fs from "node:fs";
import path from "node:path";
import { Effect, Option } from "effect";
import ts from "typescript";
import { FileSystemError, type UnsupportedSyntaxError } from "../errors.js";
import { resolveFeaturePlugins } from "../features.js";
import { getEffectFnGenerator, isEffectFnCall } from "../subset-linter.js";
import { emitClassDecl } from "./class-lowering.js";
import {
  emitArrowOrFnExpr,
  emitEffectFnDecl,
  emitExpr,
  emitFunctionDecl,
} from "./expr-lowering.js";
import {
  type LeanDecl,
  renderLeanModule,
  renderLeanNamespaceBlock,
} from "./lean-ast.js";
import { tryEmitSchemaContract } from "./schema-lowering.js";
import { buildDependencyOrder, type SymbolNode } from "./symbol-graph.js";
import {
  collectInterface,
  collectTypeAlias,
  emitInductive,
  emitStructure,
  extractContextServiceType,
  resolveTypeLoweringOptions,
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
        `-- AUTO-GENERATED BY felsen — DO NOT EDIT`,
        ...standaloneResults.map((r) => `import ${r.moduleName}`).sort(),
      ].join("\n") + "\n";
    yield* writeFileIfChangedEffect(barrelPath, barrelContent);
  }

  return results;
});

function collectRelativeImports(
  sourceFile: ts.SourceFile,
  modulePrefix: string,
): ReadonlyArray<{ readonly leanImport: string; readonly leanNamespace: string }> {
  const dir = path.dirname(path.resolve(sourceFile.fileName));
  return sourceFile.statements.flatMap((stmt) => {
    if (!ts.isImportDeclaration(stmt) || !ts.isStringLiteral(stmt.moduleSpecifier)) return [];
    const spec = stmt.moduleSpecifier.text;
    if (!spec.startsWith("./") && !spec.startsWith("../")) return [];

    const stem = path.basename(spec).replace(/\.(?:[mc]?[jt]s)$/, "");
    const modPart = toPascalCase(stem);
    const leanNamespace = `${modulePrefix}.${modPart}`;
    const siblingProofPath = path.join(dir, `${modPart}Proofs.lean`);
    const leanImport = fs.existsSync(siblingProofPath) ? `${modPart}Proofs` : leanNamespace;
    return [{ leanImport, leanNamespace }];
  });
}

export const emitLeanModuleEffect = Effect.fn("ts2lean.emitModule")(function* (
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  moduleName: string,
  options: EmitOptions = {},
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const preludeModules = (options.preludeModule ?? "FelsenEffect.Prelude")
    .split(",")
    .map((m) => m.trim())
    .filter((m) => m.length > 0);
  const modulePrefix = options.modulePrefix ?? "Generated";
  const relImports = options.symbols ? [] : collectRelativeImports(sourceFile, modulePrefix);
  const effectivePlugins = [
    ...resolveFeaturePlugins(options.features).loweringPlugins,
    ...(options.plugins ?? []),
  ];
  const pluginImports = Array.from(
    new Set(effectivePlugins.flatMap((p) => p.extraImports ?? [])),
  );
  const bodyBlock = yield* buildLeanNamespaceBlockEffect(sourceFile, checker, moduleName, options);
  return renderLeanModule({
    sourceBasename: path.basename(sourceFile.fileName),
    imports: [...preludeModules, ...pluginImports, ...relImports.map((r) => r.leanImport)],
    body: bodyBlock,
  });
});

export const emitLeanNamespaceBlockEffect = Effect.fn("ts2lean.emitNamespaceBlock")(function* (
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  moduleName: string,
  options: EmitOptions = {},
): Effect.fn.Return<string, UnsupportedSyntaxError> {
  const block = yield* buildLeanNamespaceBlockEffect(sourceFile, checker, moduleName, options);
  return renderLeanNamespaceBlock(block);
});

const buildLeanNamespaceBlockEffect = Effect.fn("ts2lean.buildNamespaceBlock")(function* (
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  moduleName: string,
  options: EmitOptions = {},
): Effect.fn.Return<
  {
    readonly moduleName: string;
    readonly opens: ReadonlyArray<string>;
    readonly decls: ReadonlyArray<LeanDecl>;
  },
  UnsupportedSyntaxError
> {
  const preludeNamespace = options.preludeNamespace ?? "FelsenEffect";
  const followReexports = options.followReexports ?? false;

  // Build transitive dependency graph & Tarjan SCCs in dependency-first order
  const sccs = buildDependencyOrder(sourceFile, checker, options.symbols, followReexports);

  const unions = new Map<string, UnionInfo>();
  const structs = new Map<string, StructInfo>();
  const serviceTags = new Map<string, string>();
  const interfacesByName = new Map<string, ts.InterfaceDeclaration>();

  sourceFile.statements.forEach((stmt) => {
    if (ts.isInterfaceDeclaration(stmt)) {
      interfacesByName.set(stmt.name.text, stmt);
    }
  });

  const effectivePlugins = [
    ...resolveFeaturePlugins(options.features).loweringPlugins,
    ...(options.plugins ?? []),
  ];
  const typeOpts = resolveTypeLoweringOptions(effectivePlugins);

  // Collect type/service metadata for all nodes in the extracted dependency graph
  const allNodes = sccs.flatMap((scc) => scc.nodes);
  yield* Effect.forEach(allNodes, (node) =>
    Effect.gen(function* () {
      const stmt = node.statement;
      if (ts.isTypeAliasDeclaration(stmt)) {
        yield* collectTypeAlias(stmt, node.sourceFile, unions, structs, interfacesByName, typeOpts);
      } else if (ts.isInterfaceDeclaration(stmt)) {
        yield* collectInterface(stmt, node.sourceFile, structs, checker, typeOpts);
      } else if (node.varDecl && ts.isIdentifier(node.varDecl.name) && node.varDecl.initializer) {
        const svcType = extractContextServiceType(node.varDecl.initializer);
        if (svcType) serviceTags.set(node.varDecl.name.text, svcType);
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
    ...(effectivePlugins.length > 0 ? { plugins: effectivePlugins } : {}),
  };

  const decls: Array<LeanDecl> = [];
  const emittedNames = new Set<string>();

  for (const scc of sccs) {
    const memberCodes: Array<string> = [];
    for (const node of scc.nodes) {
      if (emittedNames.has(node.name)) continue;
      emittedNames.add(node.name);
      const nodeCtx: EmitContext = { ...baseCtx, sourceFile: node.sourceFile };
      const emitted = yield* emitSymbolNode(
        node,
        nodeCtx,
        followReexports,
        scc.isMutuallyRecursive,
      );
      memberCodes.push(...emitted.filter((c) => c.trim().length > 0));
    }
    if (memberCodes.length === 0) continue;
    if (scc.isMutuallyRecursive && memberCodes.length > 1) {
      decls.push({ kind: "mutual", members: memberCodes });
    } else {
      for (const code of memberCodes) {
        decls.push({ kind: "raw", code });
      }
    }
  }

  const modulePrefix = options.modulePrefix ?? "Generated";
  const relImports = options.symbols ? [] : collectRelativeImports(sourceFile, modulePrefix);
  const extraPreludeOpens = Array.from(
    new Set(
      (options.preludeModule ?? "")
        .split(",")
        .map((m) => m.trim())
        .filter((m) => m.length > 0 && m.includes(".Generated.") && m !== preludeNamespace)
        .map((m) => {
          const idx = m.lastIndexOf(".");
          return idx > 0 ? m.slice(0, idx) : m;
        }),
    ),
  );

  return {
    moduleName,
    opens: [preludeNamespace, ...extraPreludeOpens, ...relImports.map((r) => r.leanNamespace)],
    decls,
  };
});

function unwrapDualImpl(expr: ts.Expression): ts.ArrowFunction | ts.FunctionExpression | undefined {
  if (
    ts.isCallExpression(expr) &&
    ts.isIdentifier(expr.expression) &&
    expr.expression.text === "dual" &&
    expr.arguments.length >= 2
  ) {
    const impl = expr.arguments[1];
    if (impl && (ts.isArrowFunction(impl) || ts.isFunctionExpression(impl))) {
      return impl;
    }
  }
  return undefined;
}

function extractFallbackSignature(
  declType: ts.TypeNode | undefined,
  arity: number,
):
  | {
      readonly returnType?: ts.TypeNode;
      readonly typeParameters?: ts.NodeArray<ts.TypeParameterDeclaration>;
    }
  | undefined {
  if (!declType) return undefined;
  if (ts.isFunctionTypeNode(declType) && declType.parameters.length === arity) {
    return {
      returnType: declType.type,
      ...(declType.typeParameters ? { typeParameters: declType.typeParameters } : {}),
    };
  }
  if (ts.isTypeLiteralNode(declType)) {
    const callSigs = declType.members.filter(ts.isCallSignatureDeclaration);
    const matched = callSigs.find((s) => s.parameters.length === arity);
    if (matched) {
      return {
        ...(matched.type ? { returnType: matched.type } : {}),
        ...(matched.typeParameters ? { typeParameters: matched.typeParameters } : {}),
      };
    }
  }
  return undefined;
}

function tryEmitInternalEffectPrimitive(name: string, init: ts.Expression, sourceFile: ts.SourceFile): string | undefined {
  const raw = init.getText(sourceFile);
  if (raw === "option.some") {
    return `def ${leanIdent(name)} {A : Type} (value : A) : Option A :=\n  Option.Some value`;
  }
  if (raw === "option.isNone") {
    return `def ${leanIdent(name)} {A : Type} (self : Option A) : Bool :=\n  match self with\n  | .None => true\n  | .Some _ => false`;
  }
  if (raw === "option.isSome") {
    return `def ${leanIdent(name)} {A : Type} (self : Option A) : Bool :=\n  match self with\n  | .None => false\n  | .Some _ => true`;
  }
  if (raw === "result.succeed") {
    return `def ${leanIdent(name)} {A E : Type} (right : A) : Result A E :=\n  Result.Success right`;
  }
  if (raw === "result.fail") {
    return `def ${leanIdent(name)} {A E : Type} (left : E) : Result A E :=\n  Result.Failure left`;
  }
  if (raw === "result.isFailure") {
    return `def ${leanIdent(name)} {A E : Type} (self : Result A E) : Bool :=\n  match self with\n  | .Failure _ => true\n  | .Success _ => false`;
  }
  if (raw === "result.isSuccess") {
    return `def ${leanIdent(name)} {A E : Type} (self : Result A E) : Bool :=\n  match self with\n  | .Success _ => true\n  | .Failure _ => false`;
  }
  if (raw === "core.exitSucceed") {
    return `def ${leanIdent(name)} {A E : Type} (a : A) : Exit A E :=\n  Exit.Success a`;
  }
  if (raw === "core.exitFail") {
    return `def ${leanIdent(name)} {A E : Type} (e : E) : Exit A E :=\n  Exit.Failure (FelsenEffect.Core.Cause.fail e)`;
  }
  if (raw === "effect.exitIsSuccess") {
    return `def ${leanIdent(name)} {A E : Type} (self : Exit A E) : Bool :=\n  match self with\n  | .Success _ => true\n  | .Failure _ => false`;
  }
  if (raw === "effect.exitIsFailure") {
    return `def ${leanIdent(name)} {A E : Type} (self : Exit A E) : Bool :=\n  match self with\n  | .Failure _ => true\n  | .Success _ => false`;
  }
  if (raw === "effect.exitMap") {
    return `def ${leanIdent(name)} {A E B : Type} (self : Exit A E) (f : A → B) : Exit B E :=\n  match self with\n  | .Success value => Exit.Success (f value)\n  | .Failure cause => Exit.Failure cause`;
  }
  if (raw === "effect.exitMapError") {
    return `def ${leanIdent(name)} {A E E2 : Type} (self : Exit A E) (f : E → E2) : Exit A E2 :=\n  match self with\n  | .Success value => Exit.Success value\n  | .Failure cause => Exit.Failure (cause.map f)`;
  }
  return undefined;
}

function resolveReexportTarget(
  init: ts.Expression,
  checker: ts.TypeChecker,
  currentFile: ts.SourceFile,
):
  | { readonly kind: "expr"; readonly expr: ts.Expression; readonly sourceFile: ts.SourceFile }
  | { readonly kind: "fn"; readonly fn: ts.FunctionDeclaration; readonly sourceFile: ts.SourceFile }
  | undefined {
  if (!ts.isPropertyAccessExpression(init) && !ts.isIdentifier(init)) return undefined;
  let sym = checker.getSymbolAtLocation(init);
  if (!sym) return undefined;
  if ((sym.flags & ts.SymbolFlags.Alias) !== 0) {
    sym = checker.getAliasedSymbol(sym);
  }
  const decl = sym.valueDeclaration ?? sym.declarations?.[0];
  if (!decl) return undefined;
  const targetSf = decl.getSourceFile();
  if (targetSf.fileName === currentFile.fileName || targetSf.isDeclarationFile) return undefined;
  if (ts.isVariableDeclaration(decl) && decl.initializer) {
    return { kind: "expr", expr: decl.initializer, sourceFile: targetSf };
  }
  if (ts.isFunctionDeclaration(decl) && decl.body) {
    return { kind: "fn", fn: decl, sourceFile: targetSf };
  }
  return undefined;
}

const emitSymbolNode = Effect.fnUntraced(function* (
  node: SymbolNode,
  baseCtx: EmitContext,
  followReexports = false,
  forceTerminationMeasure = false,
): Effect.fn.Return<ReadonlyArray<string>, UnsupportedSyntaxError> {
  const stmt = node.statement;
  if (ts.isImportDeclaration(stmt)) return [];

  if (ts.isClassDeclaration(stmt) && stmt.name) {
    if (baseCtx.plugins && baseCtx.plugins.length > 0) {
      for (const plugin of baseCtx.plugins) {
        if (plugin.lowerClass) {
          const lowered = yield* plugin.lowerClass(stmt, baseCtx);
          if (lowered !== undefined) return [lowered];
        }
      }
    }
    return [yield* emitClassDecl(stmt, baseCtx)];
  }

  if (ts.isTypeAliasDeclaration(stmt)) {
    const name = stmt.name.text;
    const union = baseCtx.unions.get(name);
    if (union) return [emitInductive(union)];
    const struct = baseCtx.structs.get(name);
    if (struct) return [emitStructure(struct)];
    const tparams =
      stmt.typeParameters && stmt.typeParameters.length > 0
        ? ` (${stmt.typeParameters.map((tp) => tp.name.text).join(" ")} : Type)`
        : "";
    const aliasLean = yield* typeNodeToLean(stmt.type, baseCtx.sourceFile);
    return [`abbrev ${name}${tparams} := ${aliasLean}`];
  }

  if (ts.isInterfaceDeclaration(stmt)) {
    const callSig = stmt.members.find(ts.isCallSignatureDeclaration);
    if (callSig && callSig.type) {
      const tparams =
        stmt.typeParameters && stmt.typeParameters.length > 0
          ? ` (${stmt.typeParameters.map((tp) => tp.name.text).join(" ")} : Type)`
          : "";
      const paramTypes = yield* Effect.forEach(callSig.parameters, (p) =>
        p.type ? typeNodeToLean(p.type, baseCtx.sourceFile) : Effect.succeed("Unit"),
      );
      const retType = yield* typeNodeToLean(callSig.type, baseCtx.sourceFile);
      return [`abbrev ${stmt.name.text}${tparams} := ${[...paramTypes, retType].join(" → ")}`];
    }
    const struct = baseCtx.structs.get(stmt.name.text);
    return struct ? [emitStructure(struct)] : [];
  }

  if (ts.isFunctionDeclaration(stmt) && stmt.name && stmt.body) {
    return [yield* emitFunctionDecl(stmt, baseCtx, forceTerminationMeasure)];
  }

  const decl = node.varDecl;
  if (decl && ts.isIdentifier(decl.name) && decl.initializer) {
    const name = decl.name.text;
    const initializer = decl.initializer;
    if (baseCtx.serviceTags.has(name)) return [];

    const internalOpt = tryEmitInternalEffectPrimitive(name, initializer, baseCtx.sourceFile);
    if (internalOpt !== undefined) {
      return [internalOpt];
    }

    if (followReexports) {
      const reexported = resolveReexportTarget(initializer, baseCtx.checker, baseCtx.sourceFile);
      if (reexported) {
        const targetCtx: EmitContext = { ...baseCtx, sourceFile: reexported.sourceFile };
        if (reexported.kind === "fn") {
          const renamed = ts.factory.updateFunctionDeclaration(
            reexported.fn,
            reexported.fn.modifiers,
            reexported.fn.asteriskToken,
            ts.factory.createIdentifier(name),
            reexported.fn.typeParameters,
            reexported.fn.parameters,
            reexported.fn.type,
            reexported.fn.body,
          );
          return [yield* emitFunctionDecl(renamed, targetCtx, forceTerminationMeasure)];
        }
        const targetDual = unwrapDualImpl(reexported.expr);
        if (targetDual) {
          return [yield* emitArrowOrFnExpr(name, targetDual, targetCtx)];
        }
        if (ts.isArrowFunction(reexported.expr) || ts.isFunctionExpression(reexported.expr)) {
          return [yield* emitArrowOrFnExpr(name, reexported.expr, targetCtx)];
        }
      }
    }

    const dualImpl = unwrapDualImpl(initializer);
    if (dualImpl) {
      const fallbackSig = extractFallbackSignature(decl.type, dualImpl.parameters.length);
      return [yield* emitArrowOrFnExpr(name, dualImpl, baseCtx, fallbackSig)];
    }

    const schemaEmission = yield* tryEmitSchemaContract(name, initializer, baseCtx);
    if (Option.isSome(schemaEmission)) {
      return schemaEmission.value.length > 0 ? [schemaEmission.value] : [];
    }

    if (ts.isArrowFunction(initializer) || ts.isFunctionExpression(initializer)) {
      const fallbackSig = extractFallbackSignature(decl.type, initializer.parameters.length);
      return [yield* emitArrowOrFnExpr(name, initializer, baseCtx, fallbackSig)];
    }
    if (isEffectFnCall(initializer)) {
      const genFn = getEffectFnGenerator(initializer);
      return genFn ? [yield* emitEffectFnDecl(name, genFn, baseCtx)] : [];
    }

    const typeAnnotation = decl.type
      ? ` : ${yield* typeNodeToLean(decl.type, baseCtx.sourceFile)}`
      : "";
    const expr = yield* emitExpr(initializer, baseCtx);
    return [`def ${leanIdent(name)}${typeAnnotation} :=\n${indent(expr, 2)}`];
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
