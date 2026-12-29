import ts from "typescript";

export interface SymbolNode {
  /** Unique key: `${sourceFile.fileName}::${name}` */
  readonly id: string;
  /** Emitted name in the target Lean module */
  readonly name: string;
  /** The AST statement/declaration to emit */
  readonly statement: ts.Statement;
  /** For VariableStatement, the specific VariableDeclaration */
  readonly varDecl?: ts.VariableDeclaration;
  /** The SourceFile where this declaration lives */
  readonly sourceFile: ts.SourceFile;
  /** Whether this is a type-level declaration (interface / type alias / class) */
  readonly isTypeDecl: boolean;
  /** Direct dependency IDs within the extracted graph */
  readonly deps: ReadonlyArray<string>;
}

export interface SymbolScc {
  /** Nodes in this strongly connected component (size > 1 means mutual recursion) */
  readonly nodes: ReadonlyArray<SymbolNode>;
  readonly isMutuallyRecursive: boolean;
}

function getStatementSymbolName(stmt: ts.Statement): string | undefined {
  if (ts.isFunctionDeclaration(stmt) && stmt.name) return stmt.name.text;
  if (ts.isInterfaceDeclaration(stmt)) return stmt.name.text;
  if (ts.isTypeAliasDeclaration(stmt)) return stmt.name.text;
  if (ts.isClassDeclaration(stmt) && stmt.name) return stmt.name.text;
  return undefined;
}

function isTypeStatement(stmt: ts.Statement): boolean {
  return (
    ts.isInterfaceDeclaration(stmt) ||
    ts.isTypeAliasDeclaration(stmt) ||
    ts.isClassDeclaration(stmt)
  );
}

/**
 * Collects top-level declarations in `sourceFile` (and optionally transitively
 * referenced declarations across local files when `followReexports` is true),
 * builds their dependency graph via the TypeScript `TypeChecker`, and returns
 * Strongly Connected Components in dependency-first (reverse topological) order
 * using Tarjan's algorithm.
 */
export function buildDependencyOrder(
  sourceFile: ts.SourceFile,
  checker: ts.TypeChecker,
  symbols?: ReadonlySet<string>,
  followReexports = false,
): ReadonlyArray<SymbolScc> {
  // Index all local top-level declarations in a given SourceFile by symbol name
  const fileDeclIndex = new Map<string, Map<string, { stmt: ts.Statement; varDecl?: ts.VariableDeclaration }>>();

  const indexFile = (sf: ts.SourceFile): Map<string, { stmt: ts.Statement; varDecl?: ts.VariableDeclaration }> => {
    const existing = fileDeclIndex.get(sf.fileName);
    if (existing) return existing;
    const map = new Map<string, { stmt: ts.Statement; varDecl?: ts.VariableDeclaration }>();
    for (const stmt of sf.statements) {
      const symName = getStatementSymbolName(stmt);
      if (symName) {
        map.set(symName, { stmt });
      } else if (ts.isVariableStatement(stmt)) {
        for (const decl of stmt.declarationList.declarations) {
          if (ts.isIdentifier(decl.name)) {
            map.set(decl.name.text, { stmt, varDecl: decl });
          }
        }
      }
    }
    fileDeclIndex.set(sf.fileName, map);
    return map;
  };

  const rootIndex = indexFile(sourceFile);
  const nodesById = new Map<string, {
    id: string;
    name: string;
    statement: ts.Statement;
    varDecl?: ts.VariableDeclaration;
    sourceFile: ts.SourceFile;
    isTypeDecl: boolean;
    deps: Set<string>;
  }>();

  const makeId = (sf: ts.SourceFile, name: string): string => `${sf.fileName}::${name}`;

  // Seed worklist from root file statements
  const worklist: Array<{
    name: string;
    stmt: ts.Statement;
    varDecl?: ts.VariableDeclaration;
    sf: ts.SourceFile;
  }> = [];

  for (const stmt of sourceFile.statements) {
    if (ts.isImportDeclaration(stmt)) continue;
    const symName = getStatementSymbolName(stmt);
    if (symName) {
      if (!symbols || symbols.has(symName)) {
        worklist.push({ name: symName, stmt, sf: sourceFile });
      }
    } else if (ts.isVariableStatement(stmt)) {
      for (const decl of stmt.declarationList.declarations) {
        if (!ts.isIdentifier(decl.name)) continue;
        const name = decl.name.text;
        if (!symbols || symbols.has(name)) {
          worklist.push({ name, stmt, varDecl: decl, sf: sourceFile });
        }
      }
    }
  }

  // BFS/DFS to discover transitive dependencies
  const visitedIds = new Set<string>();
  const exportedNameByTargetId = new Map<string, string>();

  while (worklist.length > 0) {
    const item = worklist.shift()!;
    const id = makeId(item.sf, item.name);
    if (visitedIds.has(id)) continue;
    visitedIds.add(id);

    const deps = new Set<string>();
    const nodeEntry = {
      id,
      name: item.name,
      statement: item.stmt,
      ...(item.varDecl ? { varDecl: item.varDecl } : {}),
      sourceFile: item.sf,
      isTypeDecl: isTypeStatement(item.stmt),
      deps,
    };
    nodesById.set(id, nodeEntry);

    // Determine AST subtree to scan for references
    let scanRoot: ts.Node = item.varDecl ?? item.stmt;
    let scanSf = item.sf;

    // If this is a re-export `export const foo = internal.bar` and followReexports is enabled,
    // also scan the resolved target's implementation body for transitive dependencies!
    if (
      followReexports &&
      item.varDecl?.initializer &&
      (ts.isPropertyAccessExpression(item.varDecl.initializer) ||
        ts.isIdentifier(item.varDecl.initializer))
    ) {
      let sym = checker.getSymbolAtLocation(item.varDecl.initializer);
      if (sym && (sym.flags & ts.SymbolFlags.Alias) !== 0) {
        sym = checker.getAliasedSymbol(sym);
      }
      const targetDecl = sym?.valueDeclaration ?? sym?.declarations?.[0];
      if (targetDecl && !targetDecl.getSourceFile().isDeclarationFile) {
        scanRoot = targetDecl;
        scanSf = targetDecl.getSourceFile();
        exportedNameByTargetId.set(makeId(scanSf, sym!.name), id);
      }
    }

    const scanReferences = (n: ts.Node): void => {
      // Skip JS-only protocol keys (`[TypeId]: typeof TypeId`), heritage clauses (`extends Pipeable`),
      // and union-member interfaces that are inlined as inductive variants of a tagged union.
      if (
        ts.isComputedPropertyName(n) ||
        ts.isTypeQueryNode(n) ||
        ts.isHeritageClause(n) ||
        (ts.isPropertySignature(n) && ts.isComputedPropertyName(n.name))
      ) {
        return;
      }
      if (ts.isTypeAliasDeclaration(n) && ts.isUnionTypeNode(n.type)) {
        // Tagged union aliases (e.g. `type Reason<E> = Fail<E> | Die | Interrupt`) inline
        // their member interfaces directly via `collectTypeAlias`; don't pull them as separate structs.
        return;
      }
      if (ts.isIdentifier(n)) {
        // Skip declaration names themselves and property access RHS (`.foo`)
        if (ts.isPropertyAccessExpression(n.parent) && n.parent.name === n) {
          return;
        }
        let refSym = checker.getSymbolAtLocation(n);
        if (refSym && (refSym.flags & ts.SymbolFlags.Alias) !== 0) {
          refSym = checker.getAliasedSymbol(refSym);
        }
        const decl = refSym?.valueDeclaration ?? refSym?.declarations?.[0];
        if (decl && !decl.getSourceFile().isDeclarationFile) {
          const refSf = decl.getSourceFile();
          const refName = refSym!.name;
          const refTargetId = makeId(refSf, refName);

          // Check if this target is already mapped to a root exported symbol
          const aliasedRootId = exportedNameByTargetId.get(refTargetId);
          if (aliasedRootId && aliasedRootId !== id) {
            deps.add(aliasedRootId);
          } else if (refSf.fileName === sourceFile.fileName) {
            const localEntry = rootIndex.get(refName);
            if (localEntry && refTargetId !== id) {
              // If selective `symbols` mode + `followReexports`, pull in transitive helpers automatically!
              if (followReexports || !symbols || symbols.has(refName)) {
                deps.add(refTargetId);
                if (!visitedIds.has(refTargetId)) {
                  worklist.push({
                    name: refName,
                    stmt: localEntry.stmt,
                    ...(localEntry.varDecl ? { varDecl: localEntry.varDecl } : {}),
                    sf: sourceFile,
                  });
                }
              }
            }
          } else if (followReexports) {
            // Helper referenced by a re-exported implementation across local/internal files
            const internalIndex = indexFile(refSf);
            const internalEntry = internalIndex.get(refName);
            // If root file also re-exports this symbol by name, depend on the root symbol instead
            if (rootIndex.has(refName)) {
              const rootSymId = makeId(sourceFile, refName);
              if (rootSymId !== id) {
                deps.add(rootSymId);
                if (!visitedIds.has(rootSymId)) {
                  const re = rootIndex.get(refName)!;
                  worklist.push({
                    name: refName,
                    stmt: re.stmt,
                    ...(re.varDecl ? { varDecl: re.varDecl } : {}),
                    sf: sourceFile,
                  });
                }
              }
            } else if (internalEntry && refTargetId !== id) {
              deps.add(refTargetId);
              if (!visitedIds.has(refTargetId)) {
                worklist.push({
                  name: refName,
                  stmt: internalEntry.stmt,
                  ...(internalEntry.varDecl ? { varDecl: internalEntry.varDecl } : {}),
                  sf: refSf,
                });
              }
            }
          }
        }
      }
      ts.forEachChild(n, scanReferences);
    };

    scanReferences(scanRoot);
  }

  // Tarjan's Strongly Connected Components algorithm
  // Produces SCCs directly in reverse topological (dependency-first) order!
  let nextIndex = 0;
  const indexMap = new Map<string, number>();
  const lowlink = new Map<string, number>();
  const onStack = new Set<string>();
  const stack: Array<string> = [];
  const sccs: Array<SymbolScc> = [];

  const strongConnect = (vId: string): void => {
    indexMap.set(vId, nextIndex);
    lowlink.set(vId, nextIndex);
    nextIndex += 1;
    stack.push(vId);
    onStack.add(vId);

    const vNode = nodesById.get(vId)!;
    for (const wId of vNode.deps) {
      if (!nodesById.has(wId)) continue;
      if (!indexMap.has(wId)) {
        strongConnect(wId);
        lowlink.set(vId, Math.min(lowlink.get(vId)!, lowlink.get(wId)!));
      } else if (onStack.has(wId)) {
        lowlink.set(vId, Math.min(lowlink.get(vId)!, indexMap.get(wId)!));
      }
    }

    if (lowlink.get(vId) === indexMap.get(vId)) {
      const comp: Array<SymbolNode> = [];
      while (stack.length > 0) {
        const wId = stack.pop()!;
        onStack.delete(wId);
        const raw = nodesById.get(wId)!;
        comp.push({
          id: raw.id,
          name: raw.name,
          statement: raw.statement,
          ...(raw.varDecl ? { varDecl: raw.varDecl } : {}),
          sourceFile: raw.sourceFile,
          isTypeDecl: raw.isTypeDecl,
          deps: [...raw.deps],
        });
        if (wId === vId) break;
      }
      // Preserve source order within an SCC
      comp.reverse();
      sccs.push({
        nodes: comp,
        isMutuallyRecursive: comp.length > 1 && comp.every((n) => !n.isTypeDecl),
      });
    }
  };

  for (const id of nodesById.keys()) {
    if (!indexMap.has(id)) {
      strongConnect(id);
    }
  }

  return sccs;
}
