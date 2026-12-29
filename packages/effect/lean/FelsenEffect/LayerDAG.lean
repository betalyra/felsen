import FelsenEffect.Scope

namespace FelsenEffect.Core

/-- Specification of a scoped `Layer` node in a dependency DAG. -/
structure LayerNode where
  id : String
  deps : List String := []
  shouldFail : Bool := false
  deriving Repr, DecidableEq

/-- Result of attempting to build a scoped Layer DAG. -/
structure LayerBuildState where
  memoized : List String := []
  acquiredLog : List String := []
  scope : ScopeState := Scope.make
  failedAt : Option String := none
  deriving Repr, DecidableEq

namespace LayerDAG

def findNode (graph : List LayerNode) (id : String) : Option LayerNode :=
  graph.find? (fun n => n.id == id)

/-- Recursive memoized DAG builder with LIFO `Scope` finalizer registration and
    immediate rollback (`Scope.close`) if any node fails to acquire. -/
def buildWithFuel (graph : List LayerNode) (id : String) (st : LayerBuildState) : Nat → LayerBuildState
  | 0 => st
  | fuel + 1 =>
    if st.failedAt.isSome then st
    else if st.memoized.contains id then st
    else
      match findNode graph id with
      | none =>
        { st with failedAt := some id, scope := Scope.close st.scope }
      | some node =>
        let afterDeps := node.deps.foldl (fun acc depId => buildWithFuel graph depId acc fuel) st
        if afterDeps.failedAt.isSome then
          afterDeps
        else if node.shouldFail then
          { afterDeps with
            failedAt := some node.id,
            scope := Scope.close afterDeps.scope }
        else
          { afterDeps with
            memoized := afterDeps.memoized ++ [node.id],
            acquiredLog := afterDeps.acquiredLog ++ [node.id],
            scope := Scope.addFinalizer afterDeps.scope ⟨s!"rel:{node.id}"⟩ }

def build (graph : List LayerNode) (rootId : String) : LayerBuildState :=
  buildWithFuel graph rootId {} (graph.length + 2)

/-- Canonical diamond DAG: `D` depends on `B` and `C`, both of which depend on shared layer `A`. -/
def diamondGraph (failD : Bool := false) : List LayerNode :=
  [ { id := "A", deps := [], shouldFail := false },
    { id := "B", deps := ["A"], shouldFail := false },
    { id := "C", deps := ["A"], shouldFail := false },
    { id := "D", deps := ["B", "C"], shouldFail := failD } ]

/-- Theorem 1 (Diamond Deduplication):
    In a diamond `A -> B`, `A -> C`, `(B, C) -> D`, shared layer `A` is acquired *exactly once*
    (`["A", "B", "C", "D"]`) and the scope remains open on success. -/
theorem layerDAG_diamond_built_once :
    let res := build (diamondGraph false) "D"
    res.failedAt = none
    ∧ res.acquiredLog = ["A", "B", "C", "D"]
    ∧ res.scope.closed = false := by
  decide

/-- Theorem 2 (Diamond Failure Rollback in Exact LIFO Order):
    When `D` fails after `A`, `B`, `C` have been acquired, `build` closes the scope immediately
    and releases `C`, `B`, `A` in exact reverse acquisition order (`["rel:C", "rel:B", "rel:A"]`),
    never releasing `A` twice and never releasing `D`. -/
theorem layerDAG_diamond_failure_rolls_back_lifo :
    let res := build (diamondGraph true) "D"
    res.failedAt = some "D"
    ∧ res.acquiredLog = ["A", "B", "C"]
    ∧ res.scope.closed = true
    ∧ res.scope.executed = ["rel:C", "rel:B", "rel:A"] := by
  decide

/-- Theorem 3 (Close After Success Releases All Acquired Layers in Exact Reverse LIFO Order):
    Closing the scope after a successful diamond build releases `D`, `C`, `B`, `A` once each. -/
theorem layerDAG_diamond_close_releases_lifo :
    let res := build (diamondGraph false) "D"
    (Scope.close res.scope).executed = ["rel:D", "rel:C", "rel:B", "rel:A"] := by
  decide

/-- Theorem 4 (Memoization Idempotence):
    Building an already-memoized layer is a no-op (never re-acquires or re-registers finalizers). -/
theorem layerDAG_memoized_noop (graph : List LayerNode) (id : String) (st : LayerBuildState)
    (fuel : Nat) (hopen : st.failedAt = none) (hmemo : st.memoized.contains id = true) :
    buildWithFuel graph id st (fuel + 1) = st := by
  unfold buildWithFuel
  simp only [hopen, hmemo, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

end LayerDAG

end FelsenEffect.Core
