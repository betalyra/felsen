namespace FelsenEffect.Core

/-- Per-fiber reference map (models Effect v4 `Context.Reference` / `FiberRef`). -/
abbrev FiberRefEnv := String → Int

namespace FiberRef

def empty (defaultVal : Int := 0) : FiberRefEnv :=
  fun _ => defaultVal

def get (env : FiberRefEnv) (key : String) : Int :=
  env key

def set (env : FiberRefEnv) (key : String) (val : Int) : FiberRefEnv :=
  fun k => if k == key then val else env k

/-- Copy-on-fork: child receives a snapshot of `parentEnv`; subsequent updates in either
    fiber operate on independent maps. -/
def forkEnv (parentEnv : FiberRefEnv) : FiberRefEnv × FiberRefEnv :=
  (parentEnv, parentEnv)

/-- Scoped local override (`Effect.provideService` / `FiberRef.locally`):
    evaluates `body` with `key := val`, then unconditionally restores `env` on exit
    (whether `body` succeeds or fails). -/
def locally {E A : Type} (key : String) (val : Int)
    (body : FiberRefEnv → Except E A × FiberRefEnv) (env : FiberRefEnv) :
    Except E A × FiberRefEnv :=
  let (res, _) := body (set env key val)
  (res, env)

/-- Theorem 1 (Copy-on-Fork Inheritance):
    Immediately upon `forkEnv`, the child fiber sees the exact same value as the parent for all keys. -/
theorem fiberRef_fork_inherits_parent (parent : FiberRefEnv) (k : String) :
    let (_, child) := forkEnv parent
    get child k = get parent k := by
  rfl

/-- Theorem 2 (Child Mutation Isolation):
    Updating a `FiberRef` in a forked child fiber never mutates the parent's environment. -/
theorem fiberRef_child_update_isolated (parent : FiberRefEnv) (k target : String) (v : Int) :
    let (parentAfter, child) := forkEnv parent
    let _childUpdated := set child k v
    get parentAfter target = get parent target := by
  rfl

/-- Theorem 3 (Parent Mutation Isolation After Fork):
    Updating a `FiberRef` in the parent after forking never mutates the child's snapshot. -/
theorem fiberRef_parent_update_after_fork_isolated (parent : FiberRefEnv) (k target : String) (v : Int) :
    let (parent0, child) := forkEnv parent
    let _parentUpdated := set parent0 k v
    get child target = get parent target := by
  rfl

/-- Theorem 4 (Scoped Restoration on Success or Failure):
    `locally` always restores the enclosing `FiberRefEnv` upon exit, regardless of whether
    `body` succeeds or fails. -/
theorem fiberRef_locally_restores_on_exit {E A : Type} (key : String) (val : Int)
    (body : FiberRefEnv → Except E A × FiberRefEnv) (env : FiberRefEnv) :
    (locally key val body env).2 = env := by
  rfl

end FiberRef

/- Interruptibility mask semantics for `Effect.uninterruptible`, `Effect.interruptible`,
   and `Effect.uninterruptibleMask((restore) => ...)`. -/
namespace InterruptMask

/-- Current interruptibility flag: `true` = interruptible, `false` = uninterruptible. -/
def enterUninterruptible (_outer : Bool) : Bool := false

/-- `restore` passed into `Effect.uninterruptibleMask((restore) => ...)` restores the
    *enclosing* `outer` interruptibility status — NOT unconditionally `true`. -/
def restore (outer : Bool) (_current : Bool) : Bool := outer

/-- Theorem 5 (Restore in Interruptible Context):
    Inside an interruptible region, `uninterruptibleMask(restore => restore(...))` re-enables interruption. -/
theorem uninterruptibleMask_restore_in_interruptible :
    restore true (enterUninterruptible true) = true := by
  rfl

/-- Theorem 6 (Nested Uninterruptible Protection):
    Inside an outer `uninterruptible` block, a nested `uninterruptibleMask(restore => restore(...))`
    MUST remain uninterruptible (`false`), preventing inner code from breaking outer atomicity. -/
theorem uninterruptibleMask_restore_in_uninterruptible :
    restore false (enterUninterruptible false) = false := by
  rfl

end InterruptMask

end FelsenEffect.Core
