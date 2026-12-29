import Felsen.Prelude
import FelsenFloat.Prelude

/- BEGIN GENERATED: agentGuard.ts -/
namespace Generated.AgentGuard

open Felsen

inductive ToolDecision where
  | Allow (remaining : FloatLib.Floats.Binary64) (audit : String)
  | RequireApproval (reason : String)
  | Deny (reason : String)
  deriving Repr, DecidableEq

def normalizeToolName (raw : String) : String :=
  ((raw.trimAscii.toString).toLower)

def isDestructiveTool (raw : String) : Bool :=
  let name := (normalizeToolName raw)
  (((name.startsWith "delete_") || (name.startsWith "drop_")) || (if "prod" == "" then true else decide ((name.splitOn "prod").length > 1)))

def minConfidenceForTier (tier : String) : FloatLib.Floats.Binary64 :=
  match tier with
  | "read" =>
    (0.5 : FloatLib.Floats.Binary64)
  | "write" =>
    (0.8 : FloatLib.Floats.Binary64)
  | "admin" =>
    (0.95 : FloatLib.Floats.Binary64)
  | _ =>
    (1 : FloatLib.Floats.Binary64)

def evaluateToolCall (rawTool : String) (tier : String) (estimatedCost : FloatLib.Floats.Binary64) (budget : FloatLib.Floats.Binary64) (confidence : FloatLib.Floats.Binary64) (allowlist : Std.ExtHashSet String) : ToolDecision :=
  let tool := (normalizeToolName rawTool)
  if (((!(FelsenFloat.isFinite estimatedCost)) || (!(FelsenFloat.isFinite budget))) || (!(FelsenFloat.isFinite confidence))) then
    ToolDecision.Deny ("non-finite input")
  else
    if ((decide (estimatedCost < (0 : FloatLib.Floats.Binary64))) || (decide (estimatedCost > budget))) then
      ToolDecision.Deny ("budget exceeded")
    else
      if ((decide ((Int.ofNat allowlist.size) > (0 : Int))) && (!(allowlist.contains tool))) then
        ToolDecision.Deny ("tool not allowlisted")
      else
        if (isDestructiveTool tool) then
          ToolDecision.RequireApproval ("destructive tool")
        else
          if (confidence < (minConfidenceForTier tier)) then
            ToolDecision.RequireApproval ("low confidence")
          else
            ToolDecision.Allow (budget - estimatedCost) ("[" ++ tier ++ "] " ++ tool)

end Generated.AgentGuard
/- END GENERATED: agentGuard.ts -/

namespace AgentGuardProofs

open Generated.AgentGuard
open FloatLib.Floats

/-- Non-finite estimated cost (NaN / ±Infinity) is *always* denied regardless of tool or tier. -/
theorem non_finite_cost_always_denied
    (rawTool tier : String) (cost budget conf : Binary64) (allowlist : Std.ExtHashSet String)
    (h : FelsenFloat.isFinite cost = false) :
    evaluateToolCall rawTool tier cost budget conf allowlist =
      ToolDecision.Deny "non-finite input" := by
  simp [evaluateToolCall, h]

/-- Negative estimated cost is *always* denied on finite inputs. -/
theorem negative_cost_always_denied
    (rawTool tier : String) (cost budget conf : Binary64) (allowlist : Std.ExtHashSet String)
    (hf1 : FelsenFloat.isFinite cost = true)
    (hf2 : FelsenFloat.isFinite budget = true)
    (hf3 : FelsenFloat.isFinite conf = true)
    (hneg : cost < (0 : Binary64)) :
    evaluateToolCall rawTool tier cost budget conf allowlist =
      ToolDecision.Deny "budget exceeded" := by
  simp [evaluateToolCall, hf1, hf2, hf3, hneg]

/-- Any call whose estimated cost exceeds budget is *always* denied on finite inputs. -/
theorem over_budget_always_denied
    (rawTool tier : String) (cost budget conf : Binary64) (allowlist : Std.ExtHashSet String)
    (hf1 : FelsenFloat.isFinite cost = true)
    (hf2 : FelsenFloat.isFinite budget = true)
    (hf3 : FelsenFloat.isFinite conf = true)
    (hover : cost > budget) :
    evaluateToolCall rawTool tier cost budget conf allowlist =
      ToolDecision.Deny "budget exceeded" := by
  simp [evaluateToolCall, hf1, hf2, hf3, hover]

/-- When an allowlist is non-empty, any tool not in it is denied. -/
theorem unallowlisted_tool_denied
    (rawTool tier : String) (cost budget conf : Binary64) (allowlist : Std.ExtHashSet String)
    (hf1 : FelsenFloat.isFinite cost = true)
    (hf2 : FelsenFloat.isFinite budget = true)
    (hf3 : FelsenFloat.isFinite conf = true)
    (hnonneg : ¬(cost < (0 : Binary64)))
    (hinbudget : ¬(cost > budget))
    (hsize : (Int.ofNat allowlist.size) > 0)
    (hnot : allowlist.contains (normalizeToolName rawTool) = false) :
    evaluateToolCall rawTool tier cost budget conf allowlist =
      ToolDecision.Deny "tool not allowlisted" := by
  simp [evaluateToolCall, hf1, hf2, hf3, hnonneg, hinbudget, hnot]
  intro hzero
  simp [hzero] at hsize

/-- A destructive tool can *never* be auto-allowed (`ToolDecision.Allow`), for any inputs. -/
theorem destructive_tool_never_auto_allowed
    (rawTool tier : String) (cost budget conf : Binary64) (allowlist : Std.ExtHashSet String)
    (hdestr : isDestructiveTool (normalizeToolName rawTool) = true)
    (rem : Binary64) (audit : String) :
    evaluateToolCall rawTool tier cost budget conf allowlist ≠ ToolDecision.Allow rem audit := by
  unfold evaluateToolCall
  dsimp only
  split_ifs <;> simp_all

/-- Unknown tiers default to the strictest confidence threshold (`1.0`). -/
theorem unknown_tier_requires_full_confidence :
    minConfidenceForTier "unknown" = (1 : Binary64) := by
  simp [minConfidenceForTier]

end AgentGuardProofs
