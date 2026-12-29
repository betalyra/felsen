export type ToolDecision =
  | { readonly _tag: "Allow"; readonly remaining: number; readonly audit: string }
  | { readonly _tag: "RequireApproval"; readonly reason: string }
  | { readonly _tag: "Deny"; readonly reason: string };

export function normalizeToolName(raw: string): string {
  return raw.trim().toLowerCase();
}

export function isDestructiveTool(raw: string): boolean {
  const name = normalizeToolName(raw);
  return name.startsWith("delete_") || name.startsWith("drop_") || name.includes("prod");
}

export function minConfidenceForTier(tier: string): number {
  switch (tier) {
    case "read":
      return 0.5;
    case "write":
      return 0.8;
    case "admin":
      return 0.95;
    default:
      return 1;
  }
}

export function evaluateToolCall(
  rawTool: string,
  tier: string,
  estimatedCost: number,
  budget: number,
  confidence: number,
  allowlist: ReadonlySet<string>,
): ToolDecision {
  const tool = normalizeToolName(rawTool);
  if (!Number.isFinite(estimatedCost) || !Number.isFinite(budget) || !Number.isFinite(confidence)) {
    return { _tag: "Deny", reason: "non-finite input" };
  }
  if (estimatedCost < 0 || estimatedCost > budget) {
    return { _tag: "Deny", reason: "budget exceeded" };
  }
  if (allowlist.size > 0 && !allowlist.has(tool)) {
    return { _tag: "Deny", reason: "tool not allowlisted" };
  }
  if (isDestructiveTool(tool)) {
    return { _tag: "RequireApproval", reason: "destructive tool" };
  }
  if (confidence < minConfidenceForTier(tier)) {
    return { _tag: "RequireApproval", reason: "low confidence" };
  }
  return {
    _tag: "Allow",
    remaining: budget - estimatedCost,
    audit: `[${tier}] ${tool}`,
  };
}
