import { describe, expect, it } from "vitest";
import {
  evaluateToolCall,
  isDestructiveTool,
  minConfidenceForTier,
  normalizeToolName,
} from "../src/verified/agentGuard.js";

describe("agentGuard dogfooding (String + Set + switch + FloatLib)", () => {
  it("normalizes tool names and detects destructive operations", () => {
    expect(normalizeToolName("  DELETE_User  ")).toBe("delete_user");
    expect(isDestructiveTool("  DELETE_User  ")).toBe(true);
    expect(isDestructiveTool("deploy_prod_db")).toBe(true);
    expect(isDestructiveTool("read_metrics")).toBe(false);
  });

  it("denies non-finite inputs, over-budget calls, and non-allowlisted tools", () => {
    const allowed = new Set(["read_metrics", "delete_cache"]);
    expect(evaluateToolCall("read_metrics", "read", Number.NaN, 10, 0.9, allowed)._tag).toBe("Deny");
    expect(evaluateToolCall("read_metrics", "read", 12, 10, 0.9, allowed)._tag).toBe("Deny");
    expect(evaluateToolCall("shell_exec", "read", 1, 10, 0.9, allowed)._tag).toBe("Deny");
  });

  it("requires approval for destructive tools or low confidence, and allows safe calls", () => {
    const allowed = new Set(["read_metrics", "delete_cache"]);
    expect(evaluateToolCall("DELETE_cache", "read", 1, 10, 0.99, allowed)._tag).toBe(
      "RequireApproval",
    );
    expect(evaluateToolCall("read_metrics", "admin", 1, 10, 0.9, allowed)._tag).toBe(
      "RequireApproval",
    );
    const ok = evaluateToolCall("  Read_Metrics ", "read", 2.5, 10, 0.75, allowed);
    expect(ok).toEqual({
      _tag: "Allow",
      remaining: 7.5,
      audit: "[read] read_metrics",
    });
    expect(minConfidenceForTier("unknown")).toBe(1);
  });
});
