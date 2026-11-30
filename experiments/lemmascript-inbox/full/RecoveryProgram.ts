type RecoveryOp = "loadMove" | "removeMove" | "appendMove" | "readSplice" | "spliceQueue" | "registerRemoved" | "forgetInserted" | "forgetId" | "clearClaims"
function eventOps(tag: string): RecoveryOp[] {
  if (tag === "agent/inbox/moved") return ["loadMove", "removeMove", "appendMove"];
  if (tag === "agent/inbox/spliced") return ["readSplice", "spliceQueue", "registerRemoved", "forgetInserted"];
  if (tag === "user/message") return ["forgetId"];
  if (tag === "turn/start" || tag === "step/end" || tag === "turn/end") return ["clearClaims"];
  return [];
}
function targetOrder(): string[] { return ["next-step","next-turn"]; }
function invalidMove(safeIndex: boolean, found: boolean, sourceId: string, requestedId: string, to: number, nextStepLength: number): boolean {
  return !safeIndex || !found || sourceId !== requestedId || to !== nextStepLength
}
