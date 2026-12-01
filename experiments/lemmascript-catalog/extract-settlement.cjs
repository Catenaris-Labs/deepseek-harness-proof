// Observe the lookup/deletion and result source written by the batch and recovery
// code. The generated scalars represent IDs, numbers and one Map entry.
const fs = require("node:fs");
const path = require("node:path");
const [compiler, upstream, out] = process.argv.slice(2);
const {ts, parse, decl, only, pinned} = require("./source.cjs")(compiler);
const read = name => parse(fs.readFileSync(path.join(upstream, "packages", name), "utf8"));
const repair = read("core/session/src/repair.ts");
const batch = read("core/tools/src/batch.ts");
// Review the start -> scheduler slot -> commit linkage and Map iteration
// whenever a production method changes, including otherwise skipped branches.
pinned(decl(batch, "runGroup"), "e78c5ff1fffe2371839ee1d4c08410993085a3e393b0aa15f91807b5a54c8c3c");
pinned(decl(batch, "start"), "5e56472b8f0f3d4498009cd753f6e45e775ccffe6d24d6c588d7cd23faa20786");
pinned(decl(batch, "commit"), "de600ad3d188e240e98637de6ba5aa96d8c4e34c37110881b46c030fa6e9fc9e");
const observe = pinned(decl(repair, "observe"), "436a7458a38afe9860d451c4af34d2cfbfec4b5abefb1c6e72574540195ccbd9");
const clause = only(observe, n => ts.isCaseClause(n) && n.expression.text === "tool/result");
const condition = only(clause, ts.isIfStatement);
const lookup = only(clause, n => ts.isCallExpression(n) && n.expression.getText() === "this.pendingCalls.get");
const deletion = only(condition.thenStatement, ts.isCallExpression);
if (decl(clause, "callId").initializer.getText() !== "event.data.message.source.callId" ||
    lookup.arguments[0].getText() !== "callId" || deletion.getText() !== "this.pendingCalls.delete(callId)")
  throw Error("review result lookup and deletion");
const names = new Map([["event.surfaceOp","op"], ["entry !== undefined","sameId"],
  ["entry.turn","turn"],["event.data.turn","resultTurn"],["entry.step","step"],["event.data.step","resultStep"]]);
let predicate = condition.expression.getText();
for (const [from,to] of names) predicate = predicate.replaceAll(from,to);

const append = only(decl(batch,"commit"), n => ts.isCallExpression(n) && n.expression.getText() === "agent!.session.append");
const options = append.arguments[2];
const field = (object, name) => only(object, n => ts.isPropertyAssignment(n) && n.name.getText() === name).initializer;
const maker = decl(read("llm/llm/src/message.ts"), "createToolResultMessage");
const message = only(maker, n => ts.isCallExpression(n) && n.expression.getText() === "createMessage").arguments[0];
if (field(field(message,"source"),"callId").getText() !== "input.callId") throw Error("review message source identity");
if (append.arguments[0].text !== "tool/result" || field(options,"sourceEventSeqs").getText() !== "[callSeq!]" ||
    field(append.arguments[1],"callId").getText() !== "block.id")
  throw Error("review durable result source");
const results = only(repair, n => ts.isMethodDeclaration(n) && n.name.getText() === "results");
pinned(results,"e4e95c7f7ab319b2dd1aa4e5801e1e910d6addbfac731c51c6a3b21b5d0e81ad");
const result = only(results, n => ts.isCallExpression(n) && n.expression.getText() === "results.push");
const row = result.arguments[0];
if (field(row,"seq").getText() !== "SessionSeq(seq++)" ||
    field(row,"sourceEventSeqs").getText() !== "[callSeq]" ||
    decl(results,"started").initializer.getText() !== "callSeq !== undefined")
  throw Error("review recovery sequence numbering");
const errorTag = field(field(row,"error").whenTrue,"code").getText();
const errorValue = decl(repair,errorTag).initializer.getText();
const code = [
  "function resultMatches(op: string, sameId: boolean, turn: number, resultTurn: number, step: number, resultStep: number): boolean { return " + predicate + "; }",
  "function commitOp(): string { return " + field(options, "surfaceOp").getText() + "; }",
  "function startedRecoveryCode(): string { return " + errorValue + "; }",
  "function recoveryNext(seq: number): number { return seq + 1; }",
  ""
];
fs.writeFileSync(path.join(out,"SettlementProgram.ts"),code.join("\n"));
