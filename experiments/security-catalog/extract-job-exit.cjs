const fs = require("node:fs"), path = require("node:path");
const [compiler, dsh, out] = process.argv.slice(2);
const { file } = require("./source-fixture.cjs")(compiler, dsh);
const { ts, decl, only, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const local = name => file("subprocess/subprocess-local/src/" + name + ".ts");
const cls = (tree, name) => only(tree, n => ts.isClassDeclaration(n) && n.name?.text === name);
const launch = pinned(decl(local("windows-job"), "launchWindowsJob"),
  "51dbd2a44ca4c5f69593f9f4d3a3733f7ab9156ef00f01f4bf5a140de1c491ed");
pinned(cls(local("windows-job"), "WindowsJobOwner"), "6e25bf9ef8183612df8ef620cb95c96231a45ad009c1db36cf9a1391df43e598");
pinned(decl(local("runner-protocol"), "parseWindowsRunnerResult"), "1f35fe21de30a630b34ed82a61734a9a5bc1f9cde2460d7880a8fc8a32dc50f9");
const runner = pinned(cls(local("spawn-runner"), "WindowsJobRunner"),
  "5e74277b191fad474c44b1ef547547bdff06f01ed364973b5c6a0c3c97bedf1d");
const native = file("subprocess/win32-process/src/process.ts");
const empty = pinned(decl(native, "isJobEmpty"),
  "cf2f03b7261a1c4431eb558dd0b75f566c3d17ae7ce4fc7eb0dd6adde2791ad4");
const settle = decl(launch, "settleRange").initializer.body.statements;
const cond = n => n.expression.getText()
  .replace("runnerExit === undefined", "!exitSeen")
  .replace("exitCode === 0 && signal === null", "cleanExit")
  .replace("directResultType !== undefined", "resultSeen");
const clean = settle[2].thenStatement.statements;
const poll = decl(runner, "poll"), publish = decl(runner, "publishTerminalResult");
const at = (root, test) => only(root, n => ts.isIfStatement(n) && n.expression.getText() === test);
const delivered = at(poll, "this.resultDelivered");
const jobReleased = at(publish, "this.jobHandle === undefined");
// Resolve handle expressions at successful return, storage, query and close
// back to the native Job and the decoded direct-process handle.
const shared = pinned(decl(native, "spawnJobProcess"), "99f7f6314c0c0756589aeb9e1de2b192c1aed31e1ac4f28d0cde3b4e4194f6c7");
pinned(decl(native, "spawnCurrentTokenJobProcess"), "54ed5b0677cc2a7b8c2be7fe887ac78dcba57e4c372b7c0fc40e07c8f59ebf26");
const origins = new Map([["job", "job"], ["info.hProcess", "_processHandle"]]);
for (const field of shared.body.statements.at(-1).expression.properties) {
  const value = (field.initializer ?? field.name).getText();
  if (origins.has(value)) origins.set("spawned." + field.name.getText(), origins.get(value));
}
for (const field of ["processHandle", "jobHandle"]) {
  const target = "this." + field;
  const store = only(decl(runner, "start"), n => ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && n.left.getText() === target);
  origins.set(target, origins.get(store.right.getText()));
}
const call = (tree, name) => only(tree, n => ts.isCallExpression(n) && n.expression.getText() === name);
const close = only(poll, n => ts.isCallExpression(n) && n.arguments[2]?.text === "ordinary process Job");
const handle = (node, index) => {
  const value = origins.get(node.arguments[index].getText());
  if (!value) throw Error("unresolved handle in " + node.getText());
  return value;
};
const projectHandle = (name, node, i) => "function " + name +
  "(job: number, _processHandle: number): number { return " + handle(node, i) + "; }";
fs.writeFileSync(path.join(out, "JobExitProgram.ts"), [
  projectHandle("jobAssignedHandle", call(shared, "api.assignProcessToJobObject"), 0),
  projectHandle("jobCountedHandle", call(poll, "this.internals.isJobEmpty"), 1),
  projectHandle("jobClosedHandle", close, 1),
  "function jobParentGate(runnerSpawned: boolean, exitSeen: boolean, cleanExit: boolean, resultSeen: boolean, ipcDisconnected: boolean): string {",
  "if (" + cond(settle[0]) + ") return 'pending'; if (" + cond(settle[2]) + ") {",
  "if (" + cond(clean[0]) + ") return 'ok'; if (" + cond(clean[1]) + ") return 'pending'; } return 'error'; }",
  "function jobEmptyCount(active: number): boolean { return " + empty.body.statements.at(-1).expression.getText()
    .replace("information.readUInt32LE(abi.JOBOBJECT_BASIC_ACCOUNTING_ACTIVE_PROCESSES_OFFSET)", "active") + "; }",
  "function finishOnJobClose(resultDelivered: boolean): boolean { return " +
    delivered.expression.getText().replace("this.", "") + "; }",
  "function finishOnDelivery(jobClosed: boolean): boolean { return " +
    jobReleased.expression.getText().replace("this.jobHandle === undefined", "jobClosed") + "; }",
].join("\n") + "\n");
