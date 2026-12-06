const fs = require("node:fs");
const path = require("node:path");
const [compiler, dsh, out] = process.argv.slice(2);
const { decl, pinned, ts } = require("../lemmascript-catalog/source.cjs")(compiler);
const { file } = require("./source-fixture.cjs")(compiler, dsh);
const source = name => file("subprocess/subprocess-local/src/" + name + ".ts");
const owner = pinned(decl(source("spawn"), "fallbackOwner"),
  "9422d3f3c5a85e88c97ae6a3d93d3e10e652b9d8a77c8f41606c8c3f4b173a31");
const inspector = source("process-inspector");
pinned(decl(inspector, "linuxProcessGroupLiveMember"),
  "2eef6acb154f3e05660704b66c0aeba536574d2cfdcf6a1c0c81547a4167ecc8");
pinned(decl(inspector, "quiescent"), "3e896f18f51ad4778c2bcae3d2043ea65fceba4e0057e552566cee371af4ab12");
const select = pinned(decl(source("index"), "selectContainmentMode"),
  "9cb36a69e75e57108e61e388a2308341fb432fcc5483a785eabbe09cffa6cddd");

// Supply host observations as parameters. Preserve the original branch order,
// return expressions and catch branches. The cached Linux PID only affects
// the next read, which is an input to that invocation.
const [first, windows, probe] = decl(owner, "alive").initializer.body.statements;
const [, linux, present] = probe.tryBlock.statements;
const [, missing, denied, other] = probe.catchClause.block.statements;
const project = node => node.getText()
  .replaceAll("pid === undefined", "!hasPid")
  .replaceAll("child.exitCode === null", "exitPending")
  .replaceAll("child.signalCode === null", "signalPending")
  .replaceAll("member === false", "quietGroup");
const branch = node => "if (" + project(node.expression) + ") " + project(node.thenStatement) + ";";

const [linuxSelection, winSelection] = select.body.statements.filter(ts.isIfStatement);
const scope = linuxSelection.thenStatement.statements.find(ts.isIfStatement);
const job = winSelection.thenStatement.statements.find(ts.isIfStatement);
const scopeReturn = scope.thenStatement.statements.find(ts.isReturnStatement);
const fallback = select.body.statements.at(-1);
fs.writeFileSync(path.join(out, "FallbackRangeProgram.ts"), [
  "function fallbackAlive(stopped: boolean, hasPid: boolean, platform: string, directSettled: boolean, " +
    "exitPending: boolean, signalPending: boolean, probeOK: boolean, code: string, quietGroup: boolean): boolean {",
  branch(first), branch(windows), "if (probeOK) {",
  "if (" + project(linux.expression) + ") {", branch(linux.thenStatement.statements[1]), "}",
  project(present) + "; }", branch(missing), branch(denied), project(other) + "; }",
  "function localContainment(platform: string, kind: string, scopeAvailable: boolean, available: boolean): string {",
  "if (" + project(linuxSelection.expression) + ") { if (" +
    scope.expression.getText().replace("decision.kind === 'scope'", "scopeAvailable") + ") " + project(scopeReturn) + "; }",
  "if (" + project(winSelection.expression) + ") { " + branch(job) + " }", project(fallback) + "; }",
].join("\n") + "\n");
