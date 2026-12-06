const fs = require("node:fs"), path = require("node:path");
const [compiler, dsh, out] = process.argv.slice(2);
const { file } = require("./source-fixture.cjs")(compiler, dsh);
const { ts, decl, only, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const tree = file("subprocess/subprocess-local/src/linux-scope.ts");
const cls = pinned(only(tree, n => ts.isClassDeclaration(n) && n.name?.text === "SystemdScopeOwner"),
  "968b28b84d66dd617e145ef8ec7c6488fd43b3bf6b289f4e0ce0cd9ab1db482c");
const launch = pinned(decl(tree, "launchLinuxScope"), "5a6dd6b5624619c14cb735054cb1a15539ba50a74a4c13b633c370a2e087ffe3");
pinned(decl(tree, "MISSING_UNIT"), "5391f6d848a5541d54ba6373ca3eb3ebb92b452f41dc0f33fe3cca4aa9f0a312");
const scopeArgs = pinned(decl(tree, "scopeArgs"), "840f62ada63e180e0742a7b8543ec4dc9824c836d25af6db21353fa2d27c88fb");
function unitTemplate(node) {
  const template = only(node, n => ts.isTemplateExpression(n) &&
    n.templateSpans.length === 1 && n.templateSpans[0].expression.getText() === "unitBase");
  return JSON.stringify(template.head.text) + " + unitBase + " + JSON.stringify(template.templateSpans[0].literal.text);
}
const body = name => decl(cls, name).body.statements;
const range = body("rangeActive"), success = range[6].thenStatement.statements;
const absent = body("absentUnit");
function condition(node) {
  return node.expression.getText()
    .replaceAll("this.terminationRequested", "requested").replaceAll("tasksCurrent === 0", "zero")
    .replaceAll("this.direct.running()", "running").replaceAll("existsSync(this.startup.files.requestPath)", "requestExists")
    .replaceAll("this.establishment === 'established'", "established")
    .replaceAll("this.killFailure !== undefined", "killFailed")
    .replaceAll("this.directKillSettlement !== undefined", "barrier");
}
const allowed = only(success[5].expression, ts.isArrayLiteralExpression);
const active = allowed.elements.map(x => "activeState === " + x.getText()).join(" || ");
// Return strings retain which branch supplied the evidence. Promise, I/O and
// exception outcomes are supplied to these pure decisions by the trace model.
fs.writeFileSync(path.join(out, "SystemdScopeProgram.ts"), [
  "function scopeLaunchArg(unitBase: string): string { return " + unitTemplate(scopeArgs) + "; }",
  "function scopeObservedUnit(unitBase: string): string { return " + unitTemplate(launch) + "; }",
  "function scopeUnit(loadState: string, activeState: string): string {",
  "if (" + condition(success[1]) + ") return 'missing';",
  "if (" + condition(success[2]) + ") return 'badLoad';",
  "if (" + condition(success[4]) + ") return 'terminal';",
  "if (" + active + ") return 'working'; return 'badActive'; }",
  "function scopeEmpty(requested: boolean, zero: boolean, running: boolean, requestExists: boolean): boolean {",
  "return " + condition(body("emptyRange")[0]) + "; }",
  "function scopeMissing(established: boolean, running: boolean, requestExists: boolean, killFailed: boolean): string {",
  "if (" + condition(absent[1]) + ") return 'stop'; if (" + condition(absent[2]) +
    ") return 'stop'; if (" + condition(absent[3]) + ") return 'error'; return 'poll'; }",
  "function scopeRequery(directRunning: boolean, barrier: boolean): boolean { return " +
    condition(success[7].thenStatement.statements[0]) + "; }",
].join("\n") + "\n");
