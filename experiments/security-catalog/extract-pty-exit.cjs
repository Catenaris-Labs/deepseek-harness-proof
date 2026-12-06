const fs = require("node:fs"), path = require("node:path"), assert = require("node:assert/strict");
const [compiler, dsh, out] = process.argv.slice(2);
const { file } = require("./source-fixture.cjs")(compiler, dsh);
const { ts, only, decl, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
const klass = pinned(only(file("subprocess/subprocess-local/src/terminal.ts"), ts.isClassDeclaration),
  "2ad30972f6e8def91eae559f9e11027a6e1b08a4be5e6a695dba3146a0c8b35f");
const method = n => klass.members.find(m => m.name?.getText() === n);
const service = file("subprocess/subprocess-local/src/index.ts");
const spawn = pinned(decl(service, "spawnTerminal"), "eca7c67da1f060e11c1e5815469d76b72b707480e64470671a89f4ee7106e4fc");
pinned(decl(service, "disposeManagedProcesses"), "c044e93a26504e55f32c44c048d9558d6aab2815b9e0c6d1cfb40bc667fdb062");
const controller = file("api/terminal-controller/src/terminal.ts");
pinned(decl(controller, "closeProcess"), "7226e8e108de238d110aa5fa5d2d0d0983d12bc153f29e3f97018595b53c1c70");
pinned(decl(controller, "consume"), "a528c91589380f9ec78d8b30781683fd4ee52397834e09f143c5c7aa6a27bea7");
const branches = method("closeManagedRange").body.statements[3];
const retry = branches.thenStatement.statements[1];
assert.match(retry.thenStatement.getText(), /await owner\.waitForExit\(\)/);
assert.equal(branches.thenStatement.statements.at(-1).getText(), "await observation");
const released = decl(spawn, "release").initializer.body.statements;
const root = decl(method("descendants"), "rootVerified").initializer.getText()
  .replace("this.rootIdentity !== undefined", "captured").replace("root !== undefined", "found")
  .replace("root.started === this.rootIdentity.started", "observedStart === capturedStart");
const shell = decl(method("stopShellWindows"), "shellGone").initializer.body.getText()
  .replace("this.exited", "exited").replace("this.rootIdentity !== undefined", "captured")
  .replace("this.inspector.isAlive(this.rootIdentity)", "alive");
const survivor = method("closeOnce").body.statements[2].expression.getText().replace("survivors.length", "count");
assert.equal(method("closeOnce").body.statements[5].expression.getText(), "survivors.length > 0");
const synthetic = method("settleExitIfGone").body.statements.filter(ts.isIfStatement);
const guard = n => n.expression.getText().replace("this.platform !== 'win32'", "!windows")
  .replaceAll("this.exited", "exited").replace("this.rootIdentity !== undefined", "captured")
  .replace("this.inspector.isAlive(this.rootIdentity)", "alive");
const exitCode = only(klass.members.find(ts.isConstructorDeclaration),
  n => ts.isPropertyAssignment(n) && n.name.getText() === "exitCode").initializer;
fs.writeFileSync(path.join(out, "PtyExitProgram.ts"), [
  "function ptyOwnerNext(first: string): string { if (" + branches.expression.getText().replace("first.kind","first") +
    ") { if (" + retry.expression.getText().replace("first.kind","first") + ") return 'fresh'; return 'original'; } return 'stopped'; }",
  "function ptyObservedShellGone(exited: boolean, captured: boolean, alive: boolean): boolean { return " + shell + "; }",
  "function ptyAdopt(captured: boolean, found: boolean, observedStart: string, capturedStart: string): boolean { return " + root + "; }",
  "function ptyRetainOnExit(shellActivity: boolean): boolean { return " + released[1].expression.getText().replace("spec.shellActivity","shellActivity") + "; }",
  "function ptySyntheticExit(windows: boolean, exited: boolean, captured: boolean, alive: boolean): boolean { " +
    synthetic.map(n => "if (" + guard(n) + ") return false;").join(" ") + " return true; }",
  "function ptyKeepsExitCode(signalMissing: boolean, signalZero: boolean): boolean { return " +
    exitCode.condition.getText().replace("exitSignal === undefined", "signalMissing").replace("exitSignal === 0", "signalZero") + "; }",
  "function ptyHasSurvivors(count: number): boolean { return " + survivor + "; }",
].join("\n") + "\n");
