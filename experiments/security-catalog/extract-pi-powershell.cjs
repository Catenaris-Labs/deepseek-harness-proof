// Decode the stock resolver's ordered alternatives, default argv and command literals.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler, pi, out] = process.argv.slice(2);
const {ts, decl} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file} = require("./source-fixture.cjs")(compiler, pi);
const hashes = require("./sources.json");
function pinned(relative) {
  const bytes = fs.readFileSync(path.join(pi, "packages", relative));
  assert.equal(createHash("sha256").update(bytes).digest("hex"), hashes["pi:packages/" + relative]);
  return file(relative);
}
const shell = pinned("coding-agent/src/utils/shell.ts");
const tool = pinned("coding-agent/src/core/tools/powershell.ts");
function literal(node) {
  assert.ok(ts.isStringLiteral(node));
  return JSON.stringify(node.text);
}
const list = values => "[" + values.join(", ") + "]";
const stmt = Array.from(decl(shell, "getPowerShellConfig").body.statements);
const declarations = s => s.declarationList.declarations[0];
assert.equal(stmt.length, 9);
assert.equal(stmt[0].expression.getText(), 'process.platform !== "win32"');
const candidates = [];
function onPath(call) {
  assert.equal(call.expression.getText(), "findExecutableOnPath");
  candidates.push(".path " + literal(call.arguments[0]));
}
function installed(envDecl, test) {
  const env = declarations(envDecl);
  const key = env.initializer.name.text;
  assert.equal(env.initializer.expression.getText(), "process.env");
  assert.equal(test.expression.getText(), "!shell && " + env.name.text);
  const [letPath, access] = test.thenStatement.statements;
  const variable = declarations(letPath);
  const join = variable.initializer;
  assert.equal(join.expression.getText(), "win32.join");
  assert.equal(join.arguments[0].getText(), env.name.text);
  assert.equal(access.expression.getText(), "shellPathExists(" + variable.name.text + ")");
  assert.equal(access.thenStatement.getText(), "shell = " + variable.name.text + ";");
  candidates.push(".installed " + JSON.stringify(key) + " " + list(join.arguments.slice(1).map(literal)));
}
onPath(declarations(stmt[1]).initializer);
installed(stmt[2], stmt[3]);
assert.equal(stmt[4].expression.operatorToken.kind, ts.SyntaxKind.QuestionQuestionEqualsToken);
onPath(stmt[4].expression.right);
installed(stmt[5], stmt[6]);
assert.equal(stmt[7].expression.getText(), "!shell");
assert.equal(stmt[8].expression.getText(), "{ shell, args: [...POWERSHELL_ARGS] }");
const flags = decl(shell, "POWERSHELL_ARGS").initializer.expression.elements.map(literal);
const def = (name, type, value) => "def " + name + " : " + type + " := " + value;
fs.writeFileSync(path.join(out, "PiPowerShellSource.lean"), [
  "namespace HarnessSecurity.PiPowerShellSource",
  "inductive Candidate | path (exe : String) | installed (key : String) (parts : List String) deriving DecidableEq, Repr",
  def("candidates", "List Candidate", list(candidates)),
  def("flags", "List String", list(flags)),
  def("utf8", "String", literal(decl(tool, "UTF8_OUTPUT_PREFIX").initializer)),
  def("legacySuffix", "String", literal(decl(tool, "WINDOWS_POWERSHELL_EXIT_SUFFIX").initializer)),
  "end HarnessSecurity.PiPowerShellSource", ""
].join("\n"));
