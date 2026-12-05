// Translate the turnOpen field of the registered approval projection, retaining
// the condition and both arms of each source return. PolicyCache.policy
// already translates the independent approval/policy field.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler, dsh, out] = process.argv.slice(2);
const {ts, parse, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const key = "packages/interaction/user-approval/src/index.ts";
const bytes = fs.readFileSync(path.join(dsh,key));
assert.equal(createHash("sha256").update(bytes).digest("hex"), require("./sources.json")["dsh:" + key]);
const tree = parse(bytes.toString());
const unit = decl(tree,"approvalStateDefinition").initializer.expression;
const field = (node, name) => node.properties.find(p => p.name?.text === name);
const init = field(unit,"init").initializer.body.expression;
assert.equal(field(init,"policy").initializer.getText(),"null");
const start = field(init,"turnOpen").initializer.getText();
const branch = only(field(unit,"apply"),ts.isSwitchStatement);
assert.equal(branch.expression.getText(),"event.type");
function turn(node) {
  if (node.getText() === "state") return "current";
  assert.ok(ts.isObjectLiteralExpression(node) && node.properties.length === 2);
  assert.equal(node.properties[0].getText(),"...state");
  const edit = node.properties[1];
  if (edit.name.text === "policy") return "current";
  assert.equal(edit.name.text,"turnOpen");
  assert.ok(["true","false"].includes(edit.initializer.getText()));
  return edit.initializer.getText();
}
const lines = ["function apInitialTurn(): boolean { return " + start + "; }",
  "function apTurn(tag: string, current: boolean): boolean {"];
for (const c of branch.caseBlock.clauses) {
  const expr = only(c,ts.isReturnStatement).expression;
  assert.equal(c.statements.length,1);
  if (ts.isDefaultClause(c)) {
    lines.push("  return " + turn(expr) + ";");
    continue;
  }
  assert.ok(ts.isConditionalExpression(expr) && ts.isStringLiteral(c.expression));
  const yes = turn(expr.whenTrue), no = turn(expr.whenFalse);
  let result = yes;
  if (yes !== no) {
    assert.equal(expr.condition.getText(),"state.turnOpen");
    result = "current ? " + yes + " : " + no;
  }
  lines.push("  if (tag === " + c.expression.getText() + ") return " + result + ";");
}
lines.push("}");
fs.writeFileSync(path.join(out,"ApprovalProjectionProgram.ts"),lines.join("\n") + "\n");
