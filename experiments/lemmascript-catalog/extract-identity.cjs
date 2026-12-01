// Apply the catalog's independent patch in the build directory. Read writable
// descriptors from the resulting production method; leave the submodule intact.
const fs = require("node:fs"), path = require("node:path"), cp = require("node:child_process");
const [compiler, upstream, out] = process.argv.slice(2);
const {ts, parse, only, decl} = require("./source.cjs")(compiler);
const relative = "packages/core/tools/src/pipeline.ts";
const scratch = fs.mkdtempSync(path.join(out, "patched-identity-"));
const file = path.join(scratch,relative);
fs.mkdirSync(path.dirname(file), {recursive:true});
fs.copyFileSync(path.join(upstream,relative),file);
const patch = path.resolve(__dirname,"../../evidence/gate/unit4-args/bugs/fix-freeze-identity.diff");
cp.execFileSync("git", ["apply","--whitespace=error","-p1",patch], {cwd:scratch});
const ast = parse(fs.readFileSync(file,"utf8"));
const init = only(ast, n => ts.isVariableDeclaration(n) && n.name.getText() === "execution" &&
  n.initializer?.getText().includes("arguments: deepFreeze(detached)"));
const block = init.parent.parent.parent;
// Check the actual shared input and observation points, including the
// distinction between the journal's raw JSON and the body's parsed payload.
const batch = parse(fs.readFileSync(path.join(upstream,"packages/core/tools/src/batch.ts"),"utf8"));
function call(node, name) {
  return only(node, n => ts.isCallExpression(n) && n.expression.getText() === name);
}
function field(object, key) {
  return object.properties.find(p => p.name?.getText() === key)?.initializer?.getText();
}
const plan = only(decl(batch, "executeToolBatch"), n => ts.isPropertyAssignment(n) && n.name.getText() === "exec");
const log = call(decl(batch, "start"), "agent!.session.append");
const bodyCall = call(decl(ast, "dispatchToolBody"), "tool.execute");
const observe = call(decl(ast, "notifyResult"), "callback");
if (field(plan.initializer, "name") !== "block.name" || field(plan.initializer, "arguments") !== "parseArguments(block.arguments)" ||
    call(decl(batch,"parseArguments"), "JSON.parse").arguments[0].getText() !== "raw" ||
    log.arguments[0].text !== "tool/call" || field(log.arguments[1], "name") !== "block.name" ||
    field(log.arguments[1], "arguments") !== "block.arguments" ||
    bodyCall.arguments.map(n => n.getText()).join(",") !== "exec.arguments,exec" ||
    observe.arguments.map(n => n.getText()).join(",") !== "exec,result")
  throw Error("review call identity at preparation, logging, body or observation");
const props = new Map();
for (const st of block.statements) {
  if (!ts.isExpressionStatement(st) || !ts.isCallExpression(st.expression) ||
      st.expression.expression.getText() !== "Object.defineProperty") continue;
  const [obj,field,attrs] = st.expression.arguments;
  if (obj.getText() !== "execution") throw Error("unexpected receiver");
  props.set(field.text, only(attrs, n => ts.isPropertyAssignment(n) && n.name.getText() === "writable").initializer.getText());
}
const lines = [];
for (const [key,name] of [["name","nameWrite"], ["arguments","argumentWrite"]]) {
  if (!props.has(key)) throw Error("patch did not supply descriptor for " + key);
  lines.push("function " + name + "(current: string, proposed: string): string {",
    "  return " + props.get(key) + " ? proposed : current;", "}");
}
// For the flat JSON fixture track whether the detached argument object's own
// text property is writable after Object.freeze. JS builtins are host contracts.
const util = parse(fs.readFileSync(path.join(upstream,"packages/util/values/src/index.ts"),"utf8"));
const freeze = only(decl(util,"deepFreeze"), n => ts.isCallExpression(n) && n.expression.getText() === "Object.freeze");
if (freeze.arguments[0].getText() !== "object" && freeze.arguments[0].getText() !== "node")
  throw Error("unexpected frozen object: " + freeze.arguments[0].getText());
lines.push("function frozenText(current: string): string { return current; }", "");
fs.writeFileSync(path.join(out,"IdentityProgram.ts"),lines.join("\n"));
