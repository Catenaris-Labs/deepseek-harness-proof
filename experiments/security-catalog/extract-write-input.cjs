const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const assert = require("node:assert/strict");
const [compiler, dsh, out] = process.argv.slice(2);
const {ts, parse, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const file = "packages/fs/tool-fs/src/write.ts";
const bytes = fs.readFileSync(path.join(dsh,file));
assert.equal(createHash("sha256").update(bytes).digest("hex"),require("./sources.json")["dsh:"+file]);
const tree = parse(bytes.toString());
const parser = decl(tree,"parseWriteArgs");
const [check, ret] = parser.body.statements;
assert.equal(parser.body.statements.length,2);
assert.ok(ts.isIfStatement(check) && !check.elseStatement && ts.isThrowStatement(check.thenStatement));
assert.equal(check.expression.getText(),"args.file_path.trim().length === 0");
assert.ok(ts.isReturnStatement(ret) && ts.isObjectLiteralExpression(ret.expression));
function field(p) {
  assert.ok(ts.isPropertyAssignment(p) && ts.isPropertyAccessExpression(p.initializer));
  assert.equal(p.initializer.expression.getText(),parser.parameters[0].name.getText());
  return p.initializer.name.text;
}
const props = ret.expression.properties;
assert.deepEqual(props.map(p => p.name.getText()),["filePath","content"]);
const fields = props.map(field);
assert.ok(fields.every(f => ["file_path","content"].includes(f)));
const tool = decl(tree,"applyWriteTool");
const exec = only(tool,n => ts.isMethodDeclaration(n) && n.name.getText() === "execute");
const local = name => decl(exec,name).initializer.getText();
assert.equal(local("input"),"parseWriteArgs(args)");
assert.equal(local("sandboxPolicy"),"await sandbox.resolvePolicy('write', args, exec)");
assert.equal(local("target"),"await ctx.fs.resolve(input.filePath, await sessionResolveOptions(ctx, exec))");
assert.equal(local("intent"),"await ctx.waterfall('fs/write-intent', target, exec, () => undefined)");
const send = only(exec,n => ts.isCallExpression(n) && n.expression.getText() === "ctx.fs.writeText");
assert.deepEqual(send.arguments.map(n => n.getText()),["target","input.content","intent","exec.signal","sandboxPolicy"]);
const generated = ["import ApprovedWrite","namespace HarnessSecurity.WriteInputSource",
  "structure Fields where","  file_path : String","  content : String",
  "  sandbox_permissions : Option String := none","  justification : Option String := none",
  "def parse (trim : String → String) (raw : Fields) : Option ApprovedWrite.WriteArgs :=",
  '  if trim raw.file_path = "" then none else some ⟨raw.'+fields[0]+",raw."+fields[1]+"⟩",
  "end HarnessSecurity.WriteInputSource",""];
fs.writeFileSync(path.join(out,"WriteInputSource.lean"),generated.join("\n"));
