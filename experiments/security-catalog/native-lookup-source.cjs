// Lower the complete synchronous definition-selection methods. Leaves are the
// caller's observations of Map.get, the resolved set and optional callbacks.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler,root,out] = process.argv.slice(2);
const {ts,parse,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
function source(file) {
  const key="packages/core/"+file;
  const bytes=fs.readFileSync(path.join(root,key));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),require("./sources.json")["dsh:"+key]);
  return parse(bytes.toString());
}
const tools=source("tools/src/index.ts"),pipe=source("tools/src/pipeline.ts"),exe=source("tool-executor-native/src/index.ts");
const compact=n=>n.getText().replace(/\s+/g,"");
const ctor=only(exe,ts.isConstructorDeclaration);
assert.equal(compact(ctor.body.statements[0]),"this.pipeline=newToolExecutionPipeline(ctx)");
const pipeline=only(pipe,n=>ts.isClassDeclaration(n)&&n.name?.text==="ToolExecutionPipeline");
const init=only(pipeline,ts.isConstructorDeclaration);
assert.equal(compact(init.parameters[1].initializer),"{}");
const body=decl(pipeline,"dispatchToolBody");
assert.equal(compact(decl(body,"tool").initializer),"this.resolveExecution(exec.name,exec.agent,exec.parent!==undefined,exec.toolSet)");
const invoke=only(body,n=>ts.isCallExpression(n)&&compact(n.expression)==="tool.execute");
assert.deepEqual(invoke.arguments.map(compact),["exec.arguments","exec"]);

// The live snapshot pairs only definitions and registrations populated from
// the same loop binding. Check all writes to both local maps, including own shadows.
const view=only(tools,n=>ts.isMethodDeclaration(n) && n.name.getText()==="view" && n.parent.name?.text==="ToolsService");
for(const key of ["visible","registrations"])assert.equal(compact(decl(view,key).initializer).split("<")[0],"newMap");
const writes=[];
function visit(n) {
  if(ts.isCallExpression(n)&&ts.isPropertyAccessExpression(n.expression)&&
     ["visible","registrations"].includes(compact(n.expression.expression)))writes.push(n);
  ts.forEachChild(n,visit);
}
visit(view);
assert.deepEqual(writes.map(compact),[
  "visible.set(name,registration.definition)","registrations.set(name,registration)",
  "visible.set(name,registration.definition)","registrations.set(name,registration)"
]);
for(const [i,source] of [[0,"inherited"],[2,"own.tools.entries()"]]){
  assert.equal(writes[i].parent.parent,writes[i+1].parent.parent);
  let loop=writes[i];
  while(!ts.isForOfStatement(loop))loop=loop.parent;
  assert.equal(compact(loop.expression),source);
  assert.equal(compact(loop.initializer),"const[name,registration]");
}
const leaves=new Map(Object.entries({
  "toolSet!==undefined":"step.isSome","toolSet.view(scope).get(name)":"step.join",
  "this.view(scope)":"snapshot","view.registrations.get(name)?.when===undefined":"!view.1",
  "view.visible.get(name)":"view.2","this.source.get===undefined":"!hasGetter",
  "this.tools.executable(name,scope,toolSet)":"service","this.source.get(name,scope,toolSet)":"custom",
  "this.get(name,scope,toolSet)":"result","tool!==undefined":"tool.isSome",
  "this.source.reject?.(name,nested)===undefined":"!refused","tool":"tool","undefined":"none"
}));
function expr(n) {
  const leaf=leaves.get(compact(n));
  if(leaf!==undefined)return leaf;
  if(ts.isConditionalExpression(n))return "(if "+expr(n.condition)+" then "+expr(n.whenTrue)+" else "+expr(n.whenFalse)+")";
  if(ts.isBinaryExpression(n)&&n.operatorToken.kind===ts.SyntaxKind.AmpersandAmpersandToken)return "("+expr(n.left)+" && "+expr(n.right)+")";
  throw Error("unhandled lookup expression: "+n.getText());
}
function statements(xs) {
  const [s,...rest]=xs;
  if(ts.isReturnStatement(s)){assert.equal(rest.length,0);return expr(s.expression);}
  if(ts.isIfStatement(s)){
    assert.equal(s.elseStatement,undefined);assert.ok(ts.isReturnStatement(s.thenStatement));
    return "if "+expr(s.expression)+" then "+expr(s.thenStatement.expression)+" else\n  "+statements(rest);
  }
  assert.ok(ts.isVariableStatement(s));assert.equal(s.declarationList.declarations.length,1);
  const d=s.declarationList.declarations[0];assert.ok(["view","tool"].includes(d.name.text));
  return "let "+d.name.text+" := "+expr(d.initializer)+"\n  "+statements(rest);
}
const service=decl(tools,"executable"), get=decl(pipeline,"get"),resolve=decl(pipeline,"resolveExecution");
fs.writeFileSync(path.join(out,"NativeLookupSource.lean"),["namespace HarnessSecurity.NativeLookupSource",
  "def service (step : Option (Option α)) (snapshot : Bool × Option α) : Option α :=", "  "+statements(service.body.statements),
  "def get (hasGetter : Bool) (service custom : Option α) : Option α :=", "  "+statements(get.body.statements),
  "def resolve (result : Option α) (refused : Bool) : Option α :=", "  "+statements(resolve.body.statements),
  "end HarnessSecurity.NativeLookupSource",""].join("\n"));
