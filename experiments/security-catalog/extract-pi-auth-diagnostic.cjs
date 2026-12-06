const fs = require("node:fs"), path = require("node:path"), assert = require("node:assert/strict");
const [compiler,pi,out] = process.argv.slice(2);
const {file} = require("./source-fixture.cjs")(compiler,pi);
const {ts,decl,only,pinned} = require("../lemmascript-catalog/source.cjs")(compiler);
const src = n=>file("coding-agent/src/"+n+".ts");
const main=pinned(decl(src("main"),"runAuthCommand"),"efaa9e21fd829f302983c8afafeeb1946fd24871b627c55243242b49f6d8691e");
const cmd=src("cli/auth-command");
pinned(decl(cmd,"parseAuthCommand"),"e72711d3e2027c1b93c9960e93ea640da9cfa96343d01f3c7692871da16473e9");
const validate=pinned(decl(cmd,"validateAuthCommandArgs"),"20a9e6b9d608ce8deb9a0f4fa0dd27a92c2ac1f90073e1e0884b079c2027fbfb");
const printing=pinned(decl(src("cli/credential-print"),"resolveCredentialForPrint"),"82b9eec23ef24758613d1eecef179ca811d641ae6abc1506112f1d62f2d4e884");
const classes=(t,name)=>only(t,n=>ts.isClassDeclaration(n)&&n.name.text===name);
const wrapped=pinned(classes(file("ai/src/utils/models-error.ts"),"ModelsError"),"a79092e029585a0b4af33505d7dc965ce98928cd103754c3d8fca260a791aa0e");
assert.deepEqual([wrapped,classes(cmd,"AuthCommandError")].map(n=>n.heritageClauses[0].types[0].expression.getText()),["Error","Error"]);
const expr=(tree,head)=>only(tree,n=>ts.isTemplateExpression(n)&&n.head.text.startsWith(head));
const jsString=JSON.stringify;
function template(node,sub) {
  return [jsString(node.head.text),...node.templateSpans.flatMap(span=>{
    const key=span.expression.getText(); assert.ok(Object.hasOwn(sub,key),key);
    return ["("+sub[key]+")",jsString(span.literal.text)];
  })].join(" + ");
}
const code=[];
function add(name,params,body,type="string"){
  code.push("function pd"+name+"("+params+"): "+type+" { return "+body+"; }");
}
const thrown=Array.from(printing.body.statements).at(-1).expression.arguments[0];
add("Ambiguous","names: string",template(thrown,{[thrown.templateSpans[0].expression.getText()]:"names"}));
for(const [name,head,key] of [["UnknownProvider","Unknown provider","cliProvider"],["NoModel","Model ","cliModel"]])
  add(name,"value: string",template(expr(printing,head),{[key]:"value"}));
for(const [name,fragment] of [["WrongApi","is configured with OAuth"],["WrongBearer","is not configured with an OAuth"]]){
  const n=only(printing,n=>ts.isTemplateExpression(n)&&n.getText().includes(fragment));
  add(name,"id: string",template(n,{providerId:"id"}));
}
const noValue=expr(printing,"No usable ");
add("NoValue","kind: string",template(noValue,{[noValue.templateSpans[0].expression.getText()]:noValue.templateSpans[0].expression.getText()}));
const selects=[];
function visit(n){
  if(ts.isVariableDeclaration(n)&&n.name.getText()==="message"&&ts.isConditionalExpression(n.initializer)) selects.push(n.initializer);
  ts.forEachChild(n,visit);
}
visit(main);assert.equal(selects.length,2);
for(const [i,n] of selects.entries()){
  assert.equal(n.condition.getText(),"error instanceof AuthCommandError");
  add(i?"RuntimeMessage":"ParseMessage","commandError: boolean, message: string",
    n.getText().replace("error instanceof AuthCommandError","commandError").replace("error.message","message"));
}
const errs=[];
(function walk(n){if(ts.isCallExpression(n)&&n.expression.getText()==="console.error")errs.push(n.arguments[0]);ts.forEachChild(n,walk);})(main);
assert.equal(errs.length,4);
add("Prefix","message: string",template(errs[3].arguments[0],{message:"message"}));
assert.equal(errs[0].getText(),errs[3].getText());
add("Flag","option: string, name: string",template(errs[1].arguments[0],{option:"option","getAuthCommandName(command.kind)":"name"}));
add("Usage","app: string, usage: string",template(errs[2].arguments[0],{APP_NAME:"app","getAuthCommandUsage(command.kind)":"usage"}));
const names=decl(cmd,"getAuthCommandName").body.statements[0].expression;
add("Name","kind: string",names.getText());
const usages=decl(cmd,"AUTH_COMMAND_USAGE").initializer.properties;
add("UsageFor","kind: string, app: string",usages.map((p,i)=>
  (i<usages.length-1 ? "kind === "+jsString(p.name.getText())+" ? " : "")+
  template(p.initializer,{APP_NAME:"app"})+(i<usages.length-1?" : ":"")).join(""));
for(const [name,start] of [["Extra","Auth commands only accept"],["MissingPrint","Credential printing requires"],["MissingCheck","Auth checks require"]])
  add(name,"",jsString(only(validate,n=>ts.isStringLiteral(n)&&n.text.startsWith(start)).text));
const status=only(main,n=>ts.isBinaryExpression(n)&&n.left.getText()==="process.exitCode"&&
 ts.isConditionalExpression(n.right)&&n.right.condition.getText()==='command.kind === "check"');
add("Exit","kind: string",status.right.getText().replace("command.kind","kind"),"number");
fs.writeFileSync(path.join(out,"PiAuthDiagnosticProgram.ts"),code.join("\n")+"\n");
