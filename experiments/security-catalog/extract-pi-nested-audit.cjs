const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");

module.exports = function extract(compiler,pi,out) {
  const {parse,ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const pins = require("./sources.json");
  function source(name) {
    const key="packages/coding-agent/src/core/"+name+".ts";
    const bytes=fs.readFileSync(path.join(pi,key));
    assert.equal(createHash("sha256").update(bytes).digest("hex"),pins["pi:"+key]);
    return parse(bytes.toString());
  }
  const nested=source("nested-tool-calls"), session=source("agent-session");
  const limits = Object.fromEntries(decl(nested,"NESTED_CALL_LIMITS").initializer.expression.properties.map(p=>{
    const expr=p.initializer;
    const number=n=>{assert.ok(ts.isNumericLiteral(n));return Number(n.text);};
    const value=ts.isBinaryExpression(expr)?(assert.equal(expr.operatorToken.getText(),"*"),number(expr.left)*number(expr.right)):number(expr);
    return [p.name.getText(),value];
  }));
  const start=decl(nested,"start"), finish=decl(nested,"finish"), snap=decl(nested,"snapshot");
  const condition=(node,needle)=>only(node,n=>ts.isIfStatement(n)&&n.expression.getText().includes(needle)).expression.getText();
  const subst=s=>s.replaceAll(/NESTED_CALL_LIMITS\.(\w+)/g,(_,k)=>{assert.ok(k in limits);return limits[k];})
    .replaceAll("this.calls.length","count").replaceAll("this.argumentBytes","used");
  const status=only(finish,n=>ts.isConditionalExpression(n)&&n.condition.getText()==="isError");
  const every=only(snap,n=>ts.isArrowFunction(n)&&n.body.getText().includes("unfinished")).body;
  const lines=[
    "function nestedDrop(count: number): boolean { return "+subst(condition(start,"maxCalls"))+"; }",
    "function nestedOmit(bytes: number, used: number): boolean { return "+subst(condition(start,"maxArgumentBytesPerCall"))+"; }",
    "function nestedStatus(isError: boolean): string { return "+status.getText()+"; }",
    "function nestedFinished(status: string): boolean { return "+every.getText().replace("call.status","status")+"; }"];
  const args=decl(start,"json").initializer;
  assert.equal(args.getText(),"JSON.stringify(toolCall.arguments ?? {})");
  const attached=only(session,n=>ts.isPropertyDeclaration(n)&&n.name.getText()==="_handleAgentEvent");
  const gate=condition(attached,'event.type === "message_start" && event.message.role === "toolResult"');
  lines.push("function nestedTake(kind: string, role: string): boolean { return "+gate.replace("event.type","kind").replace("event.message.role","role")+"; }");
  const tag=decl(start,"record").initializer.properties.find(p=>p.name.getText()==="status").initializer.text;
  const data=["namespace HarnessSecurity.PiNestedData","def initialStatus := "+JSON.stringify(tag),
    ...Object.entries(limits).map(([name,v])=>"def "+name+" : Nat := "+v),"end HarnessSecurity.PiNestedData"];
  fs.writeFileSync(path.join(out,"PiNestedProgram.ts"),lines.join("\n")+"\n");
  fs.writeFileSync(path.join(out,"PiNestedData.lean"),data.join("\n")+"\n");
};
