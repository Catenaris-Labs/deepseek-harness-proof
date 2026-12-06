// Project the pre-Fetch and native abort gates and verify controller capture,
// replacement and finally ordering against the pinned implementations.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const [compiler, dsh, out] = process.argv.slice(2);
const {ts, parse, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const source = name => parse(fs.readFileSync(path.join(dsh,"packages",name+".ts"),"utf8"));
const account = source("account/deepseek-account/src/index");
const read = decl(account,"resolveRequestCredential");
assert.equal(decl(read,"revoked").initializer.getText(),"this.signedOut.signal");
assert.equal(decl(read,"token").initializer.getText(),"await this.resolveToken(url)");
assert.ok(decl(read,"revoked").end < decl(read,"token").getStart());
const returned = read.body.statements.at(-1).expression;
assert.ok(returned.properties.some(p=>ts.isShorthandPropertyAssignment(p) && p.name.text==="revoked"));
const publish = decl(account,"publishSignedOut").body.statements;
assert.equal(publish[0].declarationList.declarations[0].initializer.getText(),"this.signedOut");
assert.equal(publish[1].expression.getText(),"this.signedOut = new AbortController()");
assert.equal(publish[2].tryBlock.statements[0].expression.getText(),"this.ctx.emit('deepseek-account/signed-out')");
assert.equal(publish[2].finallyBlock.statements[0].expression.getText(),"signedOut.abort()");
const auth = decl(source("account/deepseek-auth/src/index"),"account");
assert.equal(only(auth,n=>ts.isPropertyAssignment(n) && n.name.text==="revoked").initializer.getText(),"credential.revoked");
const plugin=source("llm/llm-deepseek-account/src/index");
const resolve=decl(plugin,"resolveAuth").initializer;
assert.equal(decl(resolve,"credential").initializer.getText(),"await requestCredential(connection.baseURL, endpoint)");
assert.equal(resolve.body.statements.at(-1).expression.properties[0].getText(),"...credential");
const routes = [
  ["messages","llm/llm-deepseek/src/adapter","request"],
  ["search","web/web-search-deepseek/src/provider","search"],
  ["web","web/web-deepseek-api/src/transport","dispatchDeepSeekWeb"],
];
const result=[];
for (const [name,file,entry] of routes) {
  const module=source(file), method=decl(module,entry);
  const send=only(method,n=>ts.isCallExpression(n) && n.expression.getText()==="fetch");
  const guards=[];
  function visit(n) {
    if (ts.isCallExpression(n) && n.end<send.pos && ["throwIfSearchAborted","live.throwIfAborted"].includes(n.expression.getText())) guards.push(n);
    ts.forEachChild(n,visit);
  }
  visit(method);
  const last=guards.at(-1);
  assert.ok(last);
  const live=decl(method,"live").initializer;
  const packet=send.arguments[1].getText();
  const combined=last.expression.getText()==="live.throwIfAborted";
  if (combined) {
    assert.equal(live.getText(),"auth.revoked === undefined ? signal : AbortSignal.any([signal, auth.revoked])");
    assert.ok(packet.includes("signal: live"));
  } else {
    assert.equal(last.arguments[0].getText(),"signal");
    assert.equal(live.getText(),"requestSignal(signal, auth.revoked)");
    assert.ok(packet.includes("{ signal: live }"));
    const helper=decl(module,"requestSignal").body.statements;
    assert.equal(helper[0].getText(),"if (signal === undefined || revoked === undefined) return signal ?? revoked");
    assert.equal(helper[1].expression.getText(),"AbortSignal.any([signal, revoked])");
  }
  result.push('function flight'+name+'Gate(caller: boolean'+(combined?', retired: boolean':'')+'): boolean { return '+(combined?'!(caller || retired)':'!caller')+'; }');
}
const natives=process.binding("natives")["internal/deps/undici/undici"];
const builtin=parse(natives);
const request=only(builtin,n=>ts.isClassExpression(n) && n.name?.text==="_Request");
const ctor=only(request,ts.isConstructorDeclaration).body.getText();
for(const code of ["signal = init.signal","this.#signal = ac.signal","if (signal.aborted)",
  "ac.abort(signal.reason)","buildAbort(acRef)","util.addAbortListener(signal, abort)"]) assert.ok(ctor.includes(code),code);
const fn=decl(builtin,"fetch2");
const gate=only(fn,n=>ts.isIfStatement(n) && n.expression.getText()==="requestObject.signal.aborted");
assert.equal(gate.thenStatement.statements.at(-1).getText(),"return p.promise;");
assert.ok(fn.getText().includes("controller.abort(requestObject.signal.reason)"));
const fetching=only(fn,n=>ts.isCallExpression(n) && n.expression.getText()==="fetching");
assert.ok(gate.end<fetching.pos);
result.push("function flightNativeGate(aborted: boolean): boolean { return !aborted; }");
fs.writeFileSync(path.join(out,"AccountFlightProgram.ts"),result.join("\n")+"\n");
