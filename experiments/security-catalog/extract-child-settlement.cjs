// Lower the decisions shared by the three settlement consumers. Asynchronous
// effects are interpreted by ChildSettlement in the pinned statement order.
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const pins=require("./sources.json");
function source(name) {
  const p="packages/subagent/subagent/src/"+name+".ts",buf=fs.readFileSync(path.join(dsh,p));
  assert.equal(createHash("sha256").update(buf).digest("hex"),pins["dsh:"+p]);
  return parse(buf.toString());
}
const manager=source("manager"), messages=source("continuation-messages");
const txt=n=>n.getText().replace(/\s+/gu,"");
const body=(name)=>decl(manager,name).body;
const lifecycle=decl(source("lifecycle"),"createLifecycleEmitter");
const dispatch=only(lifecycle,n=>ts.isCallExpression(n) && n.expression.getText()==="ctx.events.dispatch");
assert.equal(txt(dispatch),"ctx.events.dispatch('emit',dispatchArgs)");
const callback=only(lifecycle,n=>ts.isCallExpression(n) && n.expression.getText()==="callback");
assert.equal(txt(callback),"callback(info)");
const finish=body("finishDisposal").statements;
const [adjust,remove,release,terminal,notice,end,settle,raise]=Array.from(finish).slice(-8);
assert.equal(txt(remove),"this.resident.delete(childId)");
assert.equal(txt(release),"activation.releaseSlot()");
assert.equal(txt(notice),"this.notifySettlement(activation,result)");
assert.equal(txt(adjust.thenStatement.statements[0]),"result={...result,stopReason:'error'}");
const choice=terminal.declarationList.declarations[0].initializer;
assert.equal(txt(choice.whenTrue),"result");
assert.equal(txt(choice.whenFalse),"{output:[],stopReason:'error'}");
assert.equal(txt(end.expression.arguments[0]),"'subagent/end'");
assert.equal(txt(end.expression.arguments[2]),"activation.root");
assert.equal(txt(end.expression.arguments[1]),"{...this.runInfo(activation),stopReason:terminal.stopReason,...terminal.output.length===0?{}:{lastAssistantMessage:terminal.output},}");
assert.equal(txt(settle.thenStatement),"activation.result.resolve(result)");
assert.equal(txt(settle.elseStatement),"activation.result.reject(resultFailure.error)");
assert.equal(txt(raise.thenStatement),"throwfailure");
const [gate,attempt]=body("notifySettlement").statements;
const [parentId,get,guard,message,closing,send]=attempt.tryBlock.statements;
assert.equal(txt(parentId),"constparentId=activation.ancestors.at(-1)asSessionId");
assert.equal(txt(get),"constparent=this.ctx.agents.get(parentId)");
assert.equal(txt(closing.thenStatement.statements[0]),"parent.inject(message)");
const action=send.expression.arguments[2];
assert.equal(txt(message.declarationList.declarations[0].initializer.arguments[2]),"terminal");
const close=body("close").statements;
assert.equal(txt(close[0].thenStatement),"returnactivation.closing");
assert.equal(txt(close[2]),"activation.closing=completion.promise");
assert.equal(txt(close[3]),"voidrelease().then(completion.resolve,completion.reject)");
const fn=decl(messages,"createSettlementMessage");
const filter=only(fn,n=>ts.isArrowFunction(n)).body.condition;
function project(expr,names) {
  let s=expr.getText();
  for(const [fragment,replacement] of names) {
    assert.ok(s.includes(fragment),fragment); s=s.replace(fragment,replacement);
  }
  return s;
}
const code=[
  ["csAdjust(failed: boolean, reason: string, localChild: boolean, stepBusy: boolean, turnBusy: boolean)",adjust.expression,
   [["failure !== undefined","failed"],["result.stopReason","reason"],["child !== undefined","localChild"],["child.inbox.nextStep.length > 0","stepBusy"],["child.inbox.nextTurn.length > 0","turnBusy"]]],
  ["csPublishResult(failed: boolean)",choice.condition,[["failure === undefined","!failed"]]],
  ["csResolve(failedRead: boolean)",settle.expression,[["resultFailure === undefined","!failedRead"]]],
  ["csSuppress(accepted: boolean, delivery: string)",gate.expression,[["activation.accepted","accepted"],["activation.delivery","delivery"]]],
  ["csSkipParent(found: boolean, active: boolean, sameRoot: boolean)",guard.expression,
   [["parent === undefined","!found"],["parent.ctx.fiber.state !== FiberState.ACTIVE","!active"],["this.rootOf(parent) !== activation.root","!sameRoot"]]],
  ["csInject(closing: boolean)",closing.expression,[["this.closingTeardownFor(parent) !== undefined","closing"]]],
  ["csKeepText(kind: string, nonempty: boolean)",filter,[["block.type","kind"],["block.text.length > 0","nonempty"]]],
  ["csReuse(closing: boolean)",close[0].expression,[["activation.closing !== undefined","closing"]]]
].map(([signature,node,bindings])=>"function "+signature+": boolean { return "+project(node,bindings)+"; }");
code.push("function csDelivery(status: string): string { return "+project(action,[["parent.status","status"]])+"; }");
fs.writeFileSync(path.join(out,"ChildSettlementProgram.ts"),code.join("\n")+"\n");
