// Lower the sandbox widening table, decision tags and projected session event
// tests. Check the consuming call sites before using the typed policy adapter.
const assert = require("node:assert/strict");
module.exports = function extract({ts, dsh, decl, only, call, field, pinnedText, write}) {
  const base=pinnedText("dsh:packages/bundle/base/cordis.patch.yml");
  const standard=pinnedText("dsh:packages/bundle/web-app/presets/standard.patch.yml");
  const ptcPreset=pinnedText("dsh:packages/bundle/web-app/presets/ptc.patch.yml");
  assert.match(base,/id: tool-bash[\s\S]*?disabled: !!js process.platform === 'win32'/);
  assert.match(base,/id: tool-pwsh[\s\S]*?disabled: !!js process.platform !== 'win32'/);
  assert.match(standard,/id: tool-plugin-manager\s+name: '[^']+'\s+disabled: !!js "!ctx.get\('profileContext'\)"/);
  assert.match(ptcPreset,/id: tool-executor-ptc/);
  pinnedText("dsh:packages/sandbox/sandbox/src/locales.ts");
  const esk = dsh("sandbox/sandbox/src/escalation.ts");
  const helper = decl(esk,"approveEscalation");
  const rules = decl(esk,"WIDER_MODES").initializer.properties;
  const lines = ["function escalationWider(current: string, desired: string): boolean {"];
  for (const p of rules) {
    const targets = p.initializer.elements.map(x=>JSON.stringify(x.text));
    lines.push("  if (current === "+JSON.stringify(p.name.text)+") return ["+targets.join(",")+"].includes(desired);");
  }
  lines.push("  return false;", "}");
  const branches = helper.body.statements.filter(ts.isIfStatement);
  assert.deepEqual(branches.map(b=>b.expression.getText()), [
    "mode === effectiveMode","!(WIDER_MODES[effectiveMode] ?? []).includes(mode as SandboxMode)",
    "approval.approver === undefined","approval.agent === undefined",
  ]);
  assert.equal(branches[0].thenStatement.expression.getText(),"effectiveMode");
  for (const b of branches.slice(1)) assert.ok(ts.isThrowStatement(b.thenStatement.statements[0]));
  const ask = call(helper,"approval.approver.request").arguments[0];
  for (const k of ["toolName","callId","agent"]) assert.equal(field(ask,k).getText(),"approval."+k);
  assert.equal(field(ask,"reason").getText(),'\u0060escalate sandbox to ${mode}: ${justification}\u0060');
  const sw = only(helper,ts.isSwitchStatement);
  assert.equal(sw.expression.getText(),"outcome");
  const grant = sw.caseBlock.clauses.filter(c=>c.statements.some(ts.isReturnStatement)&&ts.isCaseClause(c));
  assert.equal(grant.length,1);
  assert.equal(grant[0].statements[0].expression.getText(),"mode as SandboxMode");
  lines.push("function escalationGranted(answer: string): boolean { return answer === "+grant[0].expression.getText()+"; }");
  const policy = dsh("sandbox/sandbox-policy/src/index.ts");
  const registration=call(policy,"ctx.sessionProjections.register").arguments[0];
  const change=field(registration,"apply").body;
  assert.equal(change.expression.whenTrue.getText(),"event.data.mode");
  assert.equal(change.expression.whenFalse.getText(),"state");
  lines.push("function escalationModeEvent(tag: string): boolean { return "+change.expression.condition.getText().replace("event.type","tag")+"; }");
  const mode=field(only(decl(policy,"resolve"),ts.isReturnStatement).expression,"mode");
  assert.equal(mode.getText(),"request.mode ?? (session === undefined ? undefined : this.overrideOf(session)) ?? this.defaultMode");
  const approval = dsh("interaction/user-approval/src/index.ts");
  // apply is a method; inspect its owning object and the first returning branch.
  const owner=decl(approval,"approvalStateDefinition").initializer.expression;
  const apply=owner.properties.find(p=>p.name.text==="apply");
  const cases=only(apply,ts.isSwitchStatement).caseBlock.clauses;
  const pol=cases.find(c=>c.expression?.text==="approval/policy");
  assert.equal(pol.statements[0].expression.getText(),"state.policy === event.data.policy ? state : { ...state, policy: event.data.policy }");
  assert.ok(cases.filter(c=>c!==pol).every(c=>!c.getText().includes("policy:")));
  lines.push("function escalationPolicyEvent(tag: string): boolean { return tag === "+pol.expression.getText()+"; }");
  assert.equal(only(decl(approval,"effectivePolicy"),ts.isReturnStatement).expression.getText(),"this.overrideOf(session) ?? this.config.policy ?? 'ask'");
  for(const [family,label] of [["bash","Bash"],["pwsh","Pwsh"]]){
    const tree=dsh("shell/tool-"+family+"/src/index.ts");
    const offer=decl(tree,"approve"+label+"Escalation").initializer;
    const [request,context]=call(offer,"approveEscalation").arguments;
    assert.equal(field(request,"requestedMode").getText(),"mode");
    assert.equal(decl(offer,"effectiveMode").initializer.getText(),"(standingPolicy as SandboxExecutionPolicy).mode");
    assert.equal(field(context,"toolName").text,family);
    assert.equal(field(context,"agent").getText(),"exec.agent");
    assert.equal(field(context,"callId").getText(),"exec.callId");
    const method=only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="execute"&&n.body.getText().includes("const approvedMode"));
    assert.equal(decl(method,"policy").initializer.getText().replace(/\s+/g," "),
      "approvedMode === undefined ? standingPolicy : { ...(standingPolicy as SandboxExecutionPolicy), mode: approvedMode }");
    assert.ok(call(method,"approve"+label+"Escalation").end<decl(method,"request").getStart());
    assert.ok(decl(method,"request").initializer.getText().includes("{ sandboxPolicy: policy }"));
  }
  const fs=dsh("fs/tool-fs/src/sandbox.ts"), resolve=decl(fs,"resolvePolicy");
  assert.equal(resolve.body.statements.at(-1).expression.getText(),"{ ...policy, mode: approvedMode }");
  assert.equal(call(resolve,"approveEscalation").arguments[1].properties.find(p=>p.name.text==="toolName").getText(),"toolName");
  const ptc=dsh("core/tool-executor-ptc/src/ptc.ts");
  const runSpec=call(ptc,"runtime.resolve").arguments[0];
  assert.ok(runSpec.getText().includes("{ sandboxPolicy: policy }"));
  assert.equal(call(ptc,"runtime.run").arguments[0].getText(),"spec");
  const programAsk=call(ptc,"approveEscalation");
  const args=programAsk.arguments;
  assert.equal(field(args[0],"effectiveMode").getText(),"confined.mode");
  assert.equal(field(args[0],"requestedMode").getText(),"args.sandbox_permissions");
  assert.ok(programAsk.parent.parent.parent.parent.parent.getText().includes("policy = { ...confined, mode: approvedMode }"));
  const manager=dsh("boot/plugin-manager/src/tools.ts");
  const gate=call(manager,"approveEscalation");
  assert.equal(field(gate.arguments[0],"requestedMode").text,"danger-full-access");
  assert.equal(field(gate.arguments[1],"toolName").text,"plugin_manager");
  const reason=field(gate.arguments[0],"justification");
  assert.equal(reason.templateSpans.length,1);
  assert.equal(reason.templateSpans[0].expression.getText(),"JSON.stringify(args)");
  lines.push("function escalationManagerReason(encoded: string): string { return "+
    JSON.stringify(reason.head.text)+" + encoded + "+JSON.stringify(reason.templateSpans[0].literal.text)+"; }");
  assert.ok(gate.end<=call(manager,"exec.signal.throwIfAborted").getStart());
  assert.ok(call(manager,"exec.signal.throwIfAborted").end<=decl(manager,"manager").getStart());
  write(lines.join("\n")+"\n");
};
