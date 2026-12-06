// Project the route decision and the React agent's public status from pinned ASTs.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, dsh, out] = process.argv.slice(2);
const {ts, only, decl} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file} = require("./source-fixture.cjs")(compiler,dsh);
const policy = file("llm/llm-deepseek-account/src/account-tasks.ts");
const agent = file("core/agent-loop/src/agent.ts");
const session = file("core/session/src/index.ts");
const account = file("account/deepseek-account/src/index.ts");
const plugin = file("llm/llm-deepseek-account/src/index.ts");
const text = node => node.getText();
const compact = node => text(node).replace(/\s+/g,"");
function includes(node, fragments) {
  let rest = compact(node);
  for (const fragment of fragments) {
    const index = rest.indexOf(fragment);
    assert.notEqual(index,-1,fragment);
    rest = rest.slice(index + fragment.length);
  }
}
const status = only(agent,n=>ts.isGetAccessorDeclaration(n) && n.name.getText()==="status");
const statusBody = text(status.body.statements[0].expression);
assert.equal(statusBody,"this.phase.kind === 'idle' || this.phase.kind === 'maintenance' ? 'idle' : 'running'");
const selected = text(decl(policy,"isRunningAccountTask").body.statements[0].expression);
assert.equal(selected,"agent.status === 'running' && agent.session.requestContext()?.provider === provider");
includes(decl(policy,"cancelAccountTasks"),["for(constagentofctx.get('agents')?.list()??[])","if(isRunningAccountTask(agent,provider))","agent.cancel({kind:'hook',reason:'deepseek-account/signed-out'},{keepInbox:true})"]);
includes(decl(policy,"installAccountTaskCancellation"),["scope.on('deepseek-account/signed-out',()=>{cancelAccountTasks(scope,provider)})","registerRunningTaskReport(","reporting.agents.list().some(agent=>isRunningAccountTask(agent,provider))"]);
includes(decl(account,"publishSignedOut"),["constsignedOut=this.signedOut","this.signedOut=newAbortController()","this.ctx.emit('deepseek-account/signed-out')","finally{signedOut.abort()}"]);
includes(decl(account,"hasRunningAccountTasks"),["for(constreportofthis.runningTaskReports)if(report())returntrue","returnfalse"]);
includes(decl(plugin,"apply"),["finally{","if(credential.revoked?.aborted===true)cancelAccountTasks(ctx,PROVIDER)","installAccountTaskCancellation(ctx,PROVIDER)"]);
includes(decl(session,"requestContext"),["this.contextFoldSeq<this.log.length","this.log.slice(this.contextFoldSeq)","if(event.type==='request/context')this.contextFold=deepFreeze({...event.data})","this.contextFoldSeq=this.log.length","returnthis.contextFold"]);
includes(agent,["constrequestContext:RequestContext={provider:config.provider,model:config.model","constpreviousContext=session.requestContext()","if(previousContext?.provider!==requestContext.provider||","session.append('request/context',requestContext)"]);
includes(decl(agent,"cancel"),["if(!options.keepInbox)","this.unadmitted.clear()","this.phase.restoreOnAbort=false","this.inbox.clear()","finally{","if(this.phase.kind!=='idle')","if(!options.keepInbox)this.phase.wakeRequested=false","this.phase.abort.abort(cause)"]);
includes(decl(file("core/agent/src/index.ts"),"list"),["return[...this.store.values()].map(entry=>entry.agent)"]);
const context = decl(agent,"requestContext");
const diff = context.parent.parent.parent.statements.find(n=>ts.isIfStatement(n)&&n.expression.getText().startsWith("previousContext?.provider"));
assert.deepEqual(diff.expression.getText().split(/\s*\|\|\s*/u),[
  "previousContext?.provider !== requestContext.provider","previousContext.model !== requestContext.model",
  "previousContext.contextWindow !== requestContext.contextWindow","previousContext.systemPromptUpdate !== requestContext.systemPromptUpdate"]);
const project = s => s.replaceAll("'","\"");
const result = [
  'function taskContextWrite(had: boolean, before: string, next: string, otherFieldsDiffer: boolean): boolean { return !had || before !== next || otherFieldsDiffer; }',
  'function taskPublicStatus(phase: string): string { return '+project(statusBody.replaceAll("this.phase.kind","phase"))+'; }',
  'function taskLogoutSelect(status: string, hasContext: boolean, bound: string, provider: string): boolean { return '+
    project(selected.replace("agent.status","status").replace("agent.session.requestContext()?.provider === provider","(hasContext && bound === provider)"))+'; }',
];
fs.writeFileSync(path.join(out,"AccountTasksProgram.ts"),result.join("\n")+"\n");
