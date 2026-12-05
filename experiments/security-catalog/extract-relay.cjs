// Pin the admission order around async boundaries and lower the decisions used
// by both the live relay and its eventual parent-facing settlement notice.
const assert = require("node:assert/strict");
module.exports = function relay({dsh,decl,only,ts}) {
  const mgr=dsh("subagent/subagent/src/manager.ts"), names=dsh("subagent/subagent/src/names.ts");
  const ctl=dsh("subagent/tool-subagent-control/src/index.ts"), msgs=dsh("subagent/subagent/src/continuation-messages.ts");
  const compact=n=>n.getText().replace(/\s/gu,"");
  function ordered(node,...parts) {
    let tail=compact(node);
    for(const part of parts){const pos=tail.indexOf(part);assert.notEqual(pos,-1,part);tail=tail.slice(pos+part.length);}
  }
  ordered(decl(dsh("llm/llm/src/content.ts"),"contentHasImage"),"content.some(block=>block.type==='image')");
  const msg=dsh("llm/llm/src/message.ts");
  ordered(decl(msg,"createUserMessage"),"createMessage({...input,role:'user'");
  ordered(decl(msg,"createMessage"),"deepFreeze(structuredClone({...input,id:brandString<MessageId>(randomUUID())");
  const tool=decl(ctl,"sendMessage").initializer;
  ordered(tool,"name:'send_message'","constsender=exec.agent","if(!sender)","type:'text',text:args.message","awaitctx.subagents.resolveName(sender,args.agent,exec.signal)","awaitctx.subagents.sendMessage(sender,targetId,message,{signal:exec.signal})","return{messageId}");
  ordered(decl(ctl,"apply"),"ctx.tools.register(sendMessage)","if(!interrupt)return");
  const send=decl(mgr,"sendMessage");
  ordered(send,"options.signal.throwIfAborted()","constroot=this.rootOf(sender)","if(sender.id===targetId)","this.assertAdmitting(sender)","createAgentMessage(sender,agentAddress(this.pathOf(sender,root),sender.id),content)","constactivation=this.resident.get(sender.id)","this.deliverToMember(root,targetId,[...message.content]","delivery:'steer',source:message.source","authorize:()=>{this.assertAdmitting(sender)}","onAccepted:()=>","activation.omitClosingText=true");
  ordered(decl(mgr,"closingTeardownFor"),"if(this.draining)return'manager'","this.rootOf(agent)","this.closingRoots.has(root)");
  ordered(decl(mgr,"assertAdmitting"),"this.closingTeardownFor(agent)","if(closing===undefined)","this.resident.get(agent.id)?.closing!==undefined","return","thrownewSubagentError");
  ordered(decl(mgr,"deliverToMember"),"this.assertAdmitting(root)","options.signal.throwIfAborted()","awaitthis.locks.run(childId","if(childId===root.id)","options.authorize?.()","this.assertAdmitting(root)","this.sendWaking(root,message,options.delivery)","options.onAccepted?.()","return{messageId:message.id}","this.resident.get(childId)","awaitthis.restoreTarget(root,childId,options.signal)","awaitthis.submitMaterialized(restored,content,options,root)","if(activation.root!==root)","requireLocalActivation(activation)","return{closing:activation.closing}","this.submitAdmitted(activation,content,options,root)","awaitPromise.allSettled([result.closing])");
  ordered(decl(mgr,"submitMaterialized"),"this.submitAdmitted(activation,content,options,parent)","this.accept(activation)","returnmessageId");
  ordered(decl(mgr,"submitAdmitted"),"createUserMessage({content,source:options.source})","options.signal.throwIfAborted()","options.authorize?.()","this.assertAdmitting(parent)","this.deliver(activation,message,options.delivery)","this.wake(activation)","options.onAccepted?.()","returnmessage.id");
  ordered(decl(mgr,"deliver"),"activation.closing!==undefined","requireLocalActivation(activation)","local.structured?.acceptsInput()===false","local.handle.agent.steer(message)");
  ordered(decl(mgr,"sendWaking"),"activationAgent(parentActivation)===parent","this.deliver(parentActivation,message,delivery)","this.wake(parentActivation)","parent.steer(message)");
  ordered(decl(mgr,"materializeTracked"),"omitClosingText:false","'agent/inbox/claimed',()=>{","activation.omitClosingText=false","'session/event',","if(event.type==='tool/call')activation.omitClosingText=false");
  ordered(decl(mgr,"notifySettlement"),"createSettlementMessage(","activation.kind==='local'&&activation.omitClosingText");
  ordered(decl(msgs,"createAgentMessage"),"content:[","text:`Agent${senderName}sentamessage:`","...content","source:agentMessageSource(sender)");
  ordered(decl(names,"agentAddress"),"if(path==='')returnROOT_AGENT_NAME","returnpath??id");
  const src=decl(msgs,"agentMessageSource").body.statements[0].expression.properties;
  assert.deepEqual(src.map(compact),["kind:'agent-message'","form:'relay'","senderSessionId:sender.id"]);
  const flag=only(send,n=>ts.isIfStatement(n)&&compact(n.expression).includes("ancestors.at(-1)")).expression;
  const lowered=flag.getText().replace("activation?.kind === 'local'","isLocal").replace("activation.ancestors.at(-1) === targetId","lastMatches");
  assert.equal(lowered.replace(/\s/gu,""),"isLocal&&lastMatches");
  const event=only(decl(mgr,"materializeTracked"),n=>ts.isIfStatement(n)&&compact(n.expression)==="event.type==='tool/call'").expression;
  return [
    "function relayDirect(isLocal: boolean, lastMatches: boolean): boolean { return "+lowered+"; }",
    "function relayReset(kind: string): boolean { return "+event.getText().replace("event.type","kind")+"; }",
    "function relayKind(): string { return "+src[0].initializer.getText()+"; }",
    "function relayForm(): string { return "+src[1].initializer.getText()+"; }"
  ].join("\n")+"\n";
};
