// Keep the two queue reads separate: a synchronous observer of the first
// splice can modify the turn queue before the optional second removal.
const assert=require("node:assert/strict");
module.exports=function extract({dsh,ts,decl,only}){
  const inbox=dsh("core/agent-loop/src/inbox.ts"),driver=dsh("core/agent-loop/src/agent.ts");
  const repair=dsh("core/session/src/repair.ts");
  const compact=n=>n.getText().replace(/\s/gu,"");
  function ordered(node,...parts){
    let text=compact(node);
    for(const part of parts){const start=text.indexOf(part);assert.notEqual(start,-1,part);text=text.slice(start+part.length);}
  }
  const claim=decl(inbox,"claim");
  ordered(claim,"this.mutate('next-step',0,this.nextStep.length,[],false,taken)","if(target===",
    "this.mutate('next-turn',0,1,[],false,taken)","claimed.push(...queued)","for(constmessageofclaimed)this.dispatch.emit('agent/inbox/claimed'","returnclaimed");
  ordered(decl(inbox,"mutate"),"if(actualDeleteCount===0&&inserted.length===0)return[]","taken?.(target,message)",
    "this.session.append('agent/inbox/spliced',splice)","returnremoved");
  ordered(decl(driver,"preStep"),"this.inbox.claim(target,position.turn,(source,message)=>pending.set(message.id,{source,message}))","this.dispatch.waterfall(");
  const step=only(driver,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="step");
  const context=only(step,n=>ts.isIfStatement(n)&&compact(n.expression)==="message.source.kind==='runtime-context'").expression.getText().replace("message.source.kind","kind");
  ordered(decl(driver,"preStep"),"messages:context===undefined?claimed:[...claimed,context]");
  ordered(step,"if(firstAttempt)","for(constmessageofdecision.messages)","this.session.append('user/message',message,{surfaceOp:'append'})","pending.delete(message.id)","pending.clear()","firstAttempt=false");
  const scan=decl(repair,"interruptedInboxRestores");
  ordered(scan,"['next-step','next-turn']","newMap<","queuedMoveSource(","pending[target].splice(start,removedCount,...inserted)","claimed.set(message.id,{message,target})","for(constmessageofinserted)claimed.delete(message.id)",
    "case'user/message':claimed.delete(event.data.id)","case'turn/start':case'step/end':case'turn/end':claimed.clear()","[...claimed.values()].filter(","restores.push({target,start:0,inserted})");
  ordered(decl(repair,"openTurnClosers"),"if(openTurn===null||last===undefined)return[]","if(cause.kind==='interrupted')","interruptedInboxRestores(events)","if(openStep!==null)","type:'turn/end'");
  const turn=only(claim,ts.isIfStatement).expression.getText();
  const take=only(scan,n=>ts.isIfStatement(n)&&compact(n.expression).includes("outcome===")).expression.getText()
    .replace("outcome === undefined","noOutcome").replace("inserted.length","count");
  return "function rcTurn(target: string): boolean { return "+turn+"; }\n"+
    "function rcContext(kind: string): boolean { return "+context+"; }\n"+
    "function rcTake(noOutcome: boolean, count: number): boolean { return "+take+"; }\n";
};
