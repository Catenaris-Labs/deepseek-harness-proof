// Follow the fixed driver from its catch boundary to the public continuation view.
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,only,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file}=require("./source-fixture.cjs")(compiler,dsh);
const agent=file("core/agent-loop/src/agent.ts"),proj=file("api/session-controller/src/continuation.ts");
function ordered(node,parts) {
  let s=node.getText().replace(/\s+/gu,"");
  for(const part of parts){const at=s.indexOf(part);assert.notEqual(at,-1,part);s=s.slice(at+part.length);}
}
const cause=decl(agent,"abortedCancelCause");
ordered(cause,["if(!signal.aborted)returnundefined","switch(cause.kind)","case'user':case'parent':case'disposed':return{kind:cause.kind}","case'hook':return{kind:'hook',reason:cause.reason}"]);
const withReason=only(cause,n=>ts.isCaseClause(n)&&n.expression.text==="hook");
const turn=only(agent,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="turn");
ordered(turn,["signal.throwIfAborted()","constturn=phase.turn+1","this.session.append('turn/start',{turn})","phase.turn=turn",
  "constdecision=awaitthis.preStep","turnEnds={kind:'blocked'}","turnEnds={kind:'completed'}","deferredStepEnd=step",
  "constcause=abortedCancelCause(signal)","if(cause!==undefined)","turnEnds={kind:'aborted',reason:cause}","turnEnds={kind:'error'",
  "if(turnEnds?.kind==='aborted'&&phase.restoreOnAbort&&pending.size>0)","if(!phase.restoreOnAbort)break","this.inbox.splice(lane,0,0,",
  "if(deferredStepEnd!==undefined)this.session.append('step/end'","this.session.append('turn/end',{turn,reason:turnEnds!})","pending.clear()"]);
function guardAt(fragment) {
  return only(turn,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith(fragment)).expression.getText();
}
const defer=guardAt("signal.aborted && phase.restoreOnAbort").replace("signal.aborted","aborted")
  .replace("phase.restoreOnAbort","restore").replace("pending.size","count");
const restore=guardAt("turnEnds?.kind === 'aborted'").replace("turnEnds?.kind === 'aborted'","aborted")
  .replace("phase.restoreOnAbort","restore").replace("pending.size","count");
const session=file("core/session/src/index.ts");
ordered(decl(session,"commit"),["this.surfaceManager.validateNext(event)","collectSessionCallbacks(","this.log.push(event)","invokeContainedSessionObservers(","entry.detach()"]);
const policy=decl(proj,"CONTINUABLE_FAILURES").initializer.arguments[0].elements.map(n=>n.text);
const end=only(proj,n=>ts.isCaseClause(n)&&n.expression.text==="turn/end");
const gate=decl(end,"ending").initializer.condition.getText().replace(/\s+/gu," ");
assert.equal(gate,"event.data.reason.kind === 'error' && CONTINUABLE_FAILURES.has(event.data.reason.error.code) && state.admitted && state.failedAttempt");
ordered(end,["event.seq:null","returnending===null?EMPTY:{...EMPTY,ending}"]);
const check=policy.map(c=>"code === "+JSON.stringify(c)).join(" || ");
const pureGate=gate.replace("event.data.reason.kind","kind").replace("'error'",'"error"')
  .replace("CONTINUABLE_FAILURES.has(event.data.reason.error.code)","("+check+")").replaceAll("state.","");
fs.writeFileSync(path.join(out,"TurnEvidenceProgram.ts"),[
  'function turnDefer(aborted: boolean, restore: boolean, count: number): boolean { return '+defer+'; }',
  'function turnRestore(aborted: boolean, restore: boolean, count: number): boolean { return '+restore+'; }',
  'function turnCauseHasReason(kind: string): boolean { return kind === '+JSON.stringify(withReason.expression.text)+'; }',
  'function turnContinue(kind: string, code: string, admitted: boolean, failedAttempt: boolean): boolean { return '+pureGate+'; }'
].join("\n")+"\n");
