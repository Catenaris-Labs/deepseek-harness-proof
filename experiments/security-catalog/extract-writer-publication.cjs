// Successful milestones seen on the ordinary forward path. Await failure or
// cancellation can stop its prefix. Disposal has a separate lifetime.
const assert=require("node:assert/strict");
module.exports=function extract({ts,dsh,only,decl,call,lower,base,program,layout}) {
  const cl=(file,name)=>only(dsh(file),n=>ts.isClassDeclaration(n)&&n.name?.text===name);
  const loop=cl("core/agent-loop/src/index.ts","AgentLoop");
  const backend=cl("session/session-persistence-jsonl/src/index.ts","JsonlSessionPersistence");
  const compact=n=>n.getText().replace(/\s+/gu,"");
  const check=(node,expected)=>assert.equal(compact(node),expected);
  const result=(xs)=>xs.sort((a,b)=>a[0].getStart()-b[0].getStart()).map(x=>x[1]).flat();
  const awaited=node=>assert.ok(ts.isAwaitExpression(node.parent),compact(node));
  const init=decl(loop,"initializeAgent"), publication=call(init,"agent.runMaintenance").arguments[0];
  const suffix=call(publication,"this.appendUnstoredSuffix");
  awaited(suffix);check(suffix,"this.appendUnstoredSuffix(stored,session)");
  const enterSession=call(publication,"agent.ctx.sessions.enter"), announceSession=call(publication,"agent.ctx.sessions.announce");
  const enterAgent=call(publication,"loopCtx.agents.enter"), announceAgent=call(publication,"loopCtx.agents.announce");
  check(enterSession.arguments[0],"session");check(announceSession.arguments[0],"session");
  check(enterAgent.arguments[0],"agent");check(announceAgent.arguments[0],"agent");awaited(announceAgent);
  const ready=only(publication,n=>ts.isBinaryExpression(n)&&compact(n)==="ready=true");
  const body=result([[suffix,"suffix"],[enterSession,"sessionEnter"],[announceSession,"sessionAnnounce"],
    [enterAgent,"agentEnter"],[announceAgent,"agentAnnounce"],[ready,"ready"]]);
  const create=decl(backend,"create"), adopt=call(create,"this.tracker.adopt");
  const registration=call(create,"this.tracker.registerCreated");
  check(registration.arguments[0],"snapshot");check(adopt.arguments[0].arguments[1],"snapshot.id");
  assert.equal(adopt.arguments[0].arguments[3].text,"write");
  const fresh=result([[registration,"reserve"],[adopt,"install"]]);
  const open=decl(backend,"open"), claim=call(open,"this.tracker.claimWrite");
  check(claim.arguments[0],"id");
  const bound=only(open,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.tracker.adopt"&&n.arguments[0].arguments[3].text==="write");
  check(bound.arguments[0].arguments[1],"id");
  const restored=result([[claim,"reserve"],[bound,"install"]]);
  const acquire=decl(loop,"createStoredSession"),persist=call(acquire,"persistence.create");
  awaited(persist);check(persist.arguments[0],"session.header");
  check(decl(acquire,"persistence").initializer,"this.runtime.ctx.get('sessionPersistence')");
  check(acquire.body.statements.at(-1),"return{handle,storedCount:stored?.events.length??0}");
  check(decl(create,"snapshot").initializer,"materializeCreateHeader(header)");
  const own=decl(create,"handle");assert.equal(own.initializer,adopt);
  assert.deepEqual(create.body.statements.filter(ts.isIfStatement).slice(-1).map(compact),["if(seed===undefined)returnhandle"]);
  const store=cl("core/session/src/index.ts","SessionStore"), session=cl("core/session/src/index.ts","Session");
  const snapshot=decl(session,"snapshotEvents");
  check(snapshot.parameters[1].initializer,"this.seq");
  check(only(session,n=>ts.isGetAccessorDeclaration(n)&&n.name.getText()==="seq").body.statements[0],
    "returnSessionLogOffset(this.log.length)");
  check(snapshot.body.statements.at(-1),"returnObject.freeze(this.log.slice(fromSeq,toSeqExclusive))");
  check(snapshot.body.statements[0].expression,"fromSeq===0&&toSeqExclusive===this.log.length");
  check(snapshot.body.statements[0].thenStatement.statements[0],"this.eventsSnapshot??=Object.freeze([...this.log])");
  check(decl(store,"enter").body.statements[0],"constid=session.id");
  const toInit=(node,stored,sess)=>{
    const c=call(node,"this.initializeAgent"),fields=c.arguments[1].properties;
    const find=name=>fields.find(f=>f.name.text===name);
    check(find("session").initializer,sess);check(find("stored").initializer??find("stored").name,stored);
    return [c,["handoff",...body]];
  };
  const simple=decl(loop,"create"),simpleAcquire=call(simple,"this.createStoredSession");
  awaited(simpleAcquire);check(simpleAcquire.arguments[0],"preparation.session");
  const direct=result([[simpleAcquire,fresh],toInit(simple,"stored","preparation.session")]);
  const factory=decl(loop,"createAgent"),choice=decl(factory,"stored").initializer;
  check(choice.condition,"options.signal===undefined");
  const immediate=call(choice.whenTrue,"this.createStoredSession"),wrapped=call(choice.whenFalse,"raceAbortCall");
  awaited(immediate);awaited(wrapped);
  check(immediate.arguments[0],"ownedPreparation.session");
  check(call(wrapped.arguments[0],"this.createStoredSession").arguments[0],"ownedPreparation.session");
  const launched=result([[choice,fresh],toInit(factory,"stored","ownedPreparation.session")]);
  const resume=decl(loop,"resumeWith"),op=call(resume,"persistence.open"),race=call(resume,"raceAbortCall");
  awaited(race);check(race.arguments[0].body,"persistence.open(id,'write',{signal:fused})");
  check(decl(resume,"owned").initializer,"stored");
  check(race.parent.parent.left,"handle");
  check(call(resume,"this.runtime.ctx.sessions.prepare").arguments[0],"id");
  check(call(resume,"this.appendUnstoredSuffix"),"this.appendUnstoredSuffix(stored,preparation.session)");
  const resumedBy=decl(loop,"resume");
  check(decl(resumedBy,"persistence").initializer,"this.runtime.ctx.get('sessionPersistence')");
  check(call(resumedBy,"this.resumeWith"),"this.resumeWith(ownerCtx,persistence,options)");
  const assigned=only(resume,n=>ts.isBinaryExpression(n)&&compact(n)==="stored={handle,storedCount:persisted.length+closers.length}");
  assert.ok(op.end<assigned.getStart()&&assigned.end<decl(resume,"owned").getStart());
  const resumed=result([[op,restored],toInit(resume,"owned","preparation.session")]);
  const fix=decl(loop,"appendUnstoredSuffix"),stmts=fix.body.statements;
  check(stmts[0],"if(stored===undefined)return");
  check(stmts[1],"constsuffix=session.snapshotEvents(SessionLogOffset(stored.storedCount))");
  check(stmts[2].thenStatement,"awaitstored.handle.append(suffix)");check(stmts[3],"stored.storedCount+=suffix.length");
  const appendRepair=call(resume,"handle.append");
  const guard=appendRepair.parent.parent.parent;
  assert.ok(ts.isIfStatement(guard));check(guard.thenStatement,"awaithandle.append(closers)");
  const needsAppend=lower(stmts[2].expression,{"suffix.length":"count"});
  assert.equal(lower(guard.expression,{"closers.length":"count"}),needsAppend);
  program("function wpNeedsAppend(count:number):boolean { return "+needsAppend+"; }\n");
  assert.match(base,/^    - id: session-persistence-jsonl\n      name: '@deepseek-ai\/dsh-session-persistence-jsonl'/m);
  const arr=xs=>"["+xs.map(x=>"."+x).join(",")+"]";
  layout(["namespace HarnessSecurity.WriterPublication",
    "inductive Mode | direct | factory | resume deriving DecidableEq, Repr",
    "inductive Stage | reserve | install | handoff | suffix | sessionEnter | sessionAnnounce | agentEnter | agentAnnounce | ready deriving DecidableEq, Repr",
    "def plan : Mode → List Stage","  | .direct => "+arr(direct),"  | .factory => "+arr(launched),
    "  | .resume => "+arr(resumed),"end HarnessSecurity.WriterPublication",""].join("\n"));
};
