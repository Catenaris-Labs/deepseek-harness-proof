const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,only,write}) {
  const manager=dsh("subagent/subagent/src/manager.ts"), child=dsh("subagent/subagent/src/child-agent.ts");
  const loop=dsh("core/agent-loop/src/index.ts");
  const compact=n=>n.getText().replace(/\s+/gu,"");
  const call=(body,name)=>only(body,n=>ts.isCallExpression(n)&&n.expression.getText()===name);
  const ordered=nodes=>nodes.slice(1).forEach((node,i)=>assert.ok(nodes[i].pos<node.pos));
  const start=decl(manager,"startLocalNamed"), captured=decl(start,"delegatedPolicies");
  assert.equal(compact(captured.initializer),"captureDelegatedPolicyOverrides(parent)");
  const boundary=call(start,"this.resolveDirectory"), prepared=call(start,"prepare"), lock=call(start,"this.locks.run");
  const materialize=call(start,"this.materialize"), submit=call(start,"this.submitMaterialized");
  ordered([captured,boundary,prepared,lock,materialize,submit]);
  const callback=call(start,"this.trackStartup").arguments[2];
  const firstAwait=callback.body.statements.find(st=>st.getText().includes("await "));
  assert.equal(compact(firstAwait),"constcwd=awaitthis.resolveDirectory(spec,signal)");
  const create=materialize.arguments[0].properties.find(p=>p.name?.text==="create").initializer;
  assert.ok(create.properties.some(p=>ts.isShorthandPropertyAssignment(p)&&p.name.text==="delegatedPolicies"));
  const tracked=decl(manager,"materializeTracked");
  const setup=decl(tracked,"setup").initializer.body.statements;
  assert.equal(setup.length,4);
  assert.deepEqual(setup.map(s=>compact(s.expression)),["inputs.composition.agentPreset!==undefined",
    "create!==undefined","inputs.composition.agentPreset===undefined","inputs.outputSchema!==undefined"]);
  assert.equal(compact(setup[0].thenStatement.statements[0]),"awaitapplyChildComposition(childCtx,create?.parent,inputs.composition)");
  const fresh=setup[1].thenStatement.statements;
  assert.equal(fresh.length,6);
  assert.equal(compact(fresh[0].expression),"inputs.composition.agentPreset!==undefined");
  const preset=call(fresh[0],"child.session.append"),descriptor=call(fresh[1],"child.session.append");
  assert.equal(compact(fresh[2]),"appendDelegatedPolicyOverrides(child.session,create.delegatedPolicies)");
  assert.equal(compact(fresh[3]),"constworkingDirectory=childCtx.get('workingDirectory')");
  assert.equal(compact(fresh[4].expression),"workingDirectory===undefined");
  assert.ok(ts.isThrowStatement(fresh[4].thenStatement.statements[0]));
  assert.equal(compact(fresh[5]),"awaitworkingDirectory.set(child,create.cwd,inputs.signal)");
  assert.equal(compact(setup[2].thenStatement),"awaitapplyChildComposition(childCtx,create?.parent,inputs.composition)");
  call(setup[3],"attachStructuredRuntime");
  const branch=decl(tracked,"handle").initializer;
  assert.equal(compact(branch.condition),"create===undefined");
  for(const [arm,name] of [[branch.whenTrue,"this.ownerCtx.agents.resume"],[branch.whenFalse,"this.ownerCtx.agents.create"]]){
    const arg=call(arm,name).arguments[0];
    assert.ok(arg.properties.some(p=>ts.isShorthandPropertyAssignment(p)&&p.name.text==="setup"));
  }
  const permissions=dsh("interaction/permission-presets/src/index.ts");
  const listener=only(permissions,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.on"&&n.arguments[0].text==="agent/created");
  assert.equal(compact(listener.arguments[1]),"({agent})=>{this.pinInitialPermission(agent.session)}");
  assert.equal(compact(listener.arguments[2]),"{prepend:true}");
  const announceMethod=decl(dsh("core/agent/src/index.ts"),"announce");
  const delivered=call(announceMethod,"this.ctx.serial");
  assert.equal(delivered.arguments[1].text,"agent/created");
  assert.ok(ts.isAwaitExpression(delivered.parent));
  assert.equal(compact(delivered.arguments[2].properties[0]),"agent:entry.agent");
  const resumed=call(decl(manager,"restoreTarget"),"this.materialize").arguments[0];
  assert.ok(resumed.properties.every(p=>p.name?.text!=="create" && !ts.isSpreadAssignment(p)));
  const publish=call(tracked,"this.host.emitLifecycle");
  ordered([branch,call(tracked,"this.resident.set"),publish]);
  assert.equal(publish.arguments[0].text,"subagent/start");
  const init=call(decl(loop,"createAgent"),"this.initializeAgent");
  assert.ok(init.arguments[1].properties.some(p=>compact(p)==="setup:options.setup"));
  const maintenance=call(decl(loop,"initializeAgent"),"agent.runMaintenance").arguments[0];
  const attempt=only(maintenance,ts.isTryStatement);
  const before=call(attempt,"agent.ctx.sessions.announce");
  const guarded=call(attempt,"raceAbort");
  assert.equal(compact(guarded.arguments[0]),"setup?.(agent.ctx,agent)");
  assert.ok(ts.isAwaitExpression(guarded.parent));
  const raced=call(decl(loop,"raceAbort"),"Promise.race");
  assert.equal(compact(raced.arguments[0]),"[Promise.resolve(operation),aborted.promise]");
  const stmts=attempt.tryBlock.statements;
  const setupIndex=stmts.findIndex(st=>st.pos<=guarded.pos&&st.end>=guarded.end);
  assert.deepEqual(stmts.slice(setupIndex+1,setupIndex+5).map(compact),
    ["assertLive()","setupCommit?.commit()","assertLive()","detachAgent=loopCtx.agents.enter(agent)"]);
  const enter=call(attempt,"loopCtx.agents.enter"), announce=call(attempt,"loopCtx.agents.announce");
  ordered([before,guarded,call(attempt,"setupCommit?.commit"),enter,announce]);
  assert.ok(ts.isThrowStatement(attempt.catchClause.block.statements.at(-1)));
  const delegated=decl(child,"appendDelegatedPolicyOverrides").body.statements.map(st=>call(st,"childSession.append").arguments[0].text);
  const lit=JSON.stringify;
  // Preserve the original ordering of each group. Permission values travel with their row in Lean.
  function postBranches(fresh) {
    const forNamed=n=>{
      const before=[...(fresh?["directory","setDirectory"]:[]),...(n?[]:["compose"])];
      return "(structured ? "+lit([...before,"structured"])+" : "+lit(before)+")";
    };
    return (fresh?"fresh ? ":"")+"(named ? "+forNamed(true)+" : "+forNamed(false)+")";
  }
  const spawn=dsh("subagent/subagent-spawn-in-process/src/index.ts");
  const fork=dsh("subagent/subagent-fork-in-process/src/index.ts");
  assert.equal(compact(decl(spawn,"prepareContinuable").body.statements[0]),"returnPromise.resolve({})");
  const ft=decl(fork,"completedTurnPrefix").body.statements;
  assert.equal(compact(ft[0]),"constevents=parent.session.snapshotEvents()");
  const finder=call(ft[1],"events.findLast").arguments[0];
  assert.equal(compact(finder.body.left),"e.type");
  assert.equal(finder.body.operatorToken.kind,ts.SyntaxKind.EqualsEqualsEqualsToken);
  assert.equal(compact(ft[2]),"if(lastEnd===undefined)return[]");
  assert.equal(compact(ft[3]),"returnevents.slice(0,lastEnd.seq+1)");
  const forkPrep=decl(fork,"prepareContinuable").body.statements;
  assert.deepEqual(forkPrep.map(compact),["constseed=completedTurnPrefix(request.parent)","returnPromise.resolve(seed.length>0?{seed}:{})"]);
  const out=[
    "function dsCompleted(tag: string): boolean { return tag === "+lit(finder.body.right.text)+"; }",
    "function dsPre(named: boolean, fresh: boolean): string[] { return named ? (fresh ? "+lit(["compose",preset.arguments[0].text,descriptor.arguments[0].text])+" : ['compose']) : (fresh ? "+lit([descriptor.arguments[0].text])+" : []); }",
    "function dsPost(named: boolean, fresh: boolean, structured: boolean): string[] { return "+
      postBranches(true)+" : "+postBranches(false)+"; }",
    "function dsPublish(won: boolean, live: boolean): string[] { return won && live ? "+
      lit(["agentEnter","agentAnnounce","resident","subagentStart"])+" : []; }",
    ...delegated.map((tag,i)=>"function dsRow"+i+"(): string { return "+lit(tag)+"; }"),
  ];
  write(out.join("\n")+"\n");
};
