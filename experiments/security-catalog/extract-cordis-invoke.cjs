// Project the synchronous dispatch prefix and the captured registration slot.
const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,only,lower,write}) {
  const host = dsh("extensions/cordis-host-runner/src/index.ts");
  const compact = node => node.getText().replace(/\s+/gu,"");
  const stmts = node => node.body.statements.map(compact);
  const invoke = decl(host,"invoke");
  const [plugin,absent,run,stale,handler,missing,delivery] = invoke.body.statements;
  assert.equal(invoke.body.statements.length,7);
  assert.deepEqual([plugin,run,handler].map(compact),[
    "constplugin=this.registry.get(pluginId)","construn=plugin.run","consthandler=run.handlers.get(method)"
  ]);
  const failure = branch => {
    assert.ok(ts.isIfStatement(branch) && branch.elseStatement === undefined);
    const [ret] = branch.thenStatement.statements;
    assert.equal(branch.thenStatement.statements.length,1);
    assert.ok(ts.isReturnStatement(ret));
    const props = ret.expression.properties;
    assert.deepEqual(props.map(p=>p.name.text),["ok","code","message"]);
    assert.equal(props[0].initializer.kind,ts.SyntaxKind.FalseKeyword);
    assert.ok(ts.isStringLiteral(props[1].initializer));
    return props[1].initializer.getText();
  };
  assert.ok(ts.isTryStatement(delivery) && !delivery.finallyBlock);
  assert.deepEqual(delivery.tryBlock.statements.map(compact),["return{ok:true,value:awaithandler(args)asJsonValue}"]);
  assert.deepEqual(delivery.catchClause.block.statements.map(compact),[
    "constfailure=errorDetails(error)","this.steerHostHandlerFailure(plugin,run,method,failure)",
    "return{ok:false,code:'handler-error',...failure}"
  ]);
  const guard = decl(dsh("extensions/cordis-host-runner/src/guard.ts"),"normalizeHandler");
  const checks = guard.body.statements;
  assert.equal(checks.length,4);
  assert.ok([checks[0],checks[1]].every(n=>ts.isThrowStatement(n.thenStatement.statements[0])));
  assert.equal(compact(checks[2]),"constrawHandler=fnas(args:unknown)=>unknown");
  assert.equal(compact(checks[3]),'return{method,handler:async(args:unknown):Promise<unknown>=>cloneJson(awaitrawHandler(args),`harness.handle("${method}")result`),}');
  const fresh = decl(host,"startFresh");
  const initial = decl(fresh,"run").initializer;
  assert.equal(compact(initial.properties.find(p => p.name?.text==="handlers").initializer),"newMap()");
  assert.equal(compact(initial.properties.find(p => p.name?.text==="handlerDisposers").initializer),"[]");
  const start = compact(fresh);
  const initAt = start.indexOf("handlers:newMap()");
  const evaluateAt = start.indexOf("awaitthis.startHost(plugin,definition.hostCode,run)");
  const publishAt = start.indexOf("plugin.run=run");
  assert.ok(initAt>=0 && initAt<evaluateAt && evaluateAt<publishAt);
  const registration = decl(decl(host,"startHost"),"handle").initializer;
  const release = decl(registration,"dispose").initializer.body.statements[0];
  assert.deepEqual(stmts(registration).filter((_,i)=>i!==2),[
    "constnormalized=normalizeHandler(method,fn)","run.handlers.set(normalized.method,normalized.handler)",
    "run.handlerDisposers.push(dispose)","returndispose"
  ]);
  assert.equal(compact(release.thenStatement),"run.handlers.delete(normalized.method)");
  assert.ok(compact(decl(host,"startHost")).includes("createSandbox(plugin.pluginId,{handle})"));
  assert.deepEqual(stmts(decl(host,"retract")).slice(0,4),["construn=plugin.run","if(run===undefined)return","deleteplugin.run","for(constdisposeofrun.handlerDisposers.splice(0))dispose()"]);
  const registry = dsh("extensions/cordis-host-runner/src/registry.ts");
  assert.deepEqual(stmts(decl(registry,"get")),["returnthis.plugins.get(id)"]);
  const missingRun = lower(absent.expression,{"plugin === undefined":"!present","plugin.run === undefined":"!active"});
  const wrongRun = lower(stale.expression,{"run.pluginRunId":"activeId","pluginRunId":"asked"});
  const badName = lower(checks[0].expression,{"typeof method !== 'string'":"!text","method.length === 0":"empty"});
  const badFn = lower(checks[1].expression,{"typeof fn !== 'function'":"!callable"});
  const same = lower(release.expression,{"run.handlers.get(normalized.method)":"installed","normalized.handler":"released"});
  const noHandler = lower(missing.expression,{"handler === undefined":"!found"});
  write([
    `function ciReason(present: boolean, active: boolean, activeId: string, asked: string, found: boolean): string { return (${missingRun}) ? ${failure(absent)} : (${wrongRun}) ? ${failure(stale)} : (${noHandler}) ? ${failure(missing)} : 'call'; }`,
    `function ciRegister(text: boolean, empty: boolean, callable: boolean): boolean { return !(${badName}) && !(${badFn}); }`,
    `function ciRelease(installed: number, released: number): boolean { return ${same}; }`
  ].join("\n")+"\n");
};
