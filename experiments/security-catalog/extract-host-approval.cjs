// Pin the call ABI and the effect ordering. Lower the Host guards directly
// from their TypeScript expressions before LemmaScript translates them.
const assert = require("node:assert/strict");
module.exports = function extract({ts, dsh, decl, call, only, lower, write}) {
  const compact = node => node.getText().replace(/\s+/gu, "");
  const args = node => node.arguments.map(compact);
  const statements = node => node.statements.map(compact);
  const client = dsh("extensions/cordis-client-runner/src/client/orchestrator.ts");
  const bridge = dsh("extensions/cordis-client-runner/src/client/index.ts");
  const host = dsh("extensions/cordis-host-runner/src/index.ts");
  const registry = dsh("extensions/cordis-host-runner/src/registry.ts");
  const approve = decl(client, "approve");
  assert.equal(compact(decl(approve,"request").initializer), "this.requests.get(requestId)");
  const pageGuard = approve.body.statements[1].expression;
  assert.deepEqual(call(approve,"this.orchestrate").arguments[0].properties.map(compact),
    ["agentId:request.agentId","pluginId:request.pluginId","packageId:request.packageId",
     "mode:request.mode","requestId","approveFutureVersions","hasClientHalf:true"]);
  assert.deepEqual(statements(decl(client,"orchestrate").body).slice(0,2),
    ["construnning=this.inFlight.get(plan.pluginId)","if(running!==undefined)returnrunning"]);
  assert.deepEqual(args(call(decl(client,"orchestrate"),"this.drive")), ["plan"]);
  assert.equal(compact(decl(decl(client,"drive"),"started").initializer),"awaitthis.startHost(plan)");
  assert.deepEqual(args(call(decl(client,"startHost"),"this.env.host.runHostHalf")),
    ["plan.agentId","plan.pluginId","plan.packageId","plan.mode","plan.requestId??null","plan.approveFutureVersions??false"]);
  assert.deepEqual(args(call(bridge,"ctx.remote.dynamicCordisRunner.runHostHalf")),
    ["agentId","pluginId","packageId","mode","requestId","approveFutureVersions"]);
  const open = decl(client,"open");
  const automatic = call(open,"this.orchestrate").arguments[0];
  assert.deepEqual(automatic.properties.map(compact),["agentId:request.agentId","pluginId:request.pluginId",
    "packageId:request.packageId","mode:request.mode","requestId:request.requestId","hasClientHalf:true"]);
  assert.equal(compact(open.body.statements[1].expression),"!request.requiresApproval");
  const hostHalf = decl(host,"runHostHalf");
  assert.deepEqual(args(call(hostHalf,"this.resolvePlan")),["agent","pluginId","packageId","mode","requestId===null"]);
  const branch = only(hostHalf,n=>ts.isIfStatement(n) && compact(n.expression)==="requestId!==null");
  const body = branch.thenStatement;
  assert.deepEqual(body.statements.map(n=>n.kind),[ts.SyntaxKind.VariableStatement,ts.SyntaxKind.IfStatement,
    ts.SyntaxKind.VariableStatement,ts.SyntaxKind.VariableStatement,ts.SyntaxKind.IfStatement,
    ts.SyntaxKind.ExpressionStatement,ts.SyntaxKind.IfStatement]);
  assert.equal(compact(decl(body,"pending").initializer),"this.registry.peekRequest(requestId)");
  assert.equal(compact(decl(body,"latest").initializer),"plan.plugin.latestRun");
  assert.equal(compact(body.statements[5]),"attempt=latest");
  assert.equal(compact(body.statements[6].expression),"pending.requiresApproval");
  assert.deepEqual(statements(body.statements[6].thenStatement),
    ["plan.plugin.approvedClientPackages.add(packageId)","if(approveFutureVersions)plan.plugin.clientVersionUpdatesApproved=true"]);
  assert.deepEqual(args(call(hostHalf,"this.activate")),["plan","requestId??undefined","attaching","attempt"]);
  assert.equal(compact(decl(hostHalf,"attaching").initializer),"attempt.pluginRunId===plan.plugin.run?.pluginRunId");
  assert.equal(compact(decl(registry,"peekRequest").body.statements[0]),"returnthis.pendingRequests.get(id)");
  decl(dsh("extensions/cordis-host-runner/src/sandbox.ts"),"precheckCode");
  const define = decl(host,"define");
  assert.equal(compact(decl(define,"packageId").initializer),"brandString<CordisDynamicPackageId>(this.registry.mintPackageId())");
  assert.deepEqual(decl(define,"definition").initializer.properties.map(compact),["packageId","name","purpose",
    "...request.code.host===undefined?{}:{hostCode:request.code.host}",
    "...request.code.client===undefined?{}:{clientCode:request.code.client}"]);
  assert.deepEqual(args(call(define,"plugin.packages.set")),["packageId","definition"]);
  const activate = decl(host,"activate"), fresh = decl(host,"startFresh");
  assert.deepEqual(statements(activate.body).slice(0,3),["constinFlight=this.starting.get(plan.plugin.pluginId)",
    "if(inFlight!==undefined)returninFlight","conststarting=this.startFresh(plan,requestId,allowActiveAttach,attempt)"]);
  const attached = fresh.body.statements[1];
  const run = decl(fresh,"run").initializer;
  assert.deepEqual(run.properties.slice(0,2).map(compact),["pluginRunId:attempt.pluginRunId","packageId:definition.packageId"]);
  assert.deepEqual(args(call(fresh,"this.startHost")),["plugin","definition.hostCode","run"]);
  assert.ok(statements(fresh.body).includes("plugin.run=run"));
  assert.deepEqual(attached.thenStatement.statements[0].expression.properties.map(compact),
    ["ok:true","pluginId:plugin.pluginId","packageId:definition.packageId","pluginRunId:plugin.run.pluginRunId",
      "waitingFor:missingFor(this.ctx,plugin.run)","startedHere:false"]);
  assert.deepEqual(fresh.body.statements.at(-1).expression.properties.map(compact),
    ["ok:true","pluginId:plugin.pluginId","packageId:definition.packageId","pluginRunId:run.pluginRunId",
      "waitingFor:missingFor(this.ctx,run)","startedHere:true"]);
  const read = decl(host,"getClientCode");
  assert.equal(compact(decl(read,"plugin").initializer),"this.owned(agent,pluginId)");
  assert.equal(compact(decl(read,"run").initializer),"plugin.run");
  assert.equal(compact(decl(read,"definition").initializer),"plugin.packages.get(run.packageId)");
  const readGuards = read.body.statements.filter(ts.isIfStatement);
  assert.equal(compact(readGuards[0].expression),"plugin===undefined");
  assert.equal(compact(readGuards[2].expression),"definition?.clientCode===undefined");
  assert.deepEqual(read.body.statements.at(-1).expression.properties.map(compact),
    ["code:definition.clientCode","name:definition.name","pluginId","packageId:run.packageId","pluginRunId"]);
  const drive = decl(client,"drive");
  assert.deepEqual(args(call(drive,"this.env.host.getClientCode")),["plan.agentId","plan.pluginId","started.pluginRunId"]);
  assert.deepEqual(call(drive,"this.env.runner.load").arguments[0].properties.map(compact),
    ["pluginId:source.pluginId","packageId:source.packageId","pluginRunId:source.pluginRunId",
      "agentId:plan.agentId","name:source.name","code:source.code"]);
  const expression = (name,params,node,subs) => "function "+name+"("+params+"): boolean { return "+lower(node,subs)+"; }";
  const expected = lower(decl(body,"expectedStatus").initializer,{"pending.requiresApproval":"needs"});
  write([
    expression("haAttach","permitted: boolean, samePackage: boolean, sameRun: boolean",attached.expression,
      {"allowActiveAttach":"permitted","plugin.run?.packageId === definition.packageId":"samePackage",
       "plugin.run.pluginRunId === attempt.pluginRunId":"sameRun"}),
    expression("haWrongRead","missing: boolean, current: string, requested: string",readGuards[1].expression,
      {"run === undefined":"missing","run.pluginRunId":"current","pluginRunId":"requested"}),
    expression("haSkip","missing: boolean, needs: boolean",pageGuard,
      {"request === undefined":"missing","request.requiresApproval":"needs"}),
    expression("haWrongTicket","missing: boolean, plugin: string, pkg: string, verb: string, pluginId: string, packageId: string, mode: string",
      body.statements[1].expression,{"pending === undefined":"missing","pending.pluginId":"plugin","pending.packageId":"pkg","pending.mode":"verb"}),
    "function haExpected(needs: boolean): string { return "+expected+"; }",
    expression("haWrongAttempt","missing: boolean, actual: string, ticket: string, status: string, expectedStatus: string, needs: boolean",
      body.statements[4].expression,{"latest === undefined":"missing","latest.pluginRunId":"actual",
        "pending.pluginRunId":"ticket","latest.status":"status","pending.requiresApproval":"needs"})
  ].join("\n")+"\n");
};
