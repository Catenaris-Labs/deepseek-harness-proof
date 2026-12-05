// The claim is the last registry mutation before the first await. Check the
// statement sequence as well as the guards translated by LemmaScript.
const assert = require("node:assert/strict");
module.exports = function extract({ts,dsh,decl,lower,write}) {
  const host = dsh("extensions/cordis-host-runner/src/index.ts");
  const registry = dsh("extensions/cordis-host-runner/src/registry.ts");
  const compact = node => node.getText().replace(/\s+/gu,"");
  const statements = method => method.body.statements.map(compact);
  const resolve = decl(host,"resolveRequestRun");
  const nodes = resolve.body.statements;
  assert.deepEqual(statements(resolve).map((s,i)=>i===3 || i===4 ? compact(nodes[i].thenStatement) : s),[
    "constpending=this.registry.peekRequest(requestId)","if(pending===undefined)return{accepted:false}",
    "constplugin=this.registry.get(pending.pluginId)","return{accepted:false}","return{accepted:false}",
    "this.registry.claimRequest(requestId)","constsettled=awaitthis.settleActivation(plugin,resolution,requestId)",
    "this.announceResolved(requestId,resolution,pending.requiresApproval?undefined:'completed')",
    "this.steerRunOutcome(pending,settled)","return{accepted:true}"]);
  assert.deepEqual(statements(decl(registry,"claimRequest")),["constpending=this.pendingRequests.get(id)",
    "if(pending!==undefined)this.pendingRequests.delete(id)","returnpending"]);
  assert.deepEqual(statements(decl(registry,"armRequest")),["this.pendingRequests.set(id,pending)"]);
  assert.deepEqual(statements(decl(registry,"disarmRequest")),["this.pendingRequests.delete(id)"]);
  assert.deepEqual(statements(decl(host,"cancelPending")).slice(0,4),[
    "constrequestId=this.registry.pendingRequestFor(pluginId)","if(requestId===undefined)return",
    "constpending=this.registry.claimRequest(requestId)","if(pending===undefined)return"]);
  assert.deepEqual(statements(decl(registry,"pendingRequestFor")),[
    "for(const[requestId,request]ofthis.pendingRequests){if(request.pluginId===pluginId)returnrequestId}","returnundefined"]);
  const settle = decl(host,"settleActivation");
  const effects = statements(settle);
  assert.ok(effects[0].startsWith("if(plugin===undefined)return{ok:false,"));
  assert.equal(compact(settle.body.statements[2].expression),"!resolution.ok");
  const failure = settle.body.statements[2].thenStatement.statements;
  assert.equal(compact(failure[0].expression),"resolution.reason==='rejected'");
  assert.ok(compact(failure[0].thenStatement.statements.at(-1)).startsWith("return{ok:false,reason:'rejected'"));
  assert.equal(compact(failure[3]),"if(ownsRun)awaitthis.retract(plugin)");
  assert.equal(effects[3],"construn=plugin.run");
  assert.ok(effects[4].startsWith("if(run===undefined||run.pluginRunId!==resolution.pluginRunId){return{ok:false,"));
  assert.equal(effects[6],"this.commitActivation(plugin,run)");
  assert.deepEqual(statements(decl(host,"commitActivation")).slice(0,3),[
    "plugin.currentPackageId=run.packageId","deleteplugin.nextPackageId","deleterun.startedForRequest"]);
  const ok = {"resolution.ok":"success","plugin?.run?.pluginRunId !== resolution.pluginRunId":"different"};
  const success = lower(nodes[3].expression,ok);
  const failureGuard = lower(nodes[4].expression,{...ok,"resolution.pluginRunId !== undefined":"named"});
  const retract = lower(decl(settle,"ownsRun").initializer,{"run !== undefined":"active",
    "resolution.pluginRunId === run.pluginRunId":"same","requestId === undefined":"direct",
    "run.startedForRequest === requestId":"owner","resolution.startedHere !== false":"started"});
  const page = dsh("extensions/cordis-client-runner/src/client/orchestrator.ts");
  const bridge = dsh("extensions/cordis-client-runner/src/client/index.ts");
  assert.deepEqual(statements(decl(page,"startUserRun")),["returnthis.orchestrate(request)"]);
  const half = decl(host,"runHostHalf");
  const tagged = half.body.statements.find(n=>ts.isIfStatement(n) && compact(n.expression)==="requestId!==null");
  const panel = tagged.elseStatement;
  assert.deepEqual(panel.statements.map(n=>n.kind),[ts.SyntaxKind.VariableStatement,ts.SyntaxKind.IfStatement,
    ts.SyntaxKind.VariableStatement,ts.SyntaxKind.ExpressionStatement,ts.SyntaxKind.IfStatement,ts.SyntaxKind.IfStatement]);
  assert.equal(compact(decl(panel,"pending").initializer),"this.registry.pendingRequestFor(pluginId)");
  assert.equal(compact(panel.statements[1].expression),"pending!==undefined");
  assert.equal(compact(panel.statements[3]),"attempt=attached??this.createAttempt(plan)");
  assert.equal(compact(panel.statements[4]),"if(attached===undefined){plan.plugin.nextPackageId=packageIdplan.plugin.latestRun=attempt}");
  assert.equal(compact(panel.statements[5]),"if(plan.definition.clientCode!==undefined)plan.plugin.approvedClientPackages.add(packageId)");
  const attach = lower(decl(panel,"attached").initializer.condition,{"plan.plugin.run?.packageId === packageId":"samePackage",
    "plan.plugin.latestRun?.pluginRunId === plan.plugin.run.pluginRunId":"sameRun"});
  assert.deepEqual(statements(decl(host,"settleUserRun")).slice(0,3),["constplugin=this.owned(agent,pluginId)",
    "if(plugin===undefined)return{ok:false,reason:'plugin-missing',message:missingPluginMessage(pluginId)}",
    "constsettled=awaitthis.settleActivation(plugin,resolution)"]);
  const remote = bridge.getText().replace(/\s+/gu,"");
  assert.ok(remote.includes("ctx.remote.dynamicCordisRunner.settleUserRun(agentId,pluginId,resolution)"));
  assert.ok(remote.includes("ctx.remote.dynamicCordisRunner.resolveRequestRun(requestId,resolution)"));
  const uiFace = dsh("extensions/ui-cordis/src/client/index.ts");
  assert.ok(compact(uiFace).includes("onRun:request=>runner.startUserRun(request)"));
  assert.deepEqual(statements(decl(dsh("extensions/ui-cordis/src/client/status.ts"),"packageOf")),
    ["returnrow.packages.find(pkg=>pkg.packageId===packageId)"]);
  const panelSource = dsh("extensions/ui-cordis/src/client/CordisPanel.tsx").getFullText();
  const jsx = ts.createSourceFile("CordisPanel.tsx",panelSource,ts.ScriptTarget.Latest,true,ts.ScriptKind.TSX);
  const rows = [];
  function visit(node) {
    if(ts.isCallExpression(node) && node.expression.getText()==="onRun") rows.push(node.arguments[0]);
    ts.forEachChild(node,visit);
  }
  visit(jsx);
  assert.equal(rows.length,5);
  for(const row of rows) {
    assert.deepEqual(row.properties.map(p=>p.name.getText()),["agentId","pluginId","packageId","mode","hasClientHalf"]);
    assert.equal(compact(row.properties[0].initializer),"listed.agentId");
    assert.ok(ts.isShorthandPropertyAssignment(row.properties[1]));
  }
  const mode = decl(jsx,"runMode").initializer;
  const modeGuard = lower(mode.condition,{"listed?.currentPackageId !== undefined":"current","selectedPackageId !== listed.currentPackageId":"different"});
  const cases = (column,names) => rows.map(row => {
    const expr = row.properties[column].initializer;
    const replacement = names[compact(expr)];
    assert.notEqual(replacement,undefined,expr.getText());
    return replacement;
  }).reduceRight((rest,expr,i)=>rest===undefined?expr:"button === "+i+" ? "+expr+" : "+rest,undefined);
  const pkg = cases(2,{"selectedPackageId":"selected","selectedPackage.packageId":"listedSelected","activePackage.packageId":"active",
    "nextPackageId":"next","currentPackageId":"current"});
  const verb = cases(3,{"runMode":"selectedMode","'run'":"'run'","currentPackageId===undefined?'run':'update'":"hasCurrent ? 'update' : 'run'"});
  const client = cases(4,{"selectedPackage?.hasClientHalf===true":"selected","selectedPackage.hasClientHalf":"selected","true":"true",
    "packageOf(listed,nextPackageId)?.hasClientHalf===true":"next","packageOf(listed,currentPackageId)?.hasClientHalf===true":"current"});
  write("function hsSelectedMode(current: boolean, different: boolean): string { return ("+modeGuard+") ? "+
    mode.whenTrue.expression.getText()+" : "+mode.whenFalse.expression.getText()+"; }\n"+
    "function hsButtonPackage(button: number, selected: string, listedSelected: string, active: string, next: string, current: string): string { return "+pkg+"; }\n"+
    "function hsButtonMode(button: number, selectedMode: string, hasCurrent: boolean): string { return "+verb+"; }\n"+
    "function hsButtonClient(button: number, selected: boolean, next: boolean, current: boolean): boolean { return "+client+"; }\n"+
    "function hsPanelAttach(samePackage: boolean, sameRun: boolean): boolean { return "+attach+"; }\n"+
    "function hsWrongRun(success: boolean, named: boolean, different: boolean): boolean { return ("+
    success+") || ("+failureGuard+"); }\nfunction hsRetract(active: boolean, same: boolean, direct: boolean, owner: boolean, started: boolean): boolean { return "+retract+"; }\n");
};
