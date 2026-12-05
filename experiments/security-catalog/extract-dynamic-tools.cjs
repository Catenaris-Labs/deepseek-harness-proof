// Read the direct tools surface of the guarded Host plugin context.
const assert=require("node:assert/strict");
module.exports=function extract({ts,dsh,decl,only,call,field,lower,write}) {
  const guard=dsh("extensions/cordis-host-runner/src/guard.ts");
  const compact=n=>n.getText().replace(/\s+/gu,"");
  const statements=n=>n.body.statements.map(compact);
  const api=decl(guard,"sandboxTools").body.statements[0].expression;
  const names=api.properties.map(p=>p.name.text);
  assert.deepEqual(names,["register","schemas","get"]);
  assert.deepEqual(api.properties.map(p=>compact(p.initializer.body)),[
    "sandboxRegisterTool(ctx,tool)","ctx.tools.schemas(scopeOf(ctx))",
    "ctx.tools.schemas(scopeOf(ctx)).find(schema=>schema.name===name)"]);
  const marker=decl(guard,"assertDynamicTool").body.statements[0];
  assert.ok(ts.isThrowStatement(marker.thenStatement.statements[0]));
  assert.deepEqual(statements(decl(guard,"sandboxRegisterTool")),["assertDynamicTool(tool)","returnctx.tools.register(tool)"]);
  const facade=decl(guard,"sandboxContext");
  assert.equal(compact(decl(facade,"tools").initializer),"sandboxTools(ctx)");
  assert.equal(compact(decl(facade,"readService").initializer.body.statements[0]),"if(name==='tools')returntools");
  assert.equal(compact(only(facade,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="get").initializer.body),"readService(name,false)");
  const trap=only(facade,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="get");
  assert.deepEqual(statements(trap).slice(0,2),["if(prop==='tools')returntools","if(prop==='get')returnget"]);
  const wrap=decl(guard,"guardedPlugin");
  for(const n of ["functionPlugin","objectPlugin.apply"])
    assert.deepEqual(call(wrap,n).arguments.map(compact),["sandboxContext(ctx,reportFailure)","config"]);
  const life=decl(dsh("extensions/cordis-host-runner/src/lifecycle.ts"),"startHostHalf");
  assert.equal(compact(decl(life,"fiber").initializer),"group.ctx.plugin(guardedPlugin(plugin,reportGuardFailure))");
  const runner=dsh("extensions/cordis-host-runner/src/index.ts");
  assert.ok(compact(decl(runner,"requireGroup")).includes("this.group??=this.rootCtx.plugin({name:'cordis-dynamic',apply:()=>{}})"));
  assert.equal(compact(call(runner,"startHostHalf").arguments[0]),"this.requireGroup()");
  const schemas=decl(dsh("core/tools/src/index.ts"),"schemas");
  assert.deepEqual(statements(schemas),["returnthis.definitions(scope,toolSet).map(definition=>projectToolSchema(definition,true))"]);
  const project=decl(dsh("core/tools/src/schema.ts"),"projectToolSchema");
  assert.equal(compact(decl(project,"detached").initializer),"detachParameters?snapshotJsonValue(parameters):parameters");
  assert.equal(compact(project.body.statements.at(-1)),"return{name,description,parameters:detached,...deferLoading===true?{deferLoading}:{}}");
  const bad=lower(marker.expression,{"isPlainRecord(tool)":"plain","(tool as DynamicToolMarker)[DYNAMIC_TOOL] !== true":"!marked"});
  const match=lower(field(api,"get").body.arguments[0].body,{"schema.name":"candidate"});
  const plan=decl(runner,"resolvePlan"), run=only(runner,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="run");
  const conditions=node=>node.body.statements.filter(ts.isIfStatement).map(n=>n.expression);
  assert.equal(compact(decl(plan,"plugin").initializer),"this.owned(agent,pluginId)");
  assert.equal(compact(decl(plan,"definition").initializer),"plugin.packages.get(packageId)");
  assert.deepEqual(statements(decl(runner,"owned")),["constplugin=this.registry.get(pluginId)","returnplugin?.sessionId===agent.id?plugin:undefined"]);
  assert.deepEqual(conditions(plan).map(compact),["plugin===undefined","definition===undefined",
    "mode==='update'&&(current===undefined||current===packageId)","mode==='run'&&current!==undefined&&current!==packageId",
    "!allowActiveAttach&&this.starting.has(pluginId)"]);
  assert.equal(compact(decl(run,"plan").initializer),"this.resolvePlan(agent,pluginId,packageId,mode)");
  assert.deepEqual(conditions(run).map(compact),["!plan.ok","signal?.aborted===true",
    "this.registry.pendingRequestFor(pluginId)!==undefined","plan.definition.clientCode===undefined"]);
  const direct=run.body.statements.find(n=>ts.isIfStatement(n)&&compact(n.expression)==="plan.definition.clientCode===undefined");
  assert.deepEqual(call(direct,"this.activate").arguments.map(compact),["plan","undefined","false","attempt"]);
  const need=lower(decl(run,"requiresApproval").initializer,{"plan.plugin.clientVersionUpdatesApproved":"future",
    "plan.plugin.approvedClientPackages.has(packageId)":"approved"});
  const modeMap={"current === undefined":"!hasCurrent","current === packageId":"same"};
  const modeUpdate=lower(conditions(plan)[2],modeMap);
  const modeRun=lower(conditions(plan)[3],{"current !== undefined":"hasCurrent","current !== packageId":"!same"});
  write("function dtRefused(plain: boolean, marked: boolean): boolean { return "+bad+"; }\n"+
    "function dtOwnVerb(name: string): number { return "+names.map((v,i)=>"name === "+JSON.stringify(v)+" ? "+(i+1)+" : ").join("")+"0; }\n"+
    "function dtBadMode(mode: string, hasCurrent: boolean, same: boolean): boolean { return ("+modeUpdate+") || ("+modeRun+"); }\n"+
    "function dtNeedsApproval(future: boolean, approved: boolean): boolean { return "+need+"; }\n"+
    "function dtMatches(candidate: string, name: string): boolean { return "+match+"; }\n");
};
