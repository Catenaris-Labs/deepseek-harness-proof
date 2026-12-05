const assert=require("node:assert/strict");
const path=require("node:path");
const {createRequire}=require("node:module");

module.exports=function extract({ts,dsh,decl,only,call,lower,pinnedText,dshRoot,write,fixture}){
  const selector=dsh("subagent/tool-subagent/src/preset-selection.ts");
  const tool=dsh("subagent/tool-subagent/src/index.ts"),service=dsh("subagent/subagent/src/index.ts");
  const registry=dsh("preset/agent-preset-registry/src/index.ts"),child=dsh("subagent/subagent/src/child-agent.ts");
  const compact=n=>n.getText().replace(/\s+/gu,"");
  const returns=n=>only(n,ts.isReturnStatement).expression;
  const rows=decl(selector,"resolve").body.statements, lines=[];
  assert.deepEqual(rows.map(s=>ts.SyntaxKind[s.kind]),["FirstStatement","IfStatement","IfStatement","IfStatement","ReturnStatement"]);
  assert.equal(compact(rows[0]),"constid=request.agent_preset");
  assert.equal(compact(rows[1].thenStatement),"returnthis.config.agentPreset");
  assert.equal(compact(rows[4]),"returnid");
  for(const [j,code] of [[2,"PRESET_SELECTION_DISABLED"],[3,"PRESET_NOT_ALLOWED"]])
    assert.equal(rows[j].thenStatement.statements[0].expression.arguments[1].text,code);
  function flag(name,params,node,replacements){lines.push("function "+name+"("+params+"): boolean { return "+lower(node,replacements)+"; }");}
  flag("dpRejectId","text: boolean, listed: boolean",rows[3].expression,{"typeof id !== 'string'":"!text","this.choices.includes(id)":"listed"});
  assert.equal(compact(rows[1].expression),"id===undefined");assert.equal(compact(rows[2].expression),"this.choices===undefined");
  const provider=decl(selector,"assertProvider").body.statements[0];
  flag("dpRejectProvider","configured: boolean, capable: boolean, inherits: boolean",provider.expression,{"this.configured":"configured","provider.capabilities.agentPreset":"capable","provider.inheritsParentContext":"inherits"});
  const needs=decl(service,"assertCapabilities").body.statements[0];
  flag("dpRejectRequested","named: boolean, capable: boolean, inherits: boolean",needs.expression,{"request.agentPreset !== undefined":"named","provider.capabilities.agentPreset":"capable","provider.inheritsParentContext":"inherits"});
  const execute=only(tool,n=>ts.isMethodDeclaration(n)&&n.name.text==="execute"&&n.body?.getText().includes("presets.resolve"));
  const resolve=call(execute,"presets.resolve"),send=call(execute,"ctx.subagents.startActivation");
  assert.ok(resolve.end<send.pos);assert.equal(compact(resolve.arguments[0]),"argsasPresetSelectionRequest");
  const spread=decl(execute,"request").initializer.properties;
  assert.ok(spread.some(p=>compact(p)==="...agentPreset===undefined?{}:{agentPreset}"));
  assert.deepEqual(send.arguments[0].properties.map(compact),["provider:config.provider","label:args.description","...args.name===undefined?{}:{name:args.name}","...request","signal:exec.signal","delivery:'parent'"]);
  assert.equal(compact(decl(execute,"parent").initializer),"exec.agent");
  const activation=only(service,n=>ts.isMethodDeclaration(n)&&n.name.text==="startActivation"&&n.body);
  const exact=only(activation,n=>ts.isIfStatement(n)&&n.expression.getText().includes("get(spec.parent.id)"));
  assert.equal(compact(exact.expression),"this.ctx.get('agents')?.get(spec.parent.id)!==spec.parent");
  const local=call(activation,"manager.startLocal");assert.ok(local.pos>exact.end);
  assert.equal(compact(local.arguments[0]),"spec");
  assert.deepEqual(local.arguments[1].body.statements.map(compact),["this.assertProviderCurrent(provider)","returnprepare(request)"]);
  assert.equal(compact(decl(service,"assertProviderCurrent").body.statements[0].expression),"this.providers.get(provider.name)!==provider");
  const compose=decl(child,"applyChildComposition");
  assert.equal(compact(compose.body.statements[0].expression),"composition.agentPreset!==undefined");
  assert.deepEqual(call(compose,"presets.mount").arguments.map(compact),["childCtx","composition.agentPreset"]);
  const retained=decl(registry,"retain");
  assert.equal(compact(retained.body.statements[0]),"constwanted=id??this.defaultId");
  const loop=retained.body.statements[1].statement.statements;
  assert.equal(compact(loop[0]),"constrecord=this.definitions.get(wanted)");
  assert.equal(compact(loop[2]),"constbroken=awaitthis.diagnostic(record)");
  assert.equal(compact(loop[3]),"if(this.definitions.get(wanted)!==record)continue");
  assert.equal(compact(loop[4]),"constgeneration=record.generation");
  flag("dpBroken","broken: boolean, missing: boolean",loop[5].expression,{"broken !== undefined":"broken","generation === undefined":"missing"});
  assert.deepEqual(loop.slice(-2).map(compact),["generation.users++","returngeneration"]);
  const collect=decl(registry,"collect").body.statements;
  flag("dpKeep","retired: boolean, users: number",collect[0].expression,{"!generation.retired":"!retired","generation.users":"users"});
  assert.deepEqual(collect.slice(1).map(compact),["this.generations.delete(generation.key)","awaitgeneration.scope.dispose()"]);
  const inherit=decl(registry,"composeFrom");
  assert.equal(compact(inherit.body.statements[0]),"constgeneration=this.generationFor(parent)");
  assert.deepEqual(inherit.body.statements.slice(-3).map(compact),["if(this.bindings.has(key))thrownewError('Childalreadyjoinedapreset')","this.join(ctx,key,generation)","returngeneration.mount.presetId"]);
  const via=decl(registry,"generationFor");
  assert.deepEqual(via.body.statements.map(compact),["constkey=scopeOf(ctx)","constparent=key===undefined?undefined:scopeParentOf(key)","returnparent===undefined?undefined:this.generations.get(parent)"]);
  const join=decl(registry,"join");
  assert.deepEqual(join.body.statements.slice(0,3).map(compact),[
    "constbinding={parent:bindScopeParent(key,generation.key),generation}",
    "generation.users++","this.bindings.set(key,binding)"
  ]);
  assert.equal(compact(inherit.body.statements[2]),"constkey=scopeOf(ctx)");
  assert.ok(compact(inherit.body.statements[3]).startsWith("if(key===undefined)throw"));
  const release=call(join,"ctx.effect").arguments[0].body.body;
  assert.deepEqual(release.statements.map(compact),["this.bindings.delete(key)","binding.generation.users--","awaitthis.collect(binding.generation)"]);
  const req=createRequire(path.resolve(dshRoot,"packages/boot/config-editor/package.json"));
  const pkg=process.env.DSH_YAML_ROOT||"yaml";assert.equal(req(path.join(pkg,"package.json")).version,"2.9.0");
  const yaml=req(pkg), prefix="dsh:packages/bundle/web-app/";
  const patches=JSON.parse(pinnedText(prefix+"package.json")).dsh.bundle.patch;
  const parse=p=>{const d=yaml.parseDocument(pinnedText(prefix+p.slice(2)),{customTags:[{tag:"tag:yaml.org,2002:js",resolve:s=>s}]});assert.deepEqual(d.errors,[]);return d.toJS();};
  assert.equal(patches[0],"./cordis.patch.yml");
  const ids=["tool-subagent","tool-subagent-fork"];
  for(const id of ids){const rows=parse(patches[0]).filter(r=>r.id===id);assert.deepEqual(rows,[{id,disabled:true}]);}
  const found=[];
  function walk(preset,list){
    for(const row of list){
      if(row.name==="@deepseek-ai/dsh-tool-subagent"){
        assert.ok(!row.disabled);assert.equal(row.config.agentPreset,undefined);assert.equal(row.config.allowedAgentPresets,undefined);
        found.push({preset,...row.config});
      }
      if(row.group && Array.isArray(row.config))walk(preset,row.config);
    }
  }
  for(const p of patches.slice(1))for(const patch of parse(p))for(const r of patch.insert){assert.equal(r.name,"@deepseek-ai/dsh-agent-preset");walk(r.config.id,r.config.plugins);}
  assert.equal(new Set(found.map(r=>r.preset+"/"+r.toolName)).size,found.length);assert.ok(found.length>0);
  lines.push("function dpStock(preset: string, tool: string): string { return "+found.map(r=>
    "preset === "+JSON.stringify(r.preset)+" && tool === "+JSON.stringify(r.toolName)+" ? "+JSON.stringify(r.provider)+" : ").join("")+"''; }");
  fixture(JSON.stringify(found));write(lines.join("\n")+"\n");
};
