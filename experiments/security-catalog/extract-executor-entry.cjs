// Pin the path from the loop's batch to the two stock executor implementations,
// and the two scheduler transfers to the shared dispatch method.
const assert = require("node:assert/strict");
const path = require("node:path");
const {createRequire} = require("node:module");
module.exports = function extract({ts,dsh,decl,only,call,pinnedText,dshRoot,write}) {
  const compact=n=>n.getText().replace(/\s+/g,"");
  const body=n=>n.body.statements.map(compact);
  const methods=dsh("core/tools/src/index.ts");
  const execute=decl(methods,"execute"), select=decl(methods,"selectExecutor"), set=decl(methods,"setExecutor");
  assert.deepEqual(body(execute),["constinvalidBatch=duplicateToolCallError(input.calls)","if(invalidBatch!==undefined)throwinvalidBatch","returnthis.selectExecutor(input.agent).execute(input)"]);
  assert.deepEqual(body(select),["letrecord:Registration|undefined","for(constkeyofscopeChainOf(scope)){record=this.scoped.get(key)if(record!==undefined)break}","record??=this.root","constexecutor=record?.executor","if(executor===undefined)thrownewToolExecutorUnavailableError()","returnexecutor"]);
  const reg=body(set);
  assert.equal(reg[0],"constscope=scopeOf(this.ctx)");
  assert.equal(reg[1],"constexisting=scope===undefined?this.root:this.scoped.get(scope)");
  assert.ok(reg[2].startsWith("if(existing?.executor!==undefined)throw"));
  assert.equal(reg[3],"constrecord:Registration={executor}");
  const effect=only(set,ts.isFunctionExpression);
  assert.equal(compact(effect.body.statements.at(-2)),"if(scope===undefined)this.root=recordelsethis.scoped.set(scope,record)");
  const dispose=effect.body.statements.at(-1).expression.expression;
  assert.deepEqual(body(dispose),["record.executor=undefined"]);
  const dup=decl(dsh("core/tools/src/executor.ts"),"duplicateToolCallError");
  const [short,seen,loop,last]=dup.body.statements;
  assert.equal(compact(short),"if(calls.length<2)returnundefined");
  assert.equal(compact(seen),"constseen=newSet<ToolCallId>()");
  assert.equal(compact(loop.initializer),"const{id}");assert.equal(compact(loop.expression),"calls");
  assert.equal(compact(loop.statement.statements[0].expression),"seen.has(id)");
  assert.equal(loop.statement.statements[0].thenStatement.expression.arguments[1].text,"INVALID_RESPONSE");
  assert.equal(compact(loop.statement.statements[1]),"seen.add(id)");
  assert.equal(compact(last),"returnundefined");
  const agent=dsh("core/agent-loop/src/agent.ts");
  const invoke=call(agent,"this.loopCtx.tools.execute");
  assert.equal(compact(invoke.arguments[0]),"{calls:toolCalls,signal,agent:this,log:{turn,step},maxParallelToolCalls,toolSet:decision.toolSet,}");
  assert.equal(compact(decl(agent,"toolCalls").initializer),"message.content.filter(block=>block.type==='tool-call')");
  const native=dsh("core/tool-executor-native/src/index.ts"),ptc=dsh("core/tool-executor-ptc/src/index.ts");
  for(const [provider,ctors] of [[native,"newNativeToolExecutor(ctx)"],[ptc,"newPtcExecutor(ctx,config)"]]){
    assert.equal(compact(call(decl(provider,"apply"),"ctx.tools.setExecutor").arguments[0]),ctors);
    assert.deepEqual(body(decl(provider,"execute")),["returnexecuteToolBatch(input,this.pipeline,this.maxParallel)"]);
  }
  const reject=only(ptc,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="reject").initializer.body;
  const ptcStart=only(dsh("core/tool-executor-ptc/src/ptc.ts"),n=>ts.isMethodDeclaration(n)&&n.name.getText()==="start");
  const send=call(ptcStart,"executor.dispatch");
  const guard=only(ptcStart,n=>ts.isIfStatement(n)&&n.thenStatement.pos<send.pos&&send.end<=n.thenStatement.end);
  assert.equal(compact(decl(ptcStart,"prepared").initializer),"awaitexecutor.prepare(input)");
  assert.equal(guard.expression.getText(),"prepared.kind === 'dispatch'");
  assert.equal(send.arguments[0].getText(),"prepared.exec");
  const constant=decl(dsh("core/tools/src/contracts.ts"),"RUN_CODE_NAME").initializer.getText();
  const nameGuard=reject.condition.getText().replace("RUN_CODE_NAME",constant);
  const test=compact(short.expression).replace("calls.length","count");
  const req=createRequire(path.resolve(dshRoot,"packages/boot/config-editor/package.json"));
  const pkg=process.env.DSH_YAML_ROOT||"yaml";
  assert.equal(req(path.join(pkg,"package.json")).version,"2.9.0");
  const yaml=req(pkg), base="dsh:packages/bundle/";
  function patch(name){
    const doc=yaml.parseDocument(pinnedText(base+name),{customTags:[{tag:"tag:yaml.org,2002:js",resolve:s=>s}]});
    assert.deepEqual(doc.errors,[]);return doc.toJS();
  }
  const plugins=["native","ptc"].map(k=>"@deepseek-ai/dsh-tool-executor-"+k);
  const rootMounts=patch("base/cordis.patch.yml").flatMap(p=>p.insert).filter(r=>plugins.includes(r.name));
  assert.deepEqual(rootMounts.map(r=>[r.id,r.name,r.disabled]),[
    ["tool-executor-native",plugins[0],undefined],["tool-executor-ptc",plugins[1],true]]);
  const patches=JSON.parse(pinnedText(base+"web-app/package.json")).dsh.bundle.patch;
  assert.equal(patches[0],"./cordis.patch.yml");
  for(const p of patch("web-app/cordis.patch.yml")) {
    assert.ok(!rootMounts.some(r=>r.id===p.id)&&!plugins.includes(p.name));
    assert.ok(!(p.insert??[]).some(r=>plugins.includes(r.name)||rootMounts.some(x=>x.id===r.id)));
  }
  const overrides=[];
  function walk(rows,preset){
    for(const r of rows){
      if(plugins.includes(r.name)){assert.equal(r.disabled,undefined);overrides.push([preset,r.name]);}
      if(r.group && Array.isArray(r.config))walk(r.config,preset);
    }
  }
  for(const file of patches.slice(1))for(const p of patch("web-app/"+file.slice(2)))for(const row of p.insert){
    assert.equal(row.name,"@deepseek-ai/dsh-agent-preset");walk(row.config.plugins,row.config.id);
  }
  assert.deepEqual(overrides,[["ptc",plugins[1]]]);
  const family=s=>JSON.stringify(s.slice("@deepseek-ai/dsh-tool-executor-".length));
  const fromPreset="function exProfileKind(preset: string): string {return "+
    overrides.map(([id,name])=>"preset === "+JSON.stringify(id)+" ? "+family(name)+" : ").join("")+
    family(rootMounts[0].name)+";}\n";
  write(fromPreset+"function exShortBatch(count: number): boolean {return "+test+";}\n"+
    "function exRepeated(seen: boolean): boolean {return "+loop.statement.statements[0].expression.getText().replace("seen.has(id)","seen")+";}\n"+
    "function exPtcReject(name: string,nested: boolean): boolean {return "+nameGuard+";}\n"+
    "function exNestedDispatch(kind: string): boolean {return "+guard.expression.getText().replace("prepared.kind","kind")+";}\n");
};
