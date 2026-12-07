// Execute a real model call, the bundled factory, captured extension API,
// runner binding and AgentSession's setter. Record only the final array write.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
module.exports = async function compare({compiler,pi,out,loop,env,fixture}) {
  const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,pi);
  const {ts}=require("../lemmascript-catalog/source.cjs")(compiler);
  const loader=file("coding-agent/src/core/extensions/loader.ts");
  const makeRuntime=load(declarations(loader,["createExtensionRuntime"]),"createExtensionRuntime",{
    McpServerRegistry: class {setChangeListener(){}}
  });
  const makeApi=load(declarations(loader,["createExtensionAPI"]),"createExtensionAPI");
  const Runner=methods(file("coding-agent/src/core/extensions/runner.ts"),["bindCore"]);
  const Session=methods(file("coding-agent/src/core/agent-session.ts"),["_bindExtensionCore"]);
  const search=file("coding-agent/src/extensions/tool-search/tool.ts");
  const Type={String:()=>({type:"string"}),Number:()=>({type:"number"}),Optional:x=>x,
    Object:properties=>({type:"object",required:["query"],properties})};
  const makeTool=load(search.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n"),
    "createToolSearchToolDefinition",{Type});
  const bundled=file("coding-agent/src/extensions/tool-search/index.ts");
  const makeExtension=load(declarations(bundled,["createToolSearchExtension"]),"createToolSearchExtension",
    {createToolSearchToolDefinition:makeTool});
  const lines=["import PiFreshPermissions","open HarnessSecurity PiInvocation PiStockSession PiPendingTools PiSearchGrant PiSearchGrantBinding",
    'private def config : Config := ⟨fun _ => false,false,fun _ => false,false,fun _ => false,fun k => if k == "tool_search" then "model-only" else "deferred"⟩',
    'private def reg (shadow : Bool) : Registration := ⟨[],9,9,if shadow then [⟨"tool_search",99,99⟩] else []⟩',
    'private def live (n : Nat) : Live := ⟨⟨config,[],[⟨"tool_search",9,9⟩,⟨"amber",n,n⟩],fun _ => false⟩,⟨[⟨"tool_search",9,9⟩],[],[]⟩⟩',
    'private def heap : Heap := ⟨fun sid => sid+100, fun sid => live (if sid=1 then 12 else 23)⟩',
    'private def keyView (w : Option Store) := w.map fun v => (v.session,v.agentState,v.tools.map (fun t => (t.name,t.definition)))',
    'private def attempt (xs : List Change) (shadow veto valid active hasHit nonblank positive liveApi : Bool) (dest : Nat) := do',
    '  let session : PiStockSession.Session := ⟨"/fixture", fun _ => 0, fun _ => 0⟩',
    '  let q : Query := ⟨nonblank,positive,1,fun k => hasHit && k == "amber",fun _ _ => true⟩',
    '  let origin := PiStockRead.Origin.model .parallel [] (if active then ["tool_search"] else [])',
    '  issue 7 xs heap config session (reg shadow) origin ⟨"tool_search",0,"search"⟩ ⟨false,true,true,false,veto,false⟩ ⟨fun _ n => some n, fun _ _ => if valid then some 1 else none⟩ true (heap.current dest) (fun _ => q) ⟨liveApi,true,true,true⟩' ];
  // The normal harness snapshots its tool list for this request. The actual
  // extension runtime, rather than the test dispatch object, owns the setter.
  for(const mode of ["normal","unbound","rebind","stale","emptyInvalidation","failedApi","veto",
    "schema","blank","limit","noMatch","unlisted","shadow","postStoreFailure"]){
    const rt=makeRuntime(), runner=Object.assign(new Runner(),{runtime:rt});
    const ext={path:"builtin:tool-search",sourceInfo:{path:"builtin:tool-search"},tools:new Map()};
    const api=makeApi(ext,rt,"/fixture",{});
    makeExtension()(api.api);
    if(mode==="failedApi") api.discard(); else api.commit();
    const stock=ext.tools.get("tool_search").definition;
    const trace=[], q=JSON.stringify;
    function makeSession(sid,token) {
      const target=fixture("amber",token,{exposure:"deferred"});
      const shadow={...stock,execute:async()=>({content:[]})};
      const defs=[stock,target,...(mode==="shadow"?[shadow]:[])];
      const {s}=env([],defs);
      s.setActiveToolsByName(["tool_search"]);
      const at=s.agent.state;
      let current=at.tools;
      Object.defineProperty(at,"tools",{configurable:true,get:()=>current,set:v=>{
        for (const tool of v) assert.strictEqual(tool.execute,s._toolRegistry.get(tool.name).execute);
        current=v;
        trace.push([sid,sid+100,v.map(t=>[t.name,t.name==="amber"?token:9])]);
      }});
      if(mode==="postStoreFailure")s._rebuildSystemPrompt=()=>{throw Error("fixture after publication");};
      return s;
    }
    const a=makeSession(1,12), b=makeSession(2,23);
    const changes=[];
    function bind(s,id){Session.prototype._bindExtensionCore.call(s,runner);changes.push(".bind 7 "+id);}
    if(mode!=="unbound")bind(a,1);
    if(mode==="rebind")bind(b,2);
    if(mode==="stale"||mode==="emptyInvalidation"){
      const message=mode==="stale"?undefined:"";
      rt.invalidate(message);
      changes.push(".invalidate 7 "+(message===undefined?"none":'(some "")'));
    }
    const request={type:"toolCall",id:"search",name:"tool_search",arguments:{
      query:mode==="schema"?42:mode==="blank"?"   ":mode==="noMatch"?"zzzquux":"amber",
      limit:mode==="limit"?0:1}};
    const result=await loop.executeToolCalls({tools:mode==="unlisted"?[]:a.agent.state.tools,messages:[]},
      {content:[request]},{toolExecution:"parallel",beforeToolCall:async()=>({block:mode==="veto"})},
      new AbortController().signal,async()=>{});
    assert.ok(result);
    assert.ok(trace.length<=1);
    const success=["normal","rebind","emptyInvalidation","postStoreFailure"].includes(mode);
    assert.equal(trace.length,Number(success),mode);
    if(trace.length){
      const sid=mode==="rebind"?2:1;
      assert.deepEqual(trace[0],[sid,100+sid,[["tool_search",9],["amber",sid===1?12:23]]],mode);
    }
    const term="attempt ["+changes.join(",")+"] "+[mode==="shadow",mode==="veto",mode!=="schema",
      mode!=="unlisted",mode!=="noMatch",mode!=="blank",mode!=="limit",mode!=="failedApi",mode==="rebind"?2:1].join(" ");
    const expected=trace.length?"some ("+trace[0][0]+","+trace[0][1]+",["+
      trace[0][2].map(([name,n])=>"("+q(name)+","+n+")").join(",")+"])":"none";
    lines.push("#guard keyView ("+term+") == "+expected);
  }
  const sourceFactory=file("coding-agent/src/core/tools/index.ts").statements.find(n=>n.name?.text==="createAllToolDefinitions");
  const originals=sourceFactory.body.statements.at(-1).expression.properties.map(p=>p.name.text);
  const rt=makeRuntime(),runner=Object.assign(new Runner(),{runtime:rt});
  const ext={path:"builtin:tool-search",sourceInfo:{path:"builtin:tool-search"},tools:new Map()};
  const activeApi=makeApi(ext,rt,"/fixture",{});
  makeExtension()(activeApi.api);activeApi.commit();
  const registered=ext.tools.get("tool_search").definition;
  const codeModule=file("coding-agent/src/extensions/codemode/index.ts");
  const makeCodemode=load(declarations(codeModule,["createCodemodeExtension"]),"createCodemodeExtension",{
    createCodemodeToolDefinition:()=>fixture("codemode",8,{exposure:"model-only"})
  });
  let codemode;
  makeCodemode()({registerTool:tool=>{codemode=tool;}});
  const base=originals.map((name,i)=>fixture(name,i));
  for(const include of [false,true]){
    const {s}=env([], [registered,codemode]);
    const extensionRunner=s._extensionRunner;
    const Build=methods(file("coding-agent/src/core/agent-session.ts"),["_buildRuntime"],{
      createAllToolDefinitions:()=>Object.fromEntries(base.map(t=>[t.name,t])),
      ExtensionRunner:class{constructor(){return extensionRunner;}},ModelRegistry:class{}
    });
    Object.assign(s,{_cwd:"/fixture",_resourceLoader:{getExtensions:()=>({extensions:[],runtime:{}})},
      settingsManager:{getImageAutoResize:()=>true,getShellCommandPrefix:()=>undefined,getShellPath:()=>undefined},
      _bindExtensionCore(){},_applyExtensionBindings(){}});
    Build.prototype._buildRuntime.call(s,{includeAllExtensionTools:include});
    s.sessionManager={getBranch:()=>[{type:"thinking_level_change",thinkingLevel:"off"}]};
    s._restoreToolsFromTranscript([]);
    const model=s.getActiveToolNames(),nested=s._getCallableTools().map(t=>t.name);
    assert.deepEqual(model,["read","bash","edit","write"]);assert.deepEqual(nested,model);
    for(const [route,names] of [[".model .parallel",model],[".nested",nested]]){
      const state="(PiFreshPermissions.startup s "+include+")";
      lines.push('#guard (let s : PiStockSession.Session := ⟨"/fixture",fun _ => 1,fun _ => 2⟩; '+
        '(PiStockRead.sourceTools '+state+'.catalog.cfg '+state+'.catalog.all (PiFreshPermissions.origin s '+include+
        ' ('+route+'))).2.map Tool.name) == '+JSON.stringify(names));
    }
  }
  const session=env(base,[registered,codemode]).s;
  Session.prototype._bindExtensionCore.call(session,runner);
  session.setActiveToolsByName(["tool_search"]);
  const state=session.agent.state,active=state.tools;
  let stores=0;
  Object.defineProperty(state,"tools",{get:()=>active,set:()=>stores++});
  lines.push('private def staticLive : Live := ⟨⟨{config with exposure := fun k => ((PiSearchDefaults.levels.lookup k).getD "hidden")},[],PiSearchDefaults.levels.map (fun x => ⟨x.1,9,9⟩),fun _ => false⟩,⟨[⟨"tool_search",9,9⟩],[],[]⟩⟩');
  for(const query of [...originals,"codemode","tool_search"]) {
    const call={type:"toolCall",id:"static",name:"tool_search",arguments:{query,limit:10}};
    const batch=await loop.executeToolCalls({tools:active,messages:[]},{content:[call]},
      {toolExecution:"parallel"},new AbortController().signal,async()=>{});
    assert.equal(batch.messages.length,1);
    assert.equal(batch.messages[0].isError,false);
    assert.deepEqual(batch.messages[0].details.loaded,[]);
    assert.equal(stores,0);
    lines.push('#guard (hits staticLive ⟨true,true,10,fun k => k == '+JSON.stringify(query)+',fun _ _ => true⟩).length == '+batch.messages[0].details.loaded.length);
  }
  fs.writeFileSync(path.join(out,"PiSearchGrantObservations.lean"),lines.join("\n")+"\n");
  console.log("14 tool_search binding traces and 10 static catalog model queries, 4 fresh dispatch lists");
};
