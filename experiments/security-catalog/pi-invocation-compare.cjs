// Execute the actual session loadout, nested runner, agent scheduler, schema
// validator and definition wrapper. Tool bodies record entry without doing I/O.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const {createHash}=require("node:crypto");
const {pathToFileURL}=require("node:url");
const [compiler,pi,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,pi);
const {ts}=require("../lemmascript-catalog/source.cjs")(compiler);
const {literal:L,oracle}=require("./oracle.cjs");
const root=path.resolve(pi,"packages"), schema=path.join(root,"schema/src");
const digest=createHash("sha256");
for(const name of fs.readdirSync(schema,{recursive:true}).filter(n=>n.endsWith(".ts")).sort()){
  digest.update(name.split(path.sep).join("/")).update("\0").update(fs.readFileSync(path.join(schema,name))).update("\0");
}
assert.equal(digest.digest("hex"),require("./sources.json")["pi:packages/schema/src/"],"pinned schema implementation");
const body=tree=>tree.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
const source=(p,obj,env={})=>load(body(file(p)),obj,env);
const declTree=file("coding-agent/src/core/agent-session.ts");
const wrapper=source("coding-agent/src/core/tools/tool-definition-wrapper.ts","wrapToolDefinition");
const wrapped=source("coding-agent/src/core/extensions/wrapper.ts","wrapRegisteredTools",{wrapToolDefinition:wrapper});
const Runner=source("coding-agent/src/core/nested-tool-calls.ts","NestedToolCallRunner");
const names=["getAllTools","_startRun","_restoreToolsFromTranscript","_applyToolLoadout","getActiveToolNames","_getToolExposure","_isAllowedTool","_isActivatable",
  "_setActiveTools","setActiveToolsByName","_refreshToolRegistry","_getCallableTools","_executeNestedToolCall",
  "_installAgentRequestProjection","_installAgentToolHooks","_beforeToolCall","_isActivatedOnRegistration","_isDeclarable","_normalizePromptSnippet","_normalizePromptGuidelines"];
const mcp=file("coding-agent/src/core/mcp-servers.ts");
const isMcpToolName=load(declarations(mcp,["LIST_MCP_RESOURCES_TOOL","LIST_MCP_RESOURCE_TEMPLATES_TOOL","READ_MCP_RESOURCE_TOOL",
  "MCP_RESOURCE_TOOLS","isMcpToolName"]),"isMcpToolName");
const defs=["open PiInvocation Lean PermissionEntry",
  'private def sampleCfg (excluded matched mcp : List String) (limited filterMcp : Bool) (exposures : List (String × String)) : Config := ⟨excluded.contains,limited,matched.contains,filterMcp,mcp.contains,fun k => (exposures.lookup k).getD "direct"⟩',
  'private def result (e : Option PiInvocation.Entry) : Json := match e with | none => .null | some v => Json.arr #[toJson v.tool.definition,toJson v.id,toJson v.args]',
  'private def probeCodec (prep val : Bool) (n : Nat) : Codec := ⟨fun _ x => if prep then some x else none,fun _ _ => if val then some n else none⟩',
  'private def json (s : String) := (Json.parse s).toOption.getD .null'];
const check=oracle(out,"PiInvocationObservations","PiInvocation",defs);
const list=a=>"["+a.map(L).join(",")+"]";
const j=v=>"(json "+L(JSON.stringify(v))+")";
const bools=[false,true];
let Session,loop,observeBatch;
async function loadRuntime(){
  const {compile}=await import(pathToFileURL(path.join(schema,"validator.ts")));
  const {formats}=await import(pathToFileURL(path.join(schema,"formats/index.ts")));
  const validateToolArguments=source("ai/src/utils/validation.ts","validateToolArguments",{compile,formats});
  loop=source("agent/src/agent-loop.ts","({executeToolCalls,runToolCall,prepareToolCall,failToolCallsFromTruncatedMessage})",{PI_ATTRIBUTION:"",validateToolArguments});
  // Install a read-only observation at finalization. The public ID is
  // intentionally insufficient for identifying the toolCall object here.
  const tree=file("agent/src/agent-loop.ts");
  const end=tree.statements.find(n=>n.name?.getText()==="emitToolExecutionEnd");
  const observe='  observeFinalized(finalized);';
  const instrumented=end.getText().replace(end.body.getText(),'{'+observe+end.body.getText().slice(1));
  const withReport=body(tree).replace(end.getText(),instrumented);
  observeBatch=observeFinalized=>load(withReport,"({executeToolCalls,failToolCallsFromTruncatedMessage})",
    {PI_ATTRIBUTION:"",validateToolArguments,observeFinalized});
  const virtual=file("coding-agent/src/core/virtual-models.ts");
  const isVirtualModel=load(declarations(virtual,["VIRTUAL_MODEL_API","isVirtualModel"]),"isVirtualModel");
  const transcript=file("ai/src/utils/transcript.ts"), settings=file("coding-agent/src/core/settings-manager.ts");
  const getCurrentTools=load(declarations(transcript,["isSystemMessage","getCurrentTools"]),"getCurrentTools");
  const applyToolModifiers=load(declarations(settings,["isToolModifier","applyToolModifiers"]),"applyToolModifiers");
  Session=methods(declTree,names,{getCurrentTools,applyToolModifiers,isVirtualModel,NestedToolCallRunner:Runner,runToolCall:loop.runToolCall,wrapRegisteredTools:wrapped,isMcpToolName,
    BUILTIN_PATH_PREFIX:"fixture/",createSyntheticSourceInfo:(p,s)=>({...s,path:p})});
}
function env(base,extra,opt={}){
  const received=[],s=new Session(),events=[];
  const runner={getAllRegisteredTools:()=>extra.map(definition=>({definition,sourceInfo:{path:"fixture"}})),
    createToolContext(id,signal){if(opt.ctxFail)throw Error("fixture context unavailable");return {id,signal};},
    emit:async e=>{events.push(e);},emitError:e=>{throw Error(e.error);}};
  Object.assign(s,{agent:{state:{tools:[],messages:[]},toolExecution:"parallel"},
    _baseToolDefinitions:new Map(base.map(x=>[x.name,x])),_extensionRunner:runner,_customTools:[],
    _pendingToolNames:new Set(),_restoredToolNames:new Set(),_toolRegistry:new Map(),_toolDefinitions:new Map(),
    _excludedTools:opt.excluded?n=>opt.excluded.includes(n):undefined,_allowedTools:opt.matched?n=>opt.matched.includes(n):undefined,
    _allowlistFiltersMcp:!!opt.filterMcp,_findLastAssistantMessage:()=>({role:"assistant",content:[]}),
    _beforeToolCall:async ({args})=>{received.push(args);return {};},_afterToolCall:async()=>undefined,
    _emit(){},_rebuildSystemPrompt(){}});
  s._refreshToolRegistry({activeToolNames:[]});
  return {s,events,received};
}
function fixture(name,token,opts={},entered=[]){
  const parameters={type:"object",required:["count"],properties:{count:{type:"integer"}}};
  const d={name,label:name,description:"fixture "+token,parameters,exposure:opts.exposure??"direct",
    prepareArguments(raw){
      if(opts.prepFail)throw Error("fixture argument preparation");
      return opts.convert?{count:raw.amount}:raw;
    },execute:async(id,args,signal,_onUpdate,ctx)=>{
      assert.equal(ctx.id,id);assert.equal(ctx.signal,signal);entered.push({id,token,args});return {content:[],details:{}};
    }};
  if(opts.describe)d.prepareLoadout=()=>({descriptions:{[name]:"updated label"}});
  return d;
}
function registryCases(){
  const data=[["builtin",1,"direct"],["builtin",2,"deferred"],["model",3,"model-only"],["silent",4,"hidden"],
    ["mcp__local__sample",5,"direct"],["tool_search",6,"direct"],["program",7,"codemode"]];
  const defs=data.map(([n,t,e])=>fixture(n,t,{exposure:e,describe:n==="model"}));
  for(const search of bools)for(const excluded of [[],["builtin"],["mcp__local__sample"]])
    for(const matched of [undefined,["model","builtin","tool_search"]])for(const filterMcp of bools){
      const selected=data.filter(([n])=>search||n!=="tool_search");
      const extra=defs.slice(1).filter(d=>search||d.name!=="tool_search");
      const {s}=env(defs.slice(0,1),extra,{matched,excluded,filterMcp});
      const old=["model","builtin"],req=["builtin","silent","mcp__local__sample","program","model","builtin","unknown"];
      s._applyToolLoadout(old);
      const before=s.getActiveToolNames();
      const active=s._applyToolLoadout(req);
      const exposures=[...new Map(selected.map(([n,,e])=>[n,e])).entries()];
      const cfg="(sampleCfg "+list(excluded)+" "+list(matched??[])+' ["mcp__local__sample"] '+!!matched+" "+filterMcp+
        " ["+exposures.map(([n,e])=>"("+L(n)+","+L(e)+")").join(",")+"])";
      const all="["+selected.map(([n,t])=>"⟨"+L(n)+","+t+","+t+"⟩").join(",")+"]";
      const reg="(registry "+cfg+" "+all+")";
      check.observe("((loadout "+cfg+" "+reg+" "+list(before)+" "+list(req)+").map Tool.name).toArray",active.map(t=>t.name));
      check.observe("((nested "+cfg+" "+list(active.map(t=>t.name))+" (values "+cfg+" "+all+")).map Tool.name).toArray",
        s._getCallableTools().map(t=>t.name));
      for(const [name] of exposures){
        const actual=s._toolRegistry.get(name);
        const defToken=actual?defs.findIndex(d=>d.parameters===actual.parameters)+1:0;
        check.observe("(("+reg+" "+L(name)+").map Tool.definition).getD 0",defToken);
      }
    }
}
async function execute(route,opt){
  const rows=[],name="probe",base=fixture(name,1,{},rows),effective=fixture(name,2,opt,rows);
  const {s}=env([base],[effective],{ctxFail:opt.ctxFail});
  s._applyToolLoadout(opt.active===false?[]:[name]);
  s.agent.state.model={api:"fixture-local"};
  s.sessionManager={buildSessionProjection:()=>({messages:[]})};
  s._installAgentRequestProjection();
  const request=await s.agent.prepareRequest({context:{tools:[],messages:[]}});
  const toolList=request.context.tools;
  assert.notEqual(toolList,s.agent.state.tools);
  assert.ok(toolList.every((t,i)=>t===s.agent.state.tools[i]));
  if(opt.afterSnapshot)s._applyToolLoadout([]);
  const signal=new AbortController();
  if(opt.initialAbort)signal.abort();
  let validated;
  const hook=async({args})=>{
    validated=args;
    if(opt.swap)s._toolRegistry.set(name,wrapped([{definition:base}],s._extensionRunner)[0]);
    if(opt.throwHook)throw Error("fixture hook did not return");
    if(opt.afterAbort)signal.abort();
    return {block:!!opt.block};
  };
  delete s._beforeToolCall;
  s._extensionRunner.hasHandlers=type=>type==="tool_call";
  s._extensionRunner.emitToolCall=async event=>{
    assert.equal(event.toolName,name);
    assert.equal(event.parentToolCallId,route==="nested"?"outer":undefined);
    return hook({args:event.input});
  };
  s._installAgentToolHooks();
  const input=opt.convert?{amount:"7"}:{count:opt.invalid?"not a number":"7"};
  const call={type:"toolCall",id:"call",name,arguments:input},assistantMessage={content:[call]};
  if(route==="nested"){
    await s._executeNestedToolCall("outer",name,input,{signal:signal.signal});
  }else if(route==="direct"){
    await loop.runToolCall(call,{tools:toolList,context:{tools:[]},assistantMessage,signal:signal.signal,beforeToolCall:s.agent.beforeToolCall});
  }else{
    await loop.executeToolCalls(request.context,assistantMessage,{toolExecution:route==="serial"?"sequential":"parallel",
      beforeToolCall:s.agent.beforeToolCall},signal.signal,async()=>{});
  }
  if(rows.length){
    assert.equal(rows[0].args,validated);
    assert.notEqual(rows[0].args,input);
    assert.deepEqual(rows[0].args,{count:7});
  }
  assert.ok(rows.length<=1);
  const cfg='(sampleCfg [] [] [] false false [("probe",'+L(opt.exposure??"direct")+')])';
  const all='[⟨"probe",1,1⟩,⟨"probe",2,2⟩]';
  const model='(loadout '+cfg+' (registry '+cfg+' '+all+') [] '+list(opt.active===false?[]:[name])+')';
  const atNested=opt.afterSnapshot?"[]":"("+model+".map Tool.name)";
  const tools=route==="nested"?'(nested '+cfg+' '+atNested+' (values '+cfg+' '+all+'))':model;
  const id=route==="nested"?"outer/1":"call";
  const gates="⟨"+[!!opt.initialAbort,true,!opt.throwHook,!!opt.afterAbort,!!opt.block,signal.signal.aborted].join(",")+"⟩";
  const term="enter ."+(route==="nested"?"direct":route)+" "+tools+' ⟨"probe",0,'+L(id)+"⟩ "+gates+
    " (probeCodec "+!opt.prepFail+" "+!opt.invalid+" 7) "+!opt.ctxFail;
  check.observe("result ("+term+") == "+j(rows.length?[rows[0].token,rows[0].id,rows[0].args.count]:null),true);
}
// Hold the real exclusive queue open, then change the session before the
// second call is admitted. Using the same parent gives deterministic call IDs.
async function queuedNested(change){
  const rows=[],hold=fixture("hold",1),base=fixture("probe",2,{},rows);
  const entered=Promise.withResolvers(),release=Promise.withResolvers();
  hold.execute=async()=>{entered.resolve();await release.promise;return {content:[],details:{}};};
  const {s,events}=env([hold,base],[]);
  s.agent.toolExecution="sequential";
  s._applyToolLoadout(["hold","probe"]);
  const first=s._executeNestedToolCall("parent","hold",{count:1},{});
  await entered.promise;
  const second=s._executeNestedToolCall("parent","probe",{count:7},{});
  await new Promise(resolve=>setImmediate(resolve));
  assert.ok(events.some(e=>e.type==="tool_execution_start"&&e.toolCallId==="parent/2"));
  assert.equal(rows.length,0);
  const active=change==="deactivate"?["hold"]:["hold","probe"];
  const registrations=['⟨"hold",1,1⟩','⟨"probe",2,2⟩'];
  if(change==="replace"){
    const replacement=fixture("probe",3,{},rows);
    s._customTools=[replacement];s._refreshToolRegistry({activeToolNames:active});
    registrations.push('⟨"probe",3,3⟩');
  }else{s._applyToolLoadout(active);}
  release.resolve();
  await Promise.all([first,second]);
  const cfg="(sampleCfg [] [] [] false false [])";
  const tools="(nested "+cfg+" "+list(active)+" (values "+cfg+" ["+registrations.join(",")+"]))";
  const term='enter .direct '+tools+' ⟨"probe",0,"parent/2"⟩ ⟨false,true,true,false,false,false⟩ (probeCodec true true 7) true';
  assert.ok(rows.length<=1);
  check.observe("result ("+term+") == "+j(rows.length?[rows[0].token,rows[0].id,rows[0].args.count]:null),true);
}

// Pause at both sides of the host's fresh lookup. All three probe definitions
// are harmless, with distinct preparation and body tokens.
async function queuedBinding(change, policy) {
  const rows=[],prepared=[],scope="queued-parent";
  function probe(token) {
    const def=fixture("probe",token,{},rows);
    def.executionMode="sequential";
    def.prepareArguments=()=>{ prepared.push(token); return {count:token}; };
    return def;
  }
  const hold=fixture("hold",0),held=Promise.withResolvers(),release=Promise.withResolvers();
  hold.executionMode="sequential";
  hold.execute=async()=>{held.resolve();await release.promise;return {content:[],details:{}};};
  const extra=[],{s,events}=env([hold,probe(1)],extra);
  const active=["hold","probe"];
  s.setActiveToolsByName(active);
  const first=s._executeNestedToolCall(scope,"hold",{count:0},{});
  await held.promise;
  const queueRead=Promise.withResolvers(),hookEntered=Promise.withResolvers(),resume=Promise.withResolvers();
  const read=s._getCallableTools.bind(s);
  s._getCallableTools=()=>{const result=read();queueRead.resolve();return result;};
  const signal=new AbortController();
  delete s._beforeToolCall;
  s._extensionRunner.hasHandlers=type=>type==="tool_call";
  s._extensionRunner.emitToolCall=async event=>{
    if (event.toolCallId!==scope+"/2") return {};
    assert.equal(event.parentToolCallId,scope);
    hookEntered.resolve(event.input);
    await resume.promise;
    return {block:policy==="block"};
  };
  const queued=s._executeNestedToolCall(scope,"probe",{count:0},{signal:signal.signal});
  await queueRead.promise;
  assert.deepEqual(prepared,[]);
  extra.push(probe(2));
  s._refreshToolRegistry({activeToolNames:active});
  release.resolve();
  const validated=await hookEntered.promise;
  assert.deepEqual(prepared,[2]);
  assert.deepEqual(rows,[]);
  if(change==="replace"){
    extra.splice(0,1,probe(3));
    s._refreshToolRegistry({activeToolNames:active});
  }else{
    s.setActiveToolsByName(["hold"]);
  }
  if(policy==="abort") signal.abort();
  resume.resolve();
  const [,result]=await Promise.all([first,queued]);
  assert.equal(result.isError,policy!=="allow");
  if(!result.isError) assert.equal(rows[0].args,validated);
  const fresh=await s._executeNestedToolCall(scope,"probe",{count:0},{});
  assert.equal(fresh.isError,change==="remove");
  assert.deepEqual(prepared,change==="replace"?[2,3]:[2]);
  const cfg="(sampleCfg [] [] [] false false [])";
  function observe(id,token,enabled,aborted,blocked){
    const matches=rows.filter(row=>row.id===id);
    assert.ok(matches.length<=1);
    const event=events.filter(e=>e.toolCallId===id);
    assert.deepEqual(event.map(e=>[e.type,e.parentToolCallId]),[
      ["tool_execution_start",scope],["tool_execution_end",scope]]);
    assert.equal(event[1].isError,matches.length===0);
    const tools="(nested "+cfg+" "+list(enabled?active:["hold"])+" (values "+cfg+
      ' [⟨"probe",'+token+","+token+"⟩]))";
    const term="enter .direct "+tools+' ⟨"probe",0,'+L(id)+"⟩ ⟨false,true,true,"+
      aborted+","+blocked+",false⟩ (probeCodec true true "+token+") true";
    const row=matches[0];
    check.observe("result ("+term+") == "+j(row?[row.token,row.id,row.args.count]:null),true);
  }
  observe(scope+"/2",2,true,policy==="abort",policy==="block");
  observe(scope+"/3",change==="replace"?3:2,change==="replace",false,false);
}

async function lateAbort(){
  const rows=[],probe=fixture("probe",1,{},rows),ctl=new AbortController();
  const {s}=env([probe],[]);
  const tools=s._applyToolLoadout(["probe"]);
  const calls=["first","second"].map(id=>({type:"toolCall",id,name:"probe",arguments:{count:7}}));
  const seen=[];
  const beforeToolCall=async({toolCall})=>{
    seen.push(toolCall.id);
    if(toolCall.id==="second")ctl.abort();
  };
  await loop.executeToolCalls({tools},{content:calls},{toolExecution:"parallel",beforeToolCall},ctl.signal,async()=>{});
  assert.deepEqual(seen,["first","second"]);
  for(const [i,c] of calls.entries()){
    const g="⟨false,true,true,"+(i===1)+",false,true⟩";
    check.observe('(enter .parallel [⟨"probe",1,1⟩] ⟨"probe",0,'+L(c.id)+"⟩ "+g+" (probeCodec true true 7) true).isSome",
      rows.some(row=>row.id===c.id));
  }
}
async function main(){
  await loadRuntime();registryCases();
  await require("./pi-restore-tools-compare.cjs")({compiler,pi,out,loop,env,fixture});
  for(const change of ["keep","replace","deactivate"])await queuedNested(change);
  for(const change of ["replace","remove"])for(const policy of ["allow","block","abort"])await queuedBinding(change,policy);
  await lateAbort();
  for(const r of ["serial","parallel","direct","nested"])for(const opt of [{},{afterSnapshot:true},{swap:true},{describe:true,swap:true},{ctxFail:true},
    {convert:true},{invalid:true},{initialAbort:true},{afterAbort:true},{block:true},{throwHook:true},{prepFail:true},{active:false},
    {exposure:"deferred",active:false},{exposure:"codemode",active:false},{exposure:"model-only"},{exposure:"hidden"}])
    await execute(r,opt);
  await require("./pi-stock-write-compare.cjs")({compiler,pi,out,file,load,declarations,loop,env});
  await require("./pi-stock-read-compare.cjs")({compiler,pi,out,file,load,declarations,loop,env});
  await require("./pi-batch-compare.cjs")({file,load,declarations,observeBatch,out});
  console.log("Pi registry and definition-entry observations:",check.write());
}
const timeout=setTimeout(()=>{console.error("Pi invocation fixture did not settle");process.exit(1);},30000);
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>clearTimeout(timeout));
