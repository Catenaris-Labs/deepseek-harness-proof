const assert=require("node:assert/strict");
const [compiler,root,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,root);
const {ts,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
const {literal:L,oracle}=require("./oracle.cjs");
const {Remote,remoteMethods,RemoteError,z,Gateway:Base,gatewayFns,TypertGatewayError}=require("./gateway-runtime-fixture.cjs")(compiler,root);
const {Policy}=require("./gateway-fixture.cjs")(compiler,root);
const {peer}=require("./event-source-fixture.cjs")(compiler,root);
const sub=n=>file("subagent/subagent/src/"+n+".ts");
const get=(t,ns,env={})=>load(declarations(t,ns),"({"+ns.join(",")+"})",env);
class SubagentError extends Error {constructor(message,code){super(message);this.code=code;}}
class ToolContextUnavailableError extends Error {}
const {activationAgent}=get(sub("activation"),["activationAgent"]);
const descriptor = get(sub("descriptor"),["SUBAGENT_DESCRIPTOR_VERSION","DESCRIPTOR_BASE_KEYS","ONE_SHOT_DESCRIPTOR_KEYS","CONTINUABLE_DESCRIPTOR_KEYS","TOOL_FILTER_KEYS","isRecord","assertKnownKeys","optionalString","optionalStringArray","parseToolFilter","parseSubagentDescriptor","foldSubagentDescriptor"]);
const Manager=methods(sub("manager"),["rootOf","interrupt","ancestryForChild","resolveCreationAncestry","restoreTarget","observeContinuation"],{...descriptor,activationAgent,SubagentError,
  ...get(sub("names"),["joinAgentPath"])});
const StockSession=methods(file("core/session/src/index.ts"),["isOwnSeq"]);
const names=get(sub("names"),["ROOT_AGENT_NAME","NAME_PATTERN","isAgentName"]);
const listing=get(sub("list-children"),["listChildren","resolveAgentPath"],{...names,SubagentError});
const control=get(sub("control"),["SESSION_ID_SCHEMA","CONTROL_ID_SCHEMAS","validateControlRequest"],{z,RemoteError});
const classCode=["interrupt","resolveName","rootOf","requireManager","interruptByUser"].map(n=>decl(sub("index"),n).getText()).join("\n");
const js=ts.transpileModule("class Runtime {"+classCode+"}",{compilerOptions:{target:ts.ScriptTarget.ES2022,experimentalDecorators:false}}).outputText;
const runtimeBindings={Remote,RemoteError,SubagentError,...names,...listing,...control,brandString:x=>x};
const Runtime=Function(...Object.keys(runtimeBindings),js+"\nreturn Runtime")(...Object.values(runtimeBindings));
const {apply}=get(file("subagent/tool-subagent-control/src/index.ts"),["apply"],{defineTool:x=>x,registerListAgents:()=>({}),registerWaitAgent(){},ToolContextUnavailableError});
const gw=file("api/gateway/src/index.ts");
const access=get(file("api/gateway/src/access.ts"),["GLOBAL","read","collect","lookupResources","defaultFieldId","callResources"]);
const Gateway=methods(gw,["invoke","prepareInvocation","resourceReaders","resolveParameter"],
  {...gatewayFns,...access,...get(gw,["EMPTY_ASYNC_ITERABLE","SRC_JSON_CODEC"]),remoteMethods,TypertGatewayError,RemoteError,remoteErrorOf:()=>undefined,NEVER_ABORTED_SIGNAL:new AbortController().signal});
Object.setPrototypeOf(Gateway.prototype,Base.prototype);
const definitions=[`open Interrupt
private def view : Outcome → Array String
  | none => #["denied"] | some none => #["accepted"]
  | some (some (.cancel a reason keep)) => #["cancel",a.id,toString a.epoch,reason,toString keep]
  | some (some (.abortDispose c reason)) => #["abort",toString c,reason,"dispose"]
private def scan (grant : Bool) : Remote.Snapshot := fun _ _ => some
  [⟨"session",if grant then "id:C" else "id:other",#["subagents/interruptByUser"],false,false,"allow"⟩]
private def restoredIds (r : Option Activation) := (r.map (fun a => a.ancestors.toArray)).toList.toArray
private def resumed (s : State) (caller target : Agent) (r : Option Activation) : Outcome := do
  let activation ← r
  ancestor {s with resident := fun id => if id = target.id then some activation else s.resident id} caller target.id
private def agentId (a : Option Agent) := (a.map (fun v => #[v.id,toString v.epoch])).getD #[]
private def lineage (a : Option (Agent × List String)) := (a.map (fun p => p.2.toArray)).toList.toArray`];
const check=oracle(out,"InterruptObservations","Interrupt",definitions);
const opt=(v,f)=>v==null?"none":"(some "+f(v)+")";
const agent=a=>"⟨"+L(a.id)+","+a.epoch+"⟩";
const ids=xs=>"["+xs.map(L).join(",")+"]";
const literalMap=(map,value)=>"(fun key => "+[...map].map(([k,v])=>"if key = "+L(k)+" then some "+value(v)+" else ").join("")+"none)";
const catalog0=new Map([["R",[{id:"B",name:"branch",mode:"continuable"},{id:"C",name:"child",mode:"continuable"},
  {id:"X",name:"remote",mode:"external"}]],["B",[{id:"C",name:"child",mode:"one-shot"}]]]);
const catTerm=table=>"(fun _ => "+literalMap(table,xs=>"["+xs.map(e=>"⟨"+L(e.id)+","+opt(e.name,L)+","+L(e.mode)+"⟩").join(",")+"]")+")";
function context(o={}) {
  const effects=[];
  function member(id,epoch,origin,identity) {
    return {id,epoch,session:Object.assign(new StockSession(),{header:{origin},identity,inheritedEventCount:2,seq:6}),
      cancel(reason,opts){effects.push("cancel",id,String(epoch),reason.kind,String(opts.keepInbox));}};
  }
  const rootAgent=member("R",1,"root",undefined), branch=member("B",2,"subagent",2),child=member("C",3,"subagent",2);
  const replacement=member("B",4,"subagent",2),newRoot=member("R",5,"root",undefined);
  const caller=o.rootCaller?rootAgent:branch;
  if(o.origin!==undefined)caller.session.header.origin=o.origin;
  if("identity" in o)caller.session.identity=o.identity;
  const live=new Map([["R",rootAgent],["B",branch],["C",child]]);
  const local=(a,ancestors)=>({kind:"local",handle:{agent:a},ancestors,root:rootAgent});
  const resident=new Map([["B",local(branch,["R"])],["C",local(child,["R","B"])]]);
  const ext={kind:"external",controller:{abort(r){effects.push("abort","8",r.kind);}},root:rootAgent,ancestors:["R","B"]};
  resident.set("X",ext);
  if(o.missingCallerActivation)resident.delete(caller.id);
  const mgr=new Manager();
  mgr.ctx={agents:live};mgr.host={identityOf:s=>s.identity===undefined?undefined:{seq:s.identity}};
  mgr.resident=resident;mgr.dispose=async a=>{assert.equal(a,ext);effects.push("dispose");};
  const rt=new Runtime();rt.manager=mgr;
  const table=o.catalog??catalog0;
  rt.ctx={get:()=>({async observeSession(id){
    if(!table.has(id))throw new SubagentError("unavailable","READ");
    return {projections:{values:{subagentCatalog:table.get(id)}},[Symbol.dispose](){}};
  }})};
  const stateTerm=()=>{
    const activation=a=>"⟨"+(a.kind==="local"?".localAgent "+agent(a.handle.agent):".external 8")+","+agent(a.root)+","+ids(a.ancestors)+","+(a.closing!==undefined)+"⟩";
    const session=s=>"⟨"+L(s.header.origin)+","+opt(s.identity,String)+","+s.inheritedEventCount+","+s.seq+"⟩";
    const byAgent="(fun a => "+[...live.values()].map(a=>"if a = "+agent(a)+" then "+session(a.session)+" else ").join("")+session(caller.session)+")";
    return "(⟨"+literalMap(live,agent)+","+literalMap(resident,activation)+","+byAgent+"⟩ : State)";
  };
  function change(){
    if(o.staleCaller)live.set(caller.id,caller===branch?replacement:newRoot);
    if(o.newRoot)live.set("R",newRoot);
    if(o.wrongRoot)resident.get("C").root=newRoot;
    if(o.sibling)resident.get("C").ancestors=["R"];
    if(o.closing)resident.get("C").closing=Promise.resolve();
    if(o.absent)resident.delete("C");
    if(o.noManager)rt.manager=undefined;
  }
  return {rt,mgr,caller,table,live,resident,rootAgent,child,effects,stateTerm,change};
}
let seq=0;
function define(kind,term){const id="fixture"+(++seq);definitions.push("private def "+id+" : "+kind+" := "+term);return id;}
async function toolCase(o,name) {
  const f=context(o),before=define("State",f.stateTerm()),cat=define("Catalog",catTerm(f.table));
  let resolved;
  try {resolved=await f.rt.resolveName(f.caller,name,new AbortController().signal);}
  catch(e){if(!(e instanceof SubagentError))throw e;}
  check.observe("(resolveName "+before+" "+agent(f.caller)+" "+cat+" "+L(name)+").toList.toArray",resolved===undefined?[]:[resolved]);
  const registered=new Map();
  apply({tools:{register(t){registered.set(t.name,t);}},systemPrompt:{getContextOrder(){},context(){}},subagents:{
    async resolveName(...args){const id=await f.rt.resolveName(...args);f.change();return id;},
    interrupt:(...args)=>f.rt.interrupt(...args)
  }});
  const a=o.noCaller?undefined:f.caller;
  let accepted;
  try {accepted=(await registered.get("interrupt_agent").execute({agent:name},{agent:a,signal:new AbortController().signal})).accepted;}
  catch(e){if(!(e instanceof SubagentError||e instanceof ToolContextUnavailableError))throw e;}
  if(!accepted)assert.deepEqual(f.effects,[]);
  const after=f.rt.manager?"(some "+define("State",f.stateTerm())+")":"none";
  check.observe("view (tool "+opt(a,agent)+" "+before+" "+after+" "+cat+" "+L(name)+")",accepted?(f.effects.length?f.effects:["accepted"]):["denied"]);
}
async function roots(){
  for(const o of [{},{missingCallerActivation:true,origin:"root",identity:1},{missingCallerActivation:true,origin:"root",identity:2},
    {missingCallerActivation:true,origin:"root",identity:6},{missingCallerActivation:true},{staleCaller:true},{newRoot:true},{rootCaller:true}]){
    const f=context(o);f.change();const state=define("State",f.stateTerm());
    let root,anc;try{root=f.mgr.rootOf(f.caller);anc=f.mgr.ancestryForChild(f.caller).ancestors;}
    catch(e){if(!(e instanceof SubagentError))throw e;}
    check.observe("agentId (rootOf "+state+" "+agent(f.caller)+")",root?[root.id,String(root.epoch)]:[]);
    check.observe("lineage (freshLineage "+state+" "+agent(f.caller)+")",anc?[anc]:[]);
  }
}
async function webCase(owner,policy,match,o,id) {
  const f=context(o);f.change();const rt=f.rt,g=new Gateway(),p=new Policy();
  p.policies=new Map(policy?[["member",{policy:{bindings:()=>[{resource:{kind:"session",id:match?"C":"other"},role:{actions:["subagents/interruptByUser"]}}]}}]]:[]);
  p.report=()=>{};
  rt.typertRemote={namespace:"subagents",serviceKey:"subagents",service:rt};
  const getService=()=>rt;
  g.ctx={get:getService,reflect:{props:{subagents:{type:"service"}}},extend:()=>({get:getService}),remoteAccess:p,
    typert:{local:{get:()=>undefined,hasSeen:()=>false},resources:{entries:()=>[]},lookups:{definitions:()=>[],get:()=>undefined}}};
  let accepted;
  try{accepted=(await g.invoke({namespace:"subagents",method:"interruptByUser",args:{childSessionId:id},peer:peer(owner?"owner":"member"),
    signal:new AbortController().signal})).accepted;}
  catch(e){if(!(e instanceof RemoteError || e instanceof TypertGatewayError))throw e;}
  if(!accepted)assert.deepEqual(f.effects,[]);
  const manager=rt.manager?"(some "+define("State",f.stateTerm())+")":"none";
  check.observe("view (web "+owner+" "+policy+" (scan "+match+") "+manager+" "+L(id)+")",accepted?(f.effects.length?f.effects:["accepted"]):["denied"]);
}
// Exercise the stock cold-restore path through selection of the root and
// ancestors. Materialization creates only an in-memory activation in this fixture.
async function restoreCases() {
  const record=(id,parent,seq,catalog)=>({id,parent,seq,catalog,inherited:2});
  const observation=o=>"⟨"+[L(o.id),opt(o.parent,L),opt(o.seq,String),o.inherited,ids(o.catalog)].join(",")+"⟩";
  for(const variant of ["chain","direct","long","self","cycle","missing","uncatalogued","inherited","no-identity","no-parent","other-root"]){
    const f=context(),signal=new AbortController().signal;
    const c=record("C","B",2,[]),b=record("B","R",3,["C"]),r=record("R",undefined,undefined,["B"]);
    const table=new Map([["C",c],["B",b],["R",r]]);
    switch(variant){
      case "direct": c.parent="R";r.catalog=["C"];break;
      case "long": b.parent="A";table.set("A",record("A","R",2,["B"]));r.catalog=["A"];break;
      case "self": c.parent="C";break;
      case "cycle": b.parent="C";break;
      case "missing": table.delete("B");break;
      case "uncatalogued": r.catalog=[];break;
      case "inherited": b.seq=1;break;
      case "no-identity": c.seq=undefined;break;
      case "no-parent": b.parent=undefined;break;
      case "other-root": b.parent="Z";table.set("Z",record("Z",undefined,undefined,["B"]));break;
    }
    let opened=0,closed=0;
    f.mgr.requireSessionQuery=()=>({observeSession(id){
      const o=table.get(id);
      if(!o)throw Error("unavailable");
      opened++;
      return {header:{id:o.id,parentSession:o.parent},inheritedEventCount:o.inherited,
        projections:{values:{subagent:o.seq===undefined?undefined:{seq:o.seq},subagentCatalog:o.catalog.map(id=>({id}))}},
        events:[{type:"inherited"},{type:"inherited"},{type:"subagent/descriptor",data:{version:3,mode:"continuable",provider:"fixture",label:"child"}}],
        [Symbol.dispose](){closed++;}};
    }});
    f.mgr.trackStartup=(root,signal,start)=>start(signal);
    f.mgr.assertAdmitting=root=>assert.equal(root,f.rootAgent);
    f.mgr.materialize=async inputs=>{
      assert.equal(inputs.root,f.rootAgent);assert.equal(inputs.childId,c.id);
      return {kind:"local",handle:{agent:f.child},root:inputs.root,ancestors:inputs.ancestors};
    };
    f.resident.delete("C");
    const before=define("State",f.stateTerm()),read=define("Read",literalMap(table,observation));
    const restored=define("Option Activation","restored "+agent(f.rootAgent)+" (.localAgent "+agent(f.child)+") "+observation(c)+" (List.replicate "+(table.size+1)+" "+read+")");
    let active,accepted=false;
    try{
      active=await f.mgr.restoreTarget(f.rootAgent,c.id,signal);
      f.resident.set(c.id,active);
      f.mgr.interrupt(c.id,{kind:"ancestor",agent:f.caller});
      accepted=true;
    }catch(e){if(!(e instanceof SubagentError))throw e;}
    assert.equal(closed,opened);
    check.observe("restoredIds "+restored,active?[active.ancestors]:[]);
    check.observe("view (resumed "+before+" "+agent(f.caller)+" "+agent(f.child)+" "+restored+")",accepted?f.effects:["denied"]);
  }
}
async function main(){
  const profiles=require("node:fs").readFileSync(require("node:path").join(out,"interrupt-profiles.json"),"utf8");
  for(const [id,config] of Object.entries(JSON.parse(profiles))){
    const registered=new Set();
    apply({tools:{register(t){registered.add(t.name);}},systemPrompt:{getContextOrder(){},context(){}}},config);
    check.observe("ciRegistered (ciStockDisabled "+L(id)+")",registered.has("interrupt_agent"));
  }
  await roots();
  await restoreCases();
  for(const name of ["child","branch/child","remote","remote/no","lead","C","missing","branch","/","a".repeat(33),"😀"])
    await toolCase({},name);
  for(const o of [{noCaller:true},{staleCaller:true},{newRoot:true},{sibling:true},{wrongRoot:true},{closing:true},{absent:true},{noManager:true},{rootCaller:true},{catalog:new Map()}])
    await toolCase(o,"child");
  for(const owner of [false,true]) for(const policy of [false,true]) for(const grant of [false,true])
    for(const [o,id] of [[{},"C"],[{},"X"],[{},"other"],[{},""],[{absent:true},"C"],[{closing:true},"C"],[{noManager:true},"C"]])
      await webCase(owner,policy,grant,o,id);
  console.log("Subagent interruption: "+check.write()+" source observations");
}
module.exports={context,agent,catTerm,apply,Runtime,SubagentError,ToolContextUnavailableError};
if(require.main===module)main().catch(e=>{console.error(e);process.exitCode=1;});
