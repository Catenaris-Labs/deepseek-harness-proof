// Execute the original public service, stock provider constructors, batch
// scheduler and policy pipeline with counting tool bodies and an in-memory host.
const assert=require("node:assert/strict");
const [compiler,root,out]=process.argv.slice(2);
const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,root);
const {oracle,literal}=require("./oracle.cjs");
const {execute}=require("./waterfall-fixture.cjs")(compiler,root);
const {Slot}=require("./native-approval-fixture.cjs")(compiler,root);
const audit=require("./executor-sites.cjs")(ts,root);
const core=file("core/tools/src/executor.ts");
class Invalid extends Error { constructor(msg,code){ super(msg);this.code=code; } }
class Unavailable extends Error {}
const duplicate=load(declarations(core,["duplicateToolCallError"]),"duplicateToolCallError",{LlmError:Invalid});
let selections=0,selectedCalls=[],bodies=[],decisions=[],hold,release;
const parents=new Map();
const chain=load(declarations(file("core/scope/src/index.ts"),["scopeChainOf"]),"scopeChainOf",{scopeParents:parents});
const Registry=methods(file("core/tools/src/index.ts"),["setExecutor","selectExecutor","execute"],{
  duplicateToolCallError:duplicate,ToolExecutorUnavailableError:Unavailable,scopeOf:ctx=>ctx.scope,
  scopeChainOf:key=>{selections++;return chain(key);},
});
function pipeline(ctx,source) {
  const slot=new Slot();
  slot.cancellationStates=new WeakMap();slot.deferredContexts=new WeakMap();
  slot.executionMode=()=>({kind:"parallel"});
  slot.createExecution=exec=>{
    slot.cancellationStates.set(exec,{callerSignal:exec.signal,bodyInvoked:false});
    slot.deferredContexts.set(exec,[]);
    return source?.reject?.(exec.name,exec.parent!==undefined) ?
      {kind:"final-result",exec,result:{content:[],isError:true}} : {kind:"ready",exec};
  };
  slot.tools={checkGuards:exec=>decisions[exec.arguments.i]==="guard"?{reason:"guard"}:undefined};
  slot.ctx={get:()=>({request:async({callId})=>callId==="denyOnce"?"rejected":"allowed-once"}),
    waterfall:async(_carrier,event,exec,next)=>{
      if(event==="tools/execute")return next();
      assert.equal(event,"tools/pre-execute");
      if(hold)await hold;
      const d=decisions[exec.arguments.i];
      return {kind:d==="guard"?"allow":d,reason:"fixture"};
    }};
  slot.resolveExecution=()=>({execute:async(args,exec)=>{
    bodies.push([args.i,exec.name,exec.callId]);return {content:[]};
  }});
  slot.createSuccessResult=(_exec,_tool,v)=>v;
  slot.normalizeDispatchResult=(_exec,v)=>v;
  slot.materializeFinalResult=v=>v;
  slot.complete=async(_e,s)=>s.result;
  return slot;
}
function provider(kind,id,ctx) {
  const name=kind==="native"?"NativeToolExecutor":"PtcExecutor";
  const src=file("core/tool-executor-"+kind+"/src/index.ts");
  const klass=load(only(src,n=>ts.isClassDeclaration(n)&&n.name?.text===name).getText(),name,{ToolExecutionPipeline:pipeline,Config:v=>v,PtcCalls:class{},
    PTC_ONLY_INSTRUCTION:"",RUN_CODE_NAME:"run_code",ToolNotFoundError:Error,
    executeToolBatch:(input,pipe,limit)=>{selectedCalls.push({id,input});return execute(input,pipe,limit);}});
  return new klass(ctx);
}
const defs=["open ExecutorEntry","private def ids (p : Option Instance) := (p.map Instance.id).toList.toArray",
  'private def q (agent : Bool) (reply : String) : Approval.Question := ⟨true,agent,"ask",false,false,false,reply⟩',
  'private def stages (guarded : Bool) : Approval.Stages := ⟨true,false,guarded,false,false,false,true,false,true⟩'];
const checks=oracle(out,"ExecutorEntryObservations","ScopeLineage",defs);
(async()=>{
  const reg=new Registry();reg.scoped=new WeakMap();
  const agents=[undefined,...Array.from({length:4},(_,i)=>({number:i+1}))];
  parents.set(agents[2],agents[1]);parents.set(agents[3],agents[2]);
  const ctx=reg.ctx={scope:undefined,systemPrompt:{getSectionOrder:()=>0,section:()=>()=>{}},
    effect(gen){const values=[...gen()];return ()=>values.toReversed().forEach(f=>f());}};
  const disposers=new Map();let state="empty",time=0;
  const history=[
    ["install",0,"native"],["install",1,"ptc"],["install",1,"native"],["install",3,"native"],
    ["dispose",1,1],["install",1,"ptc"],["dispose",1,1],["dispose",3,3],
    ["install",3,"native"],["dispose",0,0],["install",0,"native"],["dispose",0,0],
  ];
  function change([op,k,value]){
    ctx.scope=agents[k];
    const scope=k?"(some "+k+")":"none";
    let edit;
    if(op==="install"){
      const p=provider(value,time,ctx);
      try{disposers.set(time,reg.setExecutor(p));}catch(e){assert.match(e.message,/Only one tool executor/);}
      edit="(.install "+scope+" ⟨."+value+","+time+"⟩)";
    } else {disposers.get(value)();edit="(.dispose "+scope+" "+value+")";}
    const next="reg"+time;
    defs.push("private def "+next+" := step "+state+" "+time+" "+edit);
    state=next;time++;
  }
  const batchCases=[[],[["x","tool","allow"]],[["x","tool","allow"],["x","run_code","allow"]],
    [["denyOnce","run_code","ask"],["yes","run_code","ask"]],[["x","run_code","deny"],["y","run_code","guard"]],
    [["a","tool","allow"],["b","run_code","allow"]]];
  async function trial(k,calls){
    selections=0;selectedCalls=[];bodies=[];decisions=calls.map(x=>x[2]);
    const agent=agents[k], signal=new AbortController().signal;
    const input={agent,signal,calls:calls.map(([id,name],i)=>({id,name,arguments:JSON.stringify({i})}))};
    const idsList="["+calls.map(x=>literal(x[0])).join(",")+"]",cs="["+calls.map(([id,name])=>"⟨"+literal(id)+","+literal(name)+"⟩").join(",")+"]";
    const path="["+chain(agent).map(x=>x.number).join(",")+"]";
    const error=duplicate(input.calls);
    checks.observe("(duplicate "+idsList+").toList.toArray",error?[error.message.split(": ").at(-1)]:[]);
    try {await reg.execute(input);}catch(e){if(!(e instanceof Unavailable || e instanceof Invalid))throw e;}
    assert.equal(selections,error?0:1);
    checks.observe("ids (entry "+state+" "+path+" "+cs+")",selectedCalls.map(x=>x.id));
    for(const x of selectedCalls)assert.equal(x.input,input);
    for(const [i,[id,name,decision]] of calls.entries()){
      const reached=bodies.filter(b=>b[0]===i);
      for(const b of reached)assert.deepEqual(b,[i,name,id]);
      const args=[state,path,cs,i,literal(decision==="guard"?"allow":decision),'(q '+(agent!==undefined)+' '+literal(id==="denyOnce"?"rejected":"allowed-once")+')','(stages '+(decision==="guard")+')'];
      checks.observe("ids (rootBody "+args.join(" ")+")",reached.map(()=>selectedCalls[0].id));
    }
  }
  for(const event of history){change(event);for(const k of [0,2,3,4])for(const calls of batchCases)await trial(k,calls);}
  // A selected executor keeps the original input while an awaited policy
  // callback allows its registration to be replaced.
  const oldState=state;
  hold=new Promise(r=>{release=r;});bodies=[];selectedCalls=[];decisions=["allow"];
  const input={signal:new AbortController().signal,calls:[{id:"held",name:"tool",arguments:'{"i":0}'}]};
  const pending=reg.execute(input);
  assert.equal(selectedCalls.length,1);
  change(["dispose",0,10]);change(["install",0,"ptc"]);release();await pending;hold=undefined;
  checks.observe('ids (entry '+oldState+' [] [⟨"held","tool"⟩])',selectedCalls.map(x=>x.id));
  assert.deepEqual(bodies,[[0,"tool","held"]]);
  await trial(0,[["held","tool","allow"]]);
  const start=only(file("core/tool-executor-ptc/src/ptc.ts"),n=>ts.isMethodDeclaration(n)&&n.name.getText()==="start");
  const driver=load("function job(executor,exec,input,subCallId,name,normalized){let parked;return {"+
    start.getText()+",getKind(){return parked?.kind;}}}","job");
  for(const d of ["allow","deny","guard","ask"])for(const id of ["ok","denyOnce"]) {
    decisions=[d];bodies=[];
    const exec={callId:"outer",rootCallId:"outer",agent:{session:{append(){}}}};
    const child={callId:id,name:"nested",parent:"parent-token",signal:new AbortController().signal,
      agent:exec.agent,arguments:{i:0}};
    const job=driver(pipeline(ctx),exec,child,id,child.name,{logged:child.arguments});
    await job.start();await job.flight;
    assert.ok(job.getKind());
    checks.observe("nestedBody "+literal(d==="guard"?"allow":d)+" (q true "+literal(id==="denyOnce"?"rejected":"allowed-once")+
      ") (stages "+(d==="guard")+")",bodies.length===1);
  }
  await require("./delegated-executor-compare.cjs")(compiler,root,defs,checks,provider,async(reg,input,gate,Unavailable)=>{
    selectedCalls=[];bodies=[];decisions=[gate];
    try{await reg.execute(input);}catch(e){if(!(e instanceof Unavailable))throw e;}
    const selected=selectedCalls.map(x=>{assert.equal(x.input,input);return x.id;});
    assert.ok(selected.length<=1);
    const body=bodies.map(([i,name,id])=>{
      assert.deepEqual([i,name,id],[0,input.calls[0].name,input.calls[0].id]);
      assert.equal(selected.length,1);
      return selected[0];
    });
    return {selected,body};
  });
  console.log("Executor entry:",audit,"named boundary sites;",checks.write(),"source observations");
})().catch(e=>{console.error(e);process.exitCode=1;});
