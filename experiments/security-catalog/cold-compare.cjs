// In-memory ordinary resume. Exercise resumeObserved, write-open/read/append,
// interruptedTurnClosers and the Session constructor's resume marker decision.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {literal,oracle}=require("./oracle.cjs");
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const registry=require("./registry-fixture.cjs")(compiler,dsh);
const defs=['open ColdRestore Lean','private def emptyRegistry : SessionRegistry.Registry := ⟨fun _ => none,fun _ => none⟩','private def json (s : String) := (Json.parse s).toOption.getD .null'];
const check=oracle(out,"ColdObservations","SessionRegistry",defs);
const apiSource=file("api/session-controller/src/agent.ts"),loops=file("core/agent-loop/src/index.ts");
const repair=file("core/session/src/repair.ts");
const int=n=>{if(!Number.isSafeInteger(n)||n<0)throw Error("invalid sequence");return n;};
const fetch=(tree,names,b={})=>load(declarations(tree,names),"({"+names.join(",")+"})",b);
const move=fetch(file("core/session/src/types.ts"),["queuedMoveSource"]).queuedMoveSource;
const recoverClass=repair.statements.find(n=>n.name?.text==="ToolCallRecovery").getText();
const recovery=load(declarations(repair,["CLOSER_TEXT","TOOL_OUTCOME_UNKNOWN","TOOL_NOT_STARTED","openTurnClosers",
  "interruptedInboxRestores","interruptedTurnClosers"])+recoverClass,"interruptedTurnClosers",
  {SessionSeq:int,brandString:x=>x,deepFreeze:x=>x,queuedMoveSource:move});
class Missing extends Error {}
const {hasApiSessionSubagentOwner}=fetch(apiSource,["hasApiSessionSubagentOwner"]);
const Api=methods(apiSource,["resumeObserved","presetForObservation"],{
  hasApiSessionSubagentOwner,ApiSessionNotFound:Missing,ApiSessionSubagentOwnership:Missing
});
const Loop=methods(loops,["resumeWith","appendUnstoredSuffix"],{SessionLogOffset:int,
  raceAbortCall:fn=>fn(),interruptedTurnClosers:recovery,SessionPreparation:{
    create:s=>({session:s,[Symbol.dispose](){}})}});
const {Session,version}=require("./journal-session.cjs")(compiler,dsh,()=>999);
const record=(...xs)=>xs.map(([type,data,op],seq)=>({type,data,seq,time:100+seq,...(op?{surfaceOp:op}:{})}));
const sp=(target,start,inserted,removedCount=0,outcome)=>["agent/inbox/spliced",{target,start,inserted,removedCount,...(outcome?{outcome}:{})}];
const m=(id)=>({id,role:"user",source:{kind:"user"},content:[{type:"text",text:id}]});
const logs=[
  record(),record(["session/end-seed",{}]),record(["turn/start",{turn:2}],["turn/end",{turn:2}]),
  record(["turn/start",{turn:2}],["step/start",{step:1}],["assistant/message",{turn:2,step:1,stream:[],message:{id:"assistant-1",role:"assistant",source:{kind:"model",provider:"fixture",model:"fixture"},content:["q","a"].map(id=>({type:"tool-call",id,name:"read",arguments:"{}"}))}},"append"],
    ["tool/call",{turn:2,step:1,callId:"a",name:"read",arguments:"{}"}],["approval/asked",{toolName:"read",id:"b"}],["approval/asked",{toolName:"read",id:"a"}],["approval/decided",{id:"a",outcome:"allowed-once"}],["approval/asked",{toolName:"read",id:"b"}]),
  record(["turn/start",{turn:1}],sp("next-turn",0,[m("one"),m("two")]),["agent/inbox/moved",{from:0,to:0,message:m("one")}],
    sp("next-step",0,[],1),sp("next-turn",0,[],1)),
  record(["turn/start",{turn:2}],sp("next-turn",0,[m("one"),m("two")]),sp("next-turn",0,[],2),sp("next-turn",0,[m("two")]),["user/message",m("one"),"append"]),
  record(["turn/start",{turn:1}],["agent/inbox/moved",{from:0,to:0,message:m("absent")}]),
  record(["turn/start",{turn:2}],sp("next-turn",0,[m("a")]),sp("next-turn",0,[],1,"canceled"),["step/end",{}]),
  record(["session/title",{title:"inherited"}],["session/end-seed",{inherited:true}],["turn/start",{turn:2}]),
  record(["session/end-seed",{inherited:true}],["session/end-seed",{inherited:true}]),
];
const json=x=>"json "+literal(JSON.stringify(x));
logs.forEach((events,i)=>defs.push("private def log"+i+" : List Json := ["+events.map(json)+"]"));
let counter=0;
async function compare(i,{disk="source",observed="source",cwd=true,origin="",published="",projections=true,reject=false,additional=false,cutOverride,seededOverride,cutError}={}){
  const api=new Api(),loop=new Loop(),opens=[],appends=[];
  let history, cut, readArgs, announced;
  const additions=[];
  const persisted=logs[i], inherited=cutOverride??(i===8?1:0);
  const header={id:disk,version,createdAt:0,cwd:"/fixture",isSeeded:seededOverride??(inherited>0)};
  const handle={header,inheritedEventCount:inherited,close:async()=>{},
    read:async(a,b)=>{readArgs=[a,b];return {events:persisted,eventState:"detached"};},
    append:async es=>{appends.push(es);}};
  const backend={open:async(id,access)=>{opens.push([id,access]);return handle;}};
  const owner={effect:()=>async()=>{},fiber:{assertActive(){}}};
  loop.ownership={signal:new AbortController().signal,isActive:()=>true,trackWrapper(){}};
  loop.runtime={ctx:{sessions:{prepare:(id,opts)=>{
    if(reject)throw Error("fixture prepare rejected");
    return Session.fromRestore(id,opts.seed,opts.meta,opts.inheritedEventCount,opts.eventState);
  }}}};
  loop.initializeAgent=async(_,init)=>{history=init.session.snapshotEvents();cut=init.session.inheritedEventCount;
    if(additional) {
      init.session.append("session/title",{title:"fixture"});
      additions.push(init.session.snapshotEvents().at(-1));
    }
    const store=registry.create(session=>{assert.equal(session,init.session);assert.equal(session.id,"source");announced=session.snapshotEvents();});
    await registry.publish(store,init.session,init.stored,loop);
    return {agent:{id:"source"}};};
  api.composeAgent=async()=>({setup:()=>{}});
  api.agentOptions=()=>({});
  api.ctx={sessions:{get:()=>published?{header:{origin:published}}:undefined},agents:{resume:opts=>loop.resumeWith(owner,backend,opts)}};
  const observation={header:{id:observed,...(cwd?{cwd:"/fixture"}:{}),origin},...(projections?{projections:{values:{}}}:{})};
  const result=await api.resumeObserved("source",observation).then(()=>true,error=>{
    if(cutError) assert.match(error.message,cutError);
    if(disk==="source" && !reject && observed==="source" && cwd && !origin && !published && projections && i!==6 && !(i===9 && inherited===0) && !cutError) throw error;
    return false;
  });
  if(cutError) assert.equal(result,false);
  if(opens.length)assert.deepEqual(readArgs,[0,undefined]);
  assert.deepEqual(opens,opens.length?[["source","write"]]:[]);
  const source="⟨⟨"+[literal(observed),cwd,literal(origin)].join(",")+"⟩,"+projections+","+
    (published?"some "+literal(published):"none")+",⟨"+literal(disk)+',true,""⟩,log'+i+","+inherited+","+header.isSeeded+","+!reject+"⟩";
  const idx=counter++,name="coldCase"+idx;
  defs.push("private def "+name+' := cold "source" '+source+" (toJson 999)");
  const delivered='(SessionRegistry.resumeArg emptyRegistry "source" '+source+' (toJson 999) 0 1 ['+additions.map(json).join(',')+'] true true true)';
  const actual=announced===undefined?"none":"some (["+announced.map(json).join(",")+"] : List Json)";
  check.observe("("+delivered+".map SessionRegistry.Session.events == "+actual+")",true);
  if(additions.length) assert.deepEqual(appends.at(-1),additions);
  checks("writes",additions.length?appends.slice(0,-1):appends);
  check.observe('('+name+'.writeHandle.getD "")',opens[0]?.[0]??"");
  check.observe(name+".prepared.isSome",result);
  if(result) {
    check.observe("("+name+".inherited == some "+cut+")",true);
    checks("prepared",history);
  }
  function checks(kind,value) {
    const id="expected"+kind+idx;
    if(kind==="writes"){
      defs.push("private def "+id+" : List (List Json) := ["+value.map(xs=>"["+xs.map(json).join(",")+"]").join(",")+"]");
      check.observe("((["+name+".repairAppend,"+name+".suffixAppend].filter (fun xs => !xs.isEmpty)) == "+id+")",true);
    } else {
      defs.push("private def "+id+" : List Json := ["+value.map(json).join(",")+"]");
      check.observe("("+name+".prepared == some "+id+")",true);
    }
  }
}
(async()=>{
  for(const [i,events] of logs.entries()){
    let suffix;
    try{suffix=recovery(events);}catch(e){assert.match(e.message,/invalid persisted inbox move/);continue;}
    const second=recovery([...events,...suffix]);
    assert.deepEqual(second,[]);
    check.observe("((repair log"+i+").bind (fun cs => repair (log"+i+" ++ cs)) == some ([] : List Json))",true);
  }
  for(let i=0;i<logs.length;i++)for(const opts of [{},{disk:"another"},{reject:true}])await compare(i,opts);
  for(const opts of [{observed:"another"},{cwd:false},{origin:"subagent"},{published:"subagent"},{projections:false}])await compare(3,opts);
  // An inherited count is tested after durable repair, before the resume marker.
  await compare(0,{cutOverride:1,cutError:/exceeds its event log/});
  await compare(2,{cutOverride:1,seededOverride:false,cutError:/unseeded session inherited/});
  await compare(2,{cutOverride:2,seededOverride:true});
  await compare(3,{cutOverride:logs[3].length+1,seededOverride:true});
  await compare(3,{cutOverride:100,cutError:/exceeds its event log/});
  await compare(9,{cutOverride:0,cutError:/final inherited marker/});
  await compare(9,{cutOverride:1});
  await compare(8,{cutOverride:0,seededOverride:true});
  await compare(0,{additional:true});
  console.log("Recorded "+check.write()+" cold resume and recovery observations for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
