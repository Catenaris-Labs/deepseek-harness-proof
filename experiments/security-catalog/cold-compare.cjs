// In-memory ordinary resume. Exercise resumeObserved, write-open/read/append,
// interruptedTurnClosers and the Session constructor's resume marker decision.
const {encodedHeader,compareHeaders}=require("./restore-header-compare.cjs");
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
const {Session,SessionStore,stockProjections,session:sessionTypes}=require("./session-format-fixture.cjs")(compiler,dsh,{now:()=>999});
const version=sessionTypes.SESSION_FORMAT_VERSION;
const {jsonTerm:json,signsTerm,seedCases,compareSeed}=require("./seed-event-compare.cjs");
const {negativeTargets,coldImages}=require("./image-offload-compare.cjs");
const {contextTerm,restoreCases}=require("./surface-rewrite-compare.cjs");
const {negativeRefs,toolCases,compareToolRows}=require("./tool-record-compare.cjs");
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
logs.forEach((events,i)=>defs.push("private def log"+i+" : List Json := ["+events.map(json)+"]"));
let counter=0;
async function compare(i,{disk="source",observed="source",cwd=true,origin="",published="",projections=true,reject=false,probeEarlyAppend=false,cutOverride,seededOverride,cutError,headerPatch,headerError,headerPrototype=Object.prototype,stockImages=false,eventError}={}){
  const api=new Api(),loop=new Loop(),opens=[],appends=[];
  let history, cut, readArgs, announced, derived;
  const store=new SessionStore({inject(){},effect:install=>install(),logger:{warn(message){throw Error(message);}},
    events:{dispatch:(_mode,[,name])=>name==="session/created"?[session=>{
      assert.equal(session.id,"source");announced=session.snapshotEvents();
      if(stockImages)derived=session.deriveMessages();
    }]:[]}});
  if(stockImages)for(const projection of stockProjections)store.registerMessageProjection(projection);
  const persisted=logs[i], inherited=cutOverride??(i===8?1:0);
  const header=Object.assign(Object.create(headerPrototype),
    {id:disk,version,createdAt:0,cwd:"/fixture",isSeeded:seededOverride??(inherited>0),...headerPatch});
  const handle={header,inheritedEventCount:inherited,close:async()=>{},
    read:async(a,b)=>{readArgs=[a,b];return {events:persisted,eventState:"detached"};},
    append:async es=>{appends.push(es);}};
  const backend={open:async(id,access)=>{opens.push([id,access]);return handle;}};
  const owner={effect:()=>async()=>{},fiber:{assertActive(){}}};
  loop.ownership={signal:new AbortController().signal,isActive:()=>true,trackWrapper(){}};
  loop.runtime={ctx:{sessions:{prepare:(id,opts)=>{
    if(reject)throw Error("fixture prepare rejected");
    return store.prepare(id,opts);
  }}}};
  loop.initializeAgent=async(_,init)=>{history=init.session.snapshotEvents();cut=init.session.inheritedEventCount;
    if(probeEarlyAppend){
      assert.throws(()=>init.session.append("session/title",{title:"unpublished"}),/outside a SessionStore/);
      assert.deepEqual(init.session.snapshotEvents(),history);
    }
    await registry.publish(store,init.session,init.stored,loop);
    return {agent:{id:"source"}};};
  api.composeAgent=async()=>({setup:()=>{}});
  api.agentOptions=()=>({});
  api.ctx={sessions:{get:()=>published?{header:{origin:published}}:undefined},agents:{resume:opts=>loop.resumeWith(owner,backend,opts)}};
  const observation={header:{id:observed,...(cwd?{cwd:"/fixture"}:{}),origin},...(projections?{projections:{values:{}}}:{})};
  const result=await api.resumeObserved("source",observation).then(()=>true,error=>{
    if(cutError || headerError || eventError) assert.match(error.message,cutError || headerError || eventError);
    if(disk==="source" && !reject && observed==="source" && cwd && !origin && !published && projections && i!==6 && !(i===9 && inherited===0) && !cutError && !headerError && !eventError) throw error;
    return false;
  });
  if(cutError || headerError || eventError) assert.equal(result,false);
  if(opens.length)assert.deepEqual(readArgs,[0,undefined]);
  assert.deepEqual(opens,opens.length?[["source","write"]]:[]);
  const source="⟨⟨"+[literal(observed),cwd,literal(origin)].join(",")+"⟩,"+projections+","+
    (published?"some "+literal(published):"none")+","+encodedHeader(structuredClone(header))+",log"+i+","+inherited+",["+negativeRefs(persisted).join(",")+"],"+signsTerm(persisted)+","+contextTerm(persisted)+","+(stockImages?"some ["+negativeTargets(persisted)+"]":"none")+","+!reject+"⟩";
  const idx=counter++,name="coldCase"+idx;
  defs.push("private def "+name+' := cold "source" '+source+" (toJson 999)");
  const delivered='(SessionRegistry.resumeArg emptyRegistry "source" '+source+' (toJson 999) 0 1 [] true true true)';
  const actual=announced===undefined?"none":"some (["+announced.map(json).join(",")+"] : List Json)";
  check.observe("("+delivered+".map SessionRegistry.Session.events == "+actual+")",true);
  checks("writes",appends);
  check.observe('('+name+'.writeHandle.getD "")',opens[0]?.[0]??"");
  check.observe(name+".prepared.isSome",result);
  if(stockImages){
    const expected=derived===undefined?"none":"some (["+derived.map(json)+"] : List Json)";
    check.observe('(stockMessages "source" '+source+' (toJson 999) == '+expected+")",true);
  }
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
  for(const {events,expectedError} of [...toolCases(),...seedCases(),...restoreCases()]){
    const i=logs.push(events)-1;
    defs.push("private def log"+i+" : List Json := ["+events.map(json)+"]");
    await compare(i,{eventError:expectedError});
  }
  for(const {events,expectedError} of coldImages()){
    const i=logs.push(events)-1;
    defs.push("private def log"+i+" : List Json := ["+events.map(json)+"]");
    await compare(i,{stockImages:true,eventError:expectedError});
  }
  await compare(3,{stockImages:true});
  compareSeed(check,Session,version,json);
  compareToolRows(check,Session,version,json);
  compareHeaders(check,Session,version);
  for(const [headerPatch,headerError] of [[{version:version-1},/version/],[{cwd:"relative"},/absolute/],
    [{isSeeded:1},/boolean/],[{seedLength:undefined},/seedLength/],[{delegationDepth:-1},/delegationDepth/]])
    await compare(3,{headerPatch,headerError});
  await compare(3,{headerPatch:{cwd:undefined,origin:"subagent",parentSession:"parent",agentPreset:"",delegationDepth:2}});
  await compare(0,{headerPrototype:null});
  await compare(0,{headerPrototype:{source:"custom"}});
  await compare(0,{probeEarlyAppend:true});
  console.log("Recorded "+check.write()+" cold resume and recovery observations for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
