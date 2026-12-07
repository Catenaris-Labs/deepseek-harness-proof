// Run the pinned registry callbacks, native prepare/dispatch and Schedule.edit.
// All task table requests are captured by an in-memory host.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler,root,out] = process.argv.slice(2);
require("./extract-schedule-authority.cjs")(compiler,root,out);
require("./web-preset-rows.cjs")(root,out);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,root);
const {ts}=require("../lemmascript-catalog/source.cjs")(compiler);
const {Slot}=require("./native-approval-fixture.cjs")(compiler,root);
const source=file("schedule/tool-schedule/src/index.ts"), store=file("schedule/schedule/src/index.ts");
const code=source.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
class InputError extends Error {}
const depth=load(declarations(file("subagent/subagent/src/depth.ts"),["delegationDepthOf"]),"delegationDepthOf",{SubagentError:InputError});
const register=load(code,"registerScheduleTools",{defineTool:x=>x,delegationDepthOf:depth,brandString:x=>x,ScheduleInputError:InputError,
  MAX_TITLE_LENGTH:100,DEFAULT_LIST_LIMIT:20,MAX_LIST_LIMIT:100,MIN_EVERY_INTERVAL_SECONDS:60,formatScheduleLocalTime:()=>"time"});
const pageNames=["DEFAULT_LIST_LIMIT","MAX_LIST_LIMIT","resolveListPage"];
const page=load(declarations(store,pageNames),"resolveListPage",{ScheduleInputError:InputError});
const Reader=methods(store,["list","view","entries"],{resolveListPage:page,compareEntries:()=>0,Remote:()=>()=>{}});
const Manager=methods(store,["edit"],{ScheduleInputError:InputError,revisedTask:(current,patch,target,actor)=>({current,patch,target,actor})});
const q=JSON.stringify, opt=(v,show=q)=>v===undefined?"none":"(some "+show(v)+")";
const integer=v=>v<0?"("+v+")":String(v);
const choice=x=>({this_session:".thisSession",new_once:".newOnce",new:".newSession"})[x];
const dest=x=>x.kind==="session"?"(.session "+q(x.sessionId)+")":"(.newSession "+(x.kind==="new_once")+" "+opt(x.create.cwd)+" "+opt(x.create.agentPreset)+")";
const patch=(p,show,rule)=>"⟨"+[opt(p.title),opt(p.prompt),opt(rule),opt(p.target,show),opt(p.active,String)].join(",")+"⟩";
const input=(k,p)=>{
  switch(k){
    case "create":return "(.create "+[q(p.title),q(p.prompt),q(p.rrule),choice(p.target)].join(" ")+")";
    case "list":return "(.list "+[opt(p.active,String),opt(p.limit,integer),opt(p.offset,integer)].join(" ")+")";
    case "view":return "(.view "+q(p.id)+")";
    case "edit":return "(.edit "+[q(p.id),p.action==="delete",opt(p.expectedUpdatedAt),patch(p,choice,p.rrule)].join(" ")+")";
  }
};
function observed(k,args,signal){
  const [p,actor,sig]=args;
  if(k==="list"||k==="view")assert.equal(args.length,1);
  else {assert.equal(args.length,3);assert.equal(sig,signal);}
  const tail=q(actor)+' "signal"';
  if(k==="list")return "(.list "+[opt(p.active,String),opt(p.limit,integer),opt(p.offset,integer)].join(" ")+")";
  if(k==="view")return "(.view "+q(p.id)+")";
  if(k==="create"){
    assert.equal(p.timing.kind,"rrule");
    return "(.create "+[q(p.title),q(p.prompt),q(p.timing.rrule),dest(p.target),tail].join(" ")+")";
  }
  const prefix=[q(p.id),opt(p.expectedUpdatedAt)];
  if(p.action==="delete")return "(.delete "+prefix.concat(tail).join(" ")+")";
  if(p.patch.timing)assert.equal(p.patch.timing.kind,"rrule");
  return "(.update "+prefix.concat(patch(p.patch,dest,p.patch.timing?.rrule),tail).join(" ")+")";
}
const lines=["import ScheduleReads","open HarnessSecurity ScheduleAuthority ScheduleSource",
  'private def question (agent : Bool) (reply : String) : Approval.Question := ⟨true,agent,"ask",false,false,false,reply⟩'];
let count=0,stored=0,readCases=0;
async function compare(i,name,args,profile,gate,mode="normal"){
  const trace=[],writes=[],reads=[],defs=new Map(),signal=new AbortController().signal;
  const header=profile==="childHeader"?1:0;
  const runtime=({childRuntime:2,invalid:-0,invalidFraction:0.25,explicitZero:0})[profile];
  const session=i%2?"session-A":"session-B",cwd=i%3?"/project":undefined,preset=i%4?"standard":undefined;
  const agent=profile==="absent"?undefined:{session:{id:session,header:{delegationDepth:header,cwd}},
    options:{subagentDepth:runtime},ctx:{get:()=>({composedPreset:()=>preset})}};
  const service={deliveryLimits:()=>({newSessionIntervalSeconds:60})};
  const current=mode==="missing"?undefined:{updatedAt:mode==="unversioned"?undefined:"v",target:{kind:"new"}};
  const table={get:id=>{assert.equal(id,args.id);return current;},delete:async id=>writes.push(["erase",id]),
    put:async (id,row)=>{assert.equal(row.actor,session);writes.push(["put",id]);}};
  const reader=Object.assign(new Reader(),{getDomain:async()=>{
    if(mode==="closed")throw Error("unavailable");
    return {table:key=>{assert.equal(key,"tasks");return {
      get:id=>{reads.push("(.get "+q(id)+")");return undefined;},
      entries:()=>{reads.push(".entries");return [];},
    };}};
  }});
  const manager=Object.assign(new Manager(),{serialize:async f=>f(),getDomain:async()=>({table:n=>{assert.equal(n,"tasks");return table;}}),
    validateTarget:async()=>{if(mode==="invalidTarget")throw Error("target");},resolveTarget:async x=>x,
    emitChanged(){},queueNotification(){},entry:x=>x});
  for(const k of ["create","list","view","edit"]){
    service[k]=async(...vs)=>{
      trace.push(observed(k,vs,signal));
      if(k==="edit")return manager.edit(...vs);
      if(k==="list"||k==="view")return reader[k](...vs);
      return {};
    };
  }
  register({schedule:service,tools:{register:t=>defs.set(t.name,t)},systemPrompt:{getSectionOrder:()=>0,section(){}}});
  assert.equal(defs.size,4);
  const f={name:"schedule_"+name,arguments:args,agent,signal,callId:"same-public-id"};
  const policy=gate.startsWith("ask")?"ask":gate==="deny"?"deny":"allow";
  const answer=gate==="askDenied"?"rejected":"allowed-once";
  const slot=Object.assign(new Slot(),{
    cancellationStates:new WeakMap([[f,{callerSignal:signal,bodyInvoked:false}]]),deferredContexts:new WeakMap([[f,[]]]),
    createExecution:()=>({kind:"ready",exec:f}),materializeFinalResult:x=>x,createSuccessResult:(_e,_t,x)=>x,
    normalizeDispatchResult:(_e,x)=>x,resolveExecution:(n,a)=>{assert.equal(a,agent);return defs.get(n);},
    ctx:{get:()=>({request:async req=>{
      assert.equal(req.agent,agent);assert.equal(req.toolName,f.name);assert.equal(req.callId,f.callId);
      return answer;
    }}),waterfall:(_carrier,event,_frame,next)=>event==="tools/pre-execute"?{kind:policy,reason:"fixture"}:next()},
    tools:{checkGuards:()=>gate==="guard"?{reason:"fixture"}:undefined}
  });
  const prep=await slot.prepare(f);
  if(prep.kind==="dispatch")await slot.dispatch(f);
  assert.ok(trace.length<=1 && writes.length<=1);
  if(gate==="deny"||gate==="guard"||gate==="askDenied"||!["root","explicitZero"].includes(profile))
    assert.deepEqual(trace,[]);
  else if(name!=="edit")assert.equal(trace.length,1);
  if(name==="edit" && profile==="root" && gate==="allow" && mode==="normal" &&
      (args.action==="delete" && args.active===undefined || args.action==="update" && args.title===""))
    assert.equal(writes.length,1);
  const a=agent?"(some ⟨"+[q(session),opt(cwd),opt(preset),header,
    profile.startsWith("invalid")?"none":"(some "+(runtime??0)+")"].join(",")+"⟩)":"none";
  const stages="⟨true,false,"+(gate==="guard")+",false,false,false,true,false,true⟩";
  const expr="dispatched "+q(policy)+" (question "+!!agent+" "+q(answer)+") "+stages+" ⟨"+q(f.name)+',"signal",some .'+name+","+a+","+input(name,args)+"⟩";
  lines.push("#guard ("+expr+") == "+opt(trace[0],x=>x));count++;
  if(name==="list"||name==="view"){
    readCases++;
    assert.ok(reads.length<=1);
    lines.push("#guard (("+expr+").bind (ScheduleReads.atTable "+(mode!=="closed")+")) == "+opt(reads[0],x=>x));
  }
  if(name==="edit"){
    const row=current===undefined?"none":"(some "+opt(current.updatedAt)+")";
    const state="⟨true,true,false,"+row+","+(mode!=="invalidTarget")+",false,true⟩";
    const write=writes[0];
    lines.push("#guard (("+expr+").bind (mutate "+state+")) == "+opt(write,x=>"(."+x[0]+" "+q(x[1])+")"));stored++;
  }
}
async function main(){
  const ops=[["list",{}],["list",{limit:0}],["list",{limit:501}],["list",{offset:-1}],["list",{limit:500,offset:Number.MAX_SAFE_INTEGER}],["list",{active:false,limit:2,offset:0}],["view",{id:"A"}],
    ...["this_session","new_once","new"].map(target=>["create",{title:"Reminder",prompt:"fixture",rrule:"weekly",target}]),
    ...[{action:"delete"},{action:"delete",expectedUpdatedAt:"v"},{action:"delete",active:false},{action:"update"},
      {action:"update",title:""},{action:"update",active:false},{action:"update",rrule:"weekly",expectedUpdatedAt:"v"},
      {action:"update",expectedUpdatedAt:"old",active:true},{action:"update",prompt:"text",active:true,target:"this_session"},
      {action:"update",target:"new_once"},{action:"update",target:"new"}].map(p=>["edit",{id:"task-A",...p}])];
  let i=0;
  for(const [name,p] of ops){
    for(const profile of ["absent","root","explicitZero","childRuntime","childHeader","invalid","invalidFraction"])
      for(const gate of ["allow","guard","deny","askAllowed","askDenied"])await compare(i++,name,p,profile,gate);
    if(name==="list"||name==="view")await compare(i++,name,p,"root","allow","closed");
    if(name==="edit")for(const mode of ["missing","invalidTarget","unversioned"])await compare(i++,name,p,"root","allow",mode);
  }
  fs.writeFileSync(path.join(out,"ScheduleAuthorityObservations.lean"),lines.join("\n")+"\n");
  console.log(count+" native Schedule calls; "+stored+" table mutation comparisons; "+readCases+" table read comparisons");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
