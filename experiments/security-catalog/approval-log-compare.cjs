// Exercise Session.append (including pre-commit validation failure), the
// approval service and cold-resume repair; the session storage stays in memory.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {literal:L,oracle}=require("./oracle.cjs");
const source=file("interaction/user-approval/src/index.ts");
const recovery=file("core/session/src/repair.ts");
const {decl}=require("../lemmascript-catalog/source.cjs")(compiler);
const projection=decl(source,"approvalStateDefinition").initializer;
const proj=projection.expression.properties.find(p=>p.name.getText()==="apply");
const apply=load("const p={"+proj.getText()+"}","p.apply");
let clock=101, rejectTag, uuid;
const {Session,version,attach}=require("./journal-session.cjs")(compiler,dsh,()=>clock);
const Service=methods(source,["request","decide","effectivePolicy","overrideOf","approvalStateOf"],{
  brandString:s=>s,randomUUID:()=>uuid,scopeTarget:()=>undefined,OUTCOMES:load(declarations(source,["OUTCOMES"]),"OUTCOMES")});
function makeSession(id) {
  const session=Session.fromRestore(id,[],{id,version,createdAt:0,cwd:"/fixture",isSeeded:false},0,"detached");
  attach(session,(_mode,[,name,,event])=>{
    if(name==="session/event" && event.type===rejectTag) throw Error("fixture precommit failure");
    return [];
  });
  return session;
}
const stateOf=s=>s.snapshotEvents().reduce((state,e)=>apply(state,e),{turnOpen:false,policy:null});
const service=(policy,waterfall)=>Object.assign(new Service(),{config:{policy},ctx:{waterfall},approvalProjectionHandle:{stateOf}});
const cold=load(declarations(recovery,["CLOSER_TEXT","TOOL_NOT_STARTED","TOOL_OUTCOME_UNKNOWN","openTurnClosers",
  "interruptedInboxRestores","interruptedTurnClosers"])+recovery.statements.find(n=>n.name?.text==="ToolCallRecovery").getText(),
  "interruptedTurnClosers",{SessionSeq:x=>x,brandString:x=>x,deepFreeze:x=>x,
    queuedMoveSource:load(declarations(file("core/session/src/types.ts"),["queuedMoveSource"]),"queuedMoveSource")});
const defs=["open ApprovalLog Approval Lean",
  'private def j (s : String) := (Json.parse s).toOption.getD .null',
  'private def history (s : String) := Fork.arr (j s)',
  'private def observation (x : List Json × Option String) := toJson [toJson x.1,toJson x.2]'];
const check=oracle(out,"ApprovalLogObservations","ColdRestore",defs);
const json=v=>"(j "+L(JSON.stringify(v))+")",hist=v=>"(history "+L(JSON.stringify(v))+")";
const opt=v=>v===undefined?"none":"(some "+L(v)+")";
const ask=(id,req)=>"⟨"+[L(id),L(req.toolName),opt(req.callId),opt(req.reason)].join(",")+"⟩";
const question=(policy,raw,early=false,race=false,threw=false)=>"⟨true,true,"+[L(policy),early,race,threw,L(raw)].join(",")+"⟩";
function compareRun(log,middle,req,id,q,ta,td,opened,askOK,decisionOK,observed,result){
  check.observe("observation (run "+[hist(log),hist(middle),ask(id,req),q,json(ta),json(td),opened,askOK,decisionOK].join(" ")+") == "+
    json([observed,result??null]),true);
  check.observe("toJson (questionsFor "+L(id)+" "+hist(observed)+") == "+
    json(observed.filter(e=>e.type==="approval/asked" && e.data.id===id)),true);
}
function compareRecovery(log){
  const rows=cold(log);
  const cancelled=rows.filter(e=>e.type==="approval/decided");
  const last=log.at(-1);
  const toolResults=rows.filter(e=>e.type==="tool/result").length;
  const base=(last?.seq??0)+1+toolResults;
  check.observe("toJson (cancelRows "+hist(log)+" "+base+" "+json(last?.time??0)+") == "+json(cancelled),true);
  check.observe("toJson (ColdRestore.repair "+hist(log)+") == "+json(rows),true);
}
async function one(mode,raw){
  clock=101;rejectTag=undefined;
  const session=makeSession("S");
  if(mode!=="closed")session.append("turn/start",{turn:1});
  const log=session.snapshotEvents().slice(),controller=new AbortController(),policy=mode==="never"?"never":"ask";
  const req={agent:{session},toolName:"read",signal:controller.signal,
    ...(raw==="rejected"?{}:{reason:"",callId:"repeat"})};
  const middle=[];
  const api=service(policy,async()=>{
    clock=150;
    middle.push(session.append("session/title",{title:"interleaved"}));
    clock=201;
    if(mode==="race")controller.abort();
    if(mode==="throw")throw Error("fixture listener");
    return raw;
  });
  uuid="request-1";
  if(mode==="early")controller.abort();
  if(mode==="fail-ask")rejectTag="approval/asked";
  if(mode==="fail-decision")rejectTag="approval/decided";
  let result;
  try { result=await api.request(req); }
  catch(e){if(!["closed","fail-ask","fail-decision"].includes(mode))throw e;}
  finally {rejectTag=undefined;}
  const q=question(policy,raw,mode==="early",mode==="race",mode==="throw");
  compareRun(log,middle,req,uuid,q,101,clock,mode!=="closed",mode!=="fail-ask",mode!=="fail-decision",session.snapshotEvents(),result);
  for(let i=log.length;i<=session.snapshotEvents().length;i++)compareRecovery(session.snapshotEvents().slice(0,i));
}
async function interleaved(separate,reverse){
  clock=201;
  const left=makeSession("left"),right=separate?makeSession("right"):left;
  left.append("turn/start",{turn:1});
  if(separate)right.append("turn/start",{turn:2});
  const resolvers=[];
  const api=service("ask",()=>new Promise(r=>resolvers.push(r)));
  const req=s=>({agent:{session:s},toolName:"read",callId:"reused",reason:""});
  const l=req(left),r=req(right),ls=left.snapshotEvents().slice();uuid="A";
  const p=api.request(l);
  await Promise.resolve();
  const rs=right.snapshotEvents().slice();uuid="B";clock=202;
  const q=api.request(r);
  await Promise.resolve();
  const order=reverse?[1,0]:[0,1];
  const observations=[];
  for(const i of order){
    clock+=1;
    const sess=i===0?left:right;
    const result=i===0?"allowed-once":"rejected";
    const before=i===0?ls:rs;
    const middle=sess.snapshotEvents().slice(before.length+1);
    resolvers[i](result);
    assert.equal(await (i===0?p:q),result);
    compareRun(before,middle,i===0?l:r,i===0?"A":"B",question("ask",result),i===0?201:202,clock,true,true,true,sess.snapshotEvents(),result);
    observations.push(...[left,right].map(s=>s.snapshotEvents().slice()));
  }
  for(const rows of observations) compareRecovery(rows);
}
(async()=>{
  for(const mode of ["open","closed","never","fail-ask","fail-decision","early","race","throw"])
    for(const raw of ["allowed-once","rejected","unexpected"])await one(mode,raw);
  for(const s of [false,true])for(const r of [false,true])await interleaved(s,r);
  const complex=[
    ["turn/start",{turn:1}],["step/start",{step:1}],
    ["assistant/message",{turn:1,step:1,message:{content:[{type:"tool-call",id:"call-1"},{type:"tool-call",id:"call-2"}]}},"append"],
    ["tool/call",{callId:"call-1"}],["approval/asked",{id:"first",toolName:"read"}],
    ["approval/asked",{id:"second",toolName:"read"}],
    ["agent/inbox/spliced",{target:"next-turn",start:0,inserted:[{id:"msg",content:[]}],removedCount:0}],
    ["agent/inbox/spliced",{target:"next-turn",start:0,inserted:[],removedCount:1}]];
  const long=complex.map(([type,data,surfaceOp],seq)=>({type,data,seq,time:seq+10,...surfaceOp?{surfaceOp}:{}}));
  const closers=cold(long);
  assert.equal(closers.filter(e=>e.type==="tool/result").length,2);
  for(let n=0;n<=closers.length;n++)compareRecovery(long.concat(closers.slice(0,n)));
  const tags={s:["turn/start",{turn:1}],t:["turn/end",{turn:1}],a:["approval/asked",{id:"A",toolName:"read"}],
    b:["approval/asked",{id:"B",toolName:"read"}],d:["approval/decided",{id:"A",outcome:"allowed-once"}]};
  for(const trace of ["","a","saab","sabd","sadaa","satsb","sadab","satab","sbdasa","sabdasad","ssabdt","saabdb"]){
    const rows=[...trace].map((k,seq)=>({type:tags[k][0],data:tags[k][1],seq,time:10+seq}));
    compareRecovery(rows);
  }
  console.log("Approval audit and repair observations:",check.write());
})().catch(e=>{console.error(e);process.exitCode=1;});
