const assert=require("node:assert/strict");
const fs=require("node:fs"), path=require("node:path");
const [compiler,root,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,root);
const store=file("schedule/schedule/src/index.ts");
class InputError extends Error {}
const depth=load(declarations(file("subagent/subagent/src/depth.ts"),["delegationDepthOf"]),"delegationDepthOf",{SubagentError:InputError});
const helpers=load(declarations(store,["createSpec","involved"]),"({createSpec,involved})",{ScheduleInputError:InputError});
const q=JSON.stringify,opt=s=>s===undefined?"none":"(some "+q(s)+")";
const lines=["import ScheduleTargets","open HarnessSecurity ScheduleAuthority ScheduleTargets",
  'private def live (d : Nat) : Caller := ⟨"unused",none,none,d,some 0⟩'];
const cases=["live","child","disk","diskChild","absent","archive","noController","fault"];
function snapshot(mode){
  const live=mode==="live"?"some (live 0)":mode==="child"?"some (live 1)":"none";
  const disk=mode==="disk"?"some (some 0)":mode==="diskChild"?"some (some 1)":mode==="fault"?"none":"some none";
  return "⟨"+(mode!=="noController")+", fun _ => "+(mode==="archive")+", fun _ => "+live+", fun _ => "+disk+"⟩";
}
for(const m of cases)lines.push("private def "+m+"State : Snapshot := "+snapshot(m));
async function compare(kind,first,second,stage,cwd){
  const ctl=new AbortController(),actor="caller",expected=kind==="session"?actor:"session-reserved";
  let serial=false,which=()=>serial?second:first,ids=0,issued;
  const chk=id=>assert.equal(id,expected);
  const Manager=methods(store,["create","resolveTarget","validateTarget","requireSessionCreation"],{
    ...helpers,ScheduleInputError:InputError,delegationDepthOf:depth,SUBAGENT_SESSION_REFUSAL:"fixture",
    brandString:x=>x,randomUUID:()=>ids++===0?"task":"reserved",
    createScheduleRecord:id=>{if(stage==="record")throw Error("rule");return {id};},
    scheduleTaskSchema:{parse:x=>{if(stage==="schema")throw Error("schema");return x;}}
  });
  const manager=Object.assign(new Manager(),{
    ctx:{get:n=>n==="workspaceRegistry"?{archivedSessionIds:which()==="archive"?[expected]:[]}:
      n==="sessionController"&&which()!=="noController"?{}:undefined,
      agents:{get:id=>{chk(id);return ["live","child"].includes(which())?
        {options:{},session:{header:{delegationDepth:which()==="live"?0:1}}}:undefined;}},
      sessionPersistence:{stat:async id=>{chk(id);if(which()==="fault")throw Error("stat");
        if(which()==="disk"||which()==="diskChild")return {header:{delegationDepth:which()==="disk"?0:1}};}}},
    serialize:async f=>{serial=true;return f();},
    getDomain:async()=>{if(stage==="open")throw Error("open");if(stage==="pre")ctl.abort();
      return {table:n=>{assert.equal(n,"tasks");return {put:async(key,row)=>{assert.equal(issued,undefined);
        issued=[key,row.target,row.involvedSessionIds];if(stage==="put")throw Error("put");}};}};},
    emitChanged(){},queueNotification(){},entry:x=>x});
  const validate=manager.validateTarget.bind(manager);
  manager.validateTarget=async (...xs)=>{await validate(...xs);if(serial&&stage==="post")ctl.abort();};
  const target=kind==="session"?{kind,sessionId:actor}:{kind,create:{cwd,agentPreset:"standard"}};
  let returned=false;
  try {await manager.create({title:"remind",prompt:"fixture",timing:{kind:"rrule",rrule:"weekly"},target},actor,ctl.signal);returned=true;}
  catch(e){if(e instanceof assert.AssertionError)throw e;}
  if(stage==="normal"&&first==="live"&&second==="live"&&cwd!=="" )assert.ok(returned&&issued);
  if(stage==="put"&&first==="live"&&second==="live"&&cwd!=="" )assert.ok(!returned&&issued);
  const dest=kind==="session"?'.session "caller"':".newSession "+(kind==="new_once")+" "+opt(cwd)+' (some "standard")';
  const st='⟨"task","reserved",'+first+"State,"+second+"State,"+[stage!=="record",stage!=="open",stage==="pre",stage==="post",stage!=="schema"].join(",")+"⟩";
  let value="none";
  if(issued){
    const [key,t,people]=issued;
    const dest=t.kind==="session"?".session "+q(t.sessionId):t.kind==="new_once"?
      ".once "+q(t.sessionId)+" "+opt(t.create.cwd)+" "+opt(t.create.agentPreset):".fresh "+opt(t.create.cwd)+" "+opt(t.create.agentPreset);
    value="(some ⟨"+q(key)+","+dest+",["+people.map(x=>q(x)).join(",")+"]⟩)";
  }
  lines.push('#guard (ScheduleTargets.insert '+st+' (.create "remind" "fixture" "weekly" ('+dest+') "caller" "sig")) == '+value);
}
async function main(){
  for(const k of ["session","new_once","new"]){
    for(const a of cases)for(const b of cases)await compare(k,a,b,"normal","/project");
    for(const stage of ["record","open","pre","post","schema","put"])await compare(k,"live","live",stage,"/project");
    for(const cwd of [undefined,""])await compare(k,"live","live","normal",cwd);
  }
  fs.writeFileSync(path.join(out,"ScheduleTargetObservations.lean"),lines.join("\n")+"\n");
  console.log(lines.filter(l=>l.startsWith("#guard")).length+" Schedule creation and FIFO target comparisons");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
