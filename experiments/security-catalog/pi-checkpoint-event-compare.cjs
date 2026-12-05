// Run both stock AgentSession entry points with a fixed summarizer response.
// The manager and token estimator use the pinned source; emission is recorded.
const assert = require("node:assert/strict");
const fs = require("node:fs"), os = require("node:os"), path = require("node:path");
const [compiler,pi,out] = process.argv.slice(2);
const {methods,api,core,exportsOf,comp,transcript} = require("./pi-compaction-source.cjs")(compiler,pi);
const {source} = require("./pi-session-source.cjs")(compiler,pi);
const {literal,oracle} = require("./oracle.cjs");
const stamp="2025-04-02T00:00:00.000Z", now=Date.parse(stamp);
const AgentSource=core("agent-session");
const Agent=methods(AgentSource,["compact","_runAutoCompaction","_clearManualCompactionState"],{
  prepareCompaction:comp.prepareCompaction,...exportsOf(AgentSource,["estimateMessagesTokens"],{estimateTokens:comp.estimateTokens})
});
const Manager=methods(source,["getBranch","getEntries","buildSessionProjection","appendCompaction","_appendEntry","_persist","branch","resetLeaf"],{
  ...api,...transcript,appendFileSync:fs.appendFileSync,generateId:()=>"fresh",
  Date:class extends Date {constructor(...args){super(...(args.length?args:[stamp]));}}
});
const defs=["open PiCheckpointEvent PiSessionWrite PiBranchFile Lean Fork",
  "private def json (s : String) := (Json.parse s).toOption.getD .null",
  "private def session (rows : List Json) (leaf : String) : PiSessionWrite.Session := ⟨rows,rows.foldl indexEntry (fun _ => none),some leaf,true⟩",
  "private def millis (_ : String) : Json := toJson ("+now+" : Nat)",
  "private def units (j : Json) : Nat := PiContextSecrecy.units j.compress"];
const checks=oracle(out,"PiCheckpointEventObservations","PiCheckpointEvent",defs);
const json=x=>"(json "+literal(JSON.stringify(x))+")";
const opt=x=>x===undefined?"none":"(some "+json(x)+")";
const header={type:"session",id:"local",version:3,cwd:"/work",timestamp:stamp};
function history(withPrior){
  const entries=[header];
  function add(row){const i=entries.length;entries.push({...row,id:"r"+i,parentId:i===1?null:"r"+(i-1),timestamp:stamp});}
  add({type:"message",message:{role:"system",content:"system one",timestamp:1}});
  add({type:"message",message:{role:"user",content:"first",timestamp:2}});
  if(withPrior)add({type:"compaction",summary:"earlier summary",firstKeptEntryId:"r2",tokensBefore:10});
  for(const text of ["second user turn","third user turn","fourth user turn"])
    add({type:"message",message:{role:"user",content:text,timestamp:3}});
  return entries;
}
const dir=fs.mkdtempSync(path.join(os.tmpdir(),"pi-checkpoint-event-"));
let count=0;
async function trial(reason,retry,refresh,prior){
  const rows=history(prior),leaf=rows.at(-1).id, ix=new Map(rows.slice(1).map(e=>[e.id,e]));
  const sessionFile=path.join(dir,count+".jsonl");
  fs.writeFileSync(sessionFile,rows.map(e=>JSON.stringify(e)+"\n").join(""));
  const sm=Object.assign(new Manager(),{fileEntries:[...rows],byId:ix,leafId:leaf,persist:true,sessionFile,flushed:true});
  const observed=[],summary=count%3?"current "+count:"",queued=count%2===1;
  const agent=Object.assign(new Agent(),{
    model:{id:"fixture"},settingsManager:{getCompactionSettings:()=>({keepRecentTokens:0})},sessionManager:sm,
    agent:{hasQueuedMessages:()=>queued},abort:async()=>{},_resolveIdleWaitIfIdle:()=>{},
    _extensionRunner:{hasHandlers:()=>false,emit:async e=>{observed.push(e);}},
    _emit:e=>{if(e.type!=="compaction_start")observed.push(e);},
    _refreshFinalizedContext:()=>{if(refresh==="reset")sm.resetLeaf();if(refresh==="branch")sm.branch("r2");}
  });
  let input;
  agent._runDefaultCompaction=async prep=>{
    input={summary,firstKeptEntryId:prep.firstKeptEntryId,tokensBefore:prep.tokensBefore,
      details:prior?{readFiles:["a"],modifiedFiles:["b"]}:undefined,usage:queued?{input:3}:undefined};
    return input;
  };
  const result=reason==="manual"?await agent.compact():await agent._runAutoCompaction(reason,retry);
  assert.ok(input);
  const saved=fs.readFileSync(sessionFile,"utf8").trimEnd().split("\n").map(line=>JSON.parse(line));
  assert.deepEqual(saved,JSON.parse(JSON.stringify(sm.fileEntries)));
  assert.deepEqual(observed.map(e=>e.type),["session_compact","compaction_end"]);
  if(reason==="manual")assert.deepEqual(result,observed[1].result);
  else assert.equal(result,retry||queued);
  const route=reason==="manual"?".manual":"(."+reason+" "+retry+")";
  const refreshTerm={reset:"(fun s => {s with leaf := none})",branch:'(fun s => {s with leaf := some "r2"})',keep:"id"}[refresh];
  const s="s"+count,x="x"+count;
  defs.push("private def "+s+" := session ["+rows.map(json).join(",")+"] "+literal(leaf));
  defs.push("private def "+x+" : Summary := ⟨"+[literal(input.summary),literal(input.firstKeptEntryId),input.tokensBefore,opt(input.details),opt(input.usage)].join(",")+"⟩");
  const term="publish millis units "+(rows.length+1)+" "+s+" "+refreshTerm+" "+route+' false "fresh" '+literal(stamp)+" "+x;
  checks.observe("(("+term+").map toJson == some "+json(observed)+")",true);
  count++;
}
async function main(){
  for(const [reason,retry] of [["manual",false],["threshold",false],["overflow",true],["overflow",false]])
    for(const refresh of ["keep","branch","reset"])for(const prior of [false,true])await trial(reason,retry,refresh,prior);
  await require("./pi-compaction-failure-compare.cjs")({compiler,pi,out,dir,Manager,history,stamp,now});
  console.log(checks.write()+" checkpoint event comparisons over "+count+" successful stock calls, "+(2*count)+" complete payloads.");
}
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>fs.rmSync(dir,{recursive:true,force:true}));
