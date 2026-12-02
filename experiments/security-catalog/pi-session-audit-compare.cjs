// Exercise the pinned core listener, session callback and session writer in
// order. All filesystem requests operate on newly created fixture files.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,pi);
const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {literal,oracle} = require("./oracle.cjs");
const core = methods(file("agent/src/agent.ts"),["processEvents"]);
const session = file("coding-agent/src/core/agent-session.ts");
const handle = only(session,n=>ts.isPropertyDeclaration(n) && n.name.getText()==="_handleAgentEvent");
const readMethod = name => only(session,n=>ts.isMethodDeclaration(n) && n.name.getText()===name).getText();
const Handler = load("class Actual {"+[handle.getText(),readMethod("_emitExtensionEvent"),readMethod("_emit")].join("\n")+"}","Actual");
const manager = file("coding-agent/src/core/session-manager.ts");
const roles = ["user","assistant","toolResult","system","custom","branchSummary"];
const kinds = ["tool_execution_start","tool_execution_update","tool_execution_end"];
const defs = ["open PiSessionAudit Lean",
  'private def row (r : Row) : Json := toJson [toJson r.tag,toJson r.role,toJson r.token]',
  'private def op : Request → Json | .mkdir => toJson "mkdir" | .openNew => toJson "openNew" | .close => toJson "close" | .write r => toJson [toJson "write",row r] | .append r => toJson [toJson "append",row r] | .syncFile => toJson "syncFile" | .syncDirectory => toJson "syncDirectory"',
  'private def observe (s : PiSessionAudit.State) : Json := toJson [toJson (s.memory.map row), toJson s.flushed, toJson (s.requests.map op), toJson ((written s.requests).map row)]',
  'private def readJson (s : String) := (Json.parse s).toOption.getD .null'];
const tests = oracle(out,"PiFileObservations","PiSessionAudit",defs);
const folder = fs.mkdtempSync(path.resolve(out,"pi-session-file-"));
const schema = e => [e.type,e.message?.role ?? (e.type==="custom_message"?"custom":""),e.message?.ordinal ?? e.details?.ordinal ?? 0];
const histories=[[],roles,kinds,[...roles,...kinds], [...kinds,...roles],["custom","toolResult",...kinds,"system","assistant",...kinds,"user","toolResult"]];
for (const a of [...roles,...kinds]) for (const b of [...roles,...kinds]) histories.push([a,b]);
let io, rejectWrite=false;
const fixtureStamp="2026-01-01T00:00:00.000Z";
class FixtureDate extends Date { constructor(){ super(fixtureStamp); } }
const classBody = only(manager,n=>ts.isClassDeclaration(n) && n.name?.text==="SessionManager");
let nextSession=0;
const Manager=load(classBody.getText(),"SessionManager",{
  Date:FixtureDate,createSessionId:()=>"fixture-"+(++nextSession),CURRENT_SESSION_VERSION:3,resolvePath:path.resolve,
  getDefaultSessionDirPath:()=>folder,join:path.join,
  dirname:path.dirname,generateId:index=>"id"+index.size,
  mkdirSync:(p,o)=>{io.push("mkdir");return fs.mkdirSync(p,o);},
  openSync:(p,o)=>{io.push("openNew");if(rejectWrite) throw denied;return fs.openSync(p,o);},
  closeSync:fd=>{io.push("close");return fs.closeSync(fd);},
  writeFileSync:(fd,data)=>{io.push(["write",schema(JSON.parse(data))]);return fs.writeFileSync(fd,data);},
  appendFileSync:(p,data)=>{io.push(["append",schema(JSON.parse(data))]);if(rejectWrite) throw denied;return fs.appendFileSync(p,data);},
});
const launch=load(declarations(file("coding-agent/src/main.ts"),["createSessionManager"]),"createSessionManager",{SessionManager:Manager});
function attach(sm){
    const app=Object.assign(new Handler(),{sessionManager:sm,_eventListeners:[],_entryIdsByMessage:new Map(),
      _extensionRunner:{emit:async()=>{},emitMessageEnd:async()=>undefined},_retryAttempt:0});
    return Object.assign(new core(),{_state:{messages:[],pendingToolCalls:new Set()},activeRun:{abortController:new AbortController()},listeners:[app._handleAgentEvent]});
}
const denied=Error("fixture write denied"), observedEdge=Error("observed batch boundary");
const loopSource=file("agent/src/agent-loop.ts");
let snapshot;
const runLoop=load(declarations(loopSource,["streamAssistantResponse","runLoop"]),"runLoop",{
  normalizeContext:c=>c,mergeClientIdentity:()=>({}),DEFAULT_AGENT_IDENTITY:{},
  declareToolChanges:(_ctx,pending)=>pending,
  failToolCallsFromTruncatedMessage:()=>{throw observedEdge;},
  executeToolCalls:()=>{snapshot();throw observedEdge;},
});
function readFile(filename){
  return fs.existsSync(filename)?fs.readFileSync(filename,"utf8").trimEnd().split("\n").map(line=>JSON.parse(line)):[];
}
function readRows(filename){return readFile(filename).map(schema);}
async function batchCases(){
  let count=0;
  for (const terminal of ["done","error","end-of-iterable"]) for(const partial of [false,true])
  for(const stop of ["toolUse","error","aborted","length","stop"]) for(const hasCalls of [true,false])
  for(const allowWrite of [true,false]) for(const existing of [false,true]){
    const sm=await launch({},folder,undefined,{}),agent=attach(sm);
    const final={role:"assistant",ordinal:1,stopReason:stop,content:[
      {type:"text",text:"fixture note"},
      ...(hasCalls?[{type:"toolCall",id:"a",name:"fixture",arguments:{labels:["first",null],count:1}},
        {type:"toolCall",id:"a",name:"second",arguments:{nested:{flag:true}}}]:[])]};
    const stream=()=>({result:async()=>final, async *[Symbol.asyncIterator](){
      if(partial) yield {type:"start",partial:final};
      if(terminal!=="end-of-iterable") yield {type:terminal};
    }});
    io=[];
    const seed={role:"user",ordinal:0,content:[{type:"text",text:"fixture"}]};
    if(existing) await agent.processEvents({type:"message_end",message:seed});
    rejectWrite=!allowWrite;
    let found=null, wire=null;
    snapshot=()=>{const disk=readFile(sm.getSessionFile());
      found=[sm.fileEntries.map(schema),sm.flushed,io.slice(),disk.map(schema)];
      wire=disk.filter(row=>row.type==="message");
    };
    try {
      await runLoop({messages:[]},[],{model:{},convertToLlm:m=>m,finishTurn:()=>{throw observedEdge;}},undefined,
        e=>agent.processEvents(e),stream);
      assert.fail("fixture must reach a sampled boundary or a write failure");
    } catch(e) {
      assert.equal(e,allowWrite?observedEdge:denied);
    } finally {rejectWrite=false;}
    const args=[terminal==="end-of-iterable",allowWrite,stop,hasCalls].map(literal).join(" ");
    const start='({memory := [⟨"session","",0⟩]} : PiSessionAudit.State)';
    const state=existing?'(run '+start+' [⟨"message_end","user",0⟩])':start;
    const term='((atBatch '+state+' 1 '+args+').map observe).getD Json.null';
    tests.observe("("+term+" == readJson "+literal(JSON.stringify(found))+")",true);
    const input=(id,parent,msg)=>"⟨"+[literal(id),parent===null?"none":"some "+literal(parent),
      literal(fixtureStamp),"(readJson "+literal(JSON.stringify(msg))+")"].join(",")+"⟩";
    const prior=input("id0",null,seed);
    const current=input(existing?"id1":"id0",existing?"id0":null,{...final,thinkingLevel:"off"});
    const inputs="(fun (n : Nat) => if n = 0 then "+prior+" else "+current+")";
    const payload="toJson (batchMessageRows "+state+" 1 "+literal(terminal==="end-of-iterable")+" "+literal(allowWrite)+" "+inputs+")";
    tests.observe("("+payload+" == readJson "+literal(JSON.stringify(wire))+")",true);
    count++;
  }
  return count;
}
async function main(){
  for(const history of histories){
    const sm=await launch({},folder,undefined,{});
    const filename=sm.getSessionFile();
    assert.equal(path.dirname(filename),folder);
    assert.equal(sm.isPersisted(),true);
    assert.equal(sm.flushed,false);
    const agent=attach(sm);
    io=[];
    const events=[];
    const trace=[];
    for (const [slot,item] of history.entries()){
      const token=slot+1;
      const isTool=kinds.includes(item), role=isTool?"":item, kind=isTool?item:"message_end";
      const callId="fixture"+(token%2);
      const event=isTool?{type:kind,toolCallId:callId,toolName:"fixture",args:{},result:{},isError:false}
        :{type:kind,message:{role,ordinal:token,content:[],customType:"fixture",details:{ordinal:token},stopReason:"stop"}};
      await agent.processEvents(event);
      events.push("⟨"+[literal(kind),literal(role),token].join(",")+"⟩");
      trace.push("("+events.at(-1)+","+literal(callId)+")");
    }
    const disk=readRows(filename);
    const observed=[sm.fileEntries.map(schema),sm.flushed,io,disk];
    const term='observe (run {memory := [⟨"session","",0⟩]} ['+events.join(",")+'])';
    tests.observe("("+term+" == readJson "+literal(JSON.stringify(observed))+")",true);
    for(const key of ["fixture0","fixture1"]){
      tests.observe("pendingAfter "+literal(key)+" false ["+trace.join(",")+"]",agent._state.pendingToolCalls.has(key));
    }
    assert.equal(fs.existsSync(filename),sm.flushed);
  }
  const batches=await batchCases();
  console.log("Recorded "+tests.write()+" observations in "+histories.length+" event histories and "+batches+" batch decisions with real temporary-file readback.");
}
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>fs.rmSync(folder,{recursive:true,force:true}));
