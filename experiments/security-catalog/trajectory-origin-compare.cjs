// A real Session supplies result sourceEventSeqs. The conversation assembler,
// step/turn location index, trajectory definitions, snapshot builder and layout
// read that history. Host clocks, label rendering and ordinary tool replies
// are deterministic; the fixture does not start a browser or issue any I/O tool.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,read,decl,loaded} = require("./approval-display-source.cjs")(compiler,dsh);
const {load} = require("./source-fixture.cjs")(compiler,dsh);
const {oracle} = require("./oracle.cjs");
const {Session,version,createToolResultMessage} = require("./journal-session.cjs")(compiler,dsh);
const {execute} = require("./waterfall-fixture.cjs")(compiler,dsh,createToolResultMessage);
const defs = ["open TrajectoryResultOrigin","open SlotReferences (Row)"];
const check = oracle(out,"TrajectoryOriginObservations","TrajectoryResultOrigin",defs);
const conversation = "client/ui-conversation/src/client/";
const trajectory = "client/ui-trajectory/src/client/";
function moduleValue(tree,name,imports={}) {
  const body = tree.statements.filter(x => !ts.isImportDeclaration(x) && !ts.isExportDeclaration(x));
  return load(body.map(x => x.getText()).join("\n"), name, imports);
}
const key = load(decl(read(conversation+"contract/conversation.ts"),"conversationContextKey").getText(),"conversationContextKey");
const trajectoryNode = moduleValue(read(trajectory+"trajectory-definition-common.ts"),"trajectoryNode");
const location = moduleValue(read(conversation+"conversation/location-index.ts"),"ConversationLocationIndex",{
  notifySubscribers: listeners => {for (const fn of listeners) fn();}
});
const Assembler = moduleValue(read(conversation+"conversation/assembler.ts"),"ConversationNodeAssembler",{
  conversationContextKey:key, ConversationLocationIndex:location
});
const view = moduleValue(read(trajectory+"trajectory-snapshot-builder.ts"),"exports.trajectoryViewDefinition",{
  COMPACTION_INTERRUPTED_ERROR:"interrupted"
});
const tool = moduleValue(loaded.tool,"trajectoryToolDefinition",{
  trajectoryNode, PartialArguments:{EMPTY:{},fromText:text=>({text})}
});
const projection = moduleValue(loaded.projection,"({toAssistantBlock,toAssistantBlocks})");
const assistant = moduleValue(loaded.assistant,"trajectoryAssistantDefinition",{
  ...projection, trajectoryNode, assistantStreamFirstTokenTime:() => undefined
});
const derive = moduleValue(loaded.layout,"deriveTrajectoryLayout",{
  formatElapsedSeconds:String,COMPACTION_INTERRUPTED_ERROR:"interrupted"
});
const q = JSON.stringify;
const list = xs => "["+xs.join(",")+"]";
const some = v => v===undefined ? "none" : "(some "+v+")";
let count=0;
function define(type,term) {
  const name="trajectoryOrigin"+(++count);
  defs.push("private def "+name+" : "+type+" := "+term);
  return name;
}
function build(events,mode) {
  const asm = new Assembler({entries:()=>[assistant,tool],fallbackEntry:()=>undefined},{entries:()=>[view]});
  asm.activateTarget("trajectory");
  const records=events.map(event=>({type:"event",event}));
  if(mode==="live") {
    for(const record of records) {asm.append(record);asm.flush();}
  } else asm.replaceWindow(records,events[0]?.seq>0);
  asm.flush();
  return asm.snapshot("trajectory");
}
function session() {
  const header={id:"local",version,createdAt:0,cwd:"/fixture",isSeeded:false};
  return Session.fromRestore(header.id,[],header,0,"detached");
}
function enter(s,turn,call) {
  s.append("turn/start",{turn});
  s.append("step/start",{turn,step:1});
  s.append("assistant/message",{turn,step:1,stream:[],message:{id:"m"+turn,role:"assistant",
    source:{provider:"local",model:"fixture"},content:[{type:"text",text:"check"},call]}},{surfaceOp:"append"});
}
function close(s,turn) {
  s.append("step/end",{turn,step:1});
  s.append("turn/end",{turn,reason:"completed"});
}
function callBlock(id,turn) {
  return {type:"tool-call",name:"status",id,arguments:JSON.stringify({sample:turn})};
}
async function returned(s,turn,id,failed=false) {
  const call=callBlock(id,turn);
  enter(s,turn,call);
  await execute({agent:{session:s},calls:[call],log:{turn,step:1},signal:new AbortController().signal},{
    executionMode:()=>({kind:"exclusive"}),prepare:async exec=>({kind:"dispatch",exec}),
    dispatch:async()=>({result:{isError:failed,content:[{type:"text",text:"record "+turn}],
      ...(failed ? {error:{message:"status unavailable",info:{name:"Error",code:"unavailable"}}} : {})}}),
    complete:async(_exec,slot)=>slot.result
  },()=>1);
  close(s,turn);
}
function payload(content,isError,error) {return q([content,isError===true,error??null]);}
function sourceRows(log) {
  return define("List (Row String)",list(log.map(e=>{
    const b=(id,name,raw)=>"⟨"+[id,name,raw].map(q).join(",")+"⟩";
    if(e.type==="tool/call") return ".call (0,"+e.seq+") "+b(e.data.callId,e.data.name,e.data.arguments);
    if(e.type!=="tool/result")return ".other";
    const [start]=e.sourceEventSeqs, original=log[start];
    assert.equal(original.type,"tool/call");assert.equal(original.data.callId,e.data.message.source.callId);
    return ".result (0,"+start+") "+b(e.data.message.source.callId,original.data.name,original.data.arguments)+
      " "+q(payload(e.data.message.content,e.data.message.isError,e.data.error))+" ["+some(start)+"]";
  })));
}
function stampOf(node,events) {
  if(Number.isSafeInteger(node.seq)){
    const event=events.find(e=>e.seq===node.seq);
    assert.equal(event?.type,"tool/result");
    assert.equal(event.data.message.source.callId,node.callId);
    return "(.result "+event.seq+")";
  }
  const end=events.find(e=>e.seq-0.8===node.seq);
  assert.ok(end && (end.type==="step/end" || end.type==="turn/end"));
  assert.equal(node.error.code,"interrupted");
  return "(.interrupted "+end.seq+")";
}
function observe(log,events,mode) {
  const snapshot=build(events,mode), journal=sourceRows(log);
  const results=snapshot.eventNodes.filter(n=>n.kind==="tool-result");
  const observedEntries=new Map(results.map(r=>[r,"⟨"+q(r.callId)+","+stampOf(r,events)+"⟩"]));
  const nodes=define("List (String × TrajectoryResultOrigin.Entry)",list(snapshot.eventNodes.map(n=>{
    const e=observedEntries.get(n)??'⟨"",.result 0⟩';
    return "("+q(n.kind)+","+e+")";
  })));
  const tree=derive({nodes:snapshot.eventNodes,runningCalls:snapshot.runningCalls,partial:snapshot.partial,
    requests:snapshot.requests,eventLocations:snapshot.eventLocations},key=>key);
  const cells=tree.flatMap(t=>t.groups.flatMap(g=>g.cells)).filter(c=>c.kind==="tool");
  for(const cell of cells) {
    const target="(pick "+q(cell.callId)+" (resultEntries "+nodes+"))";
    const row=results.find(r=>r.callId===cell.callId && r.seq===cell.resultSeq);
    if(cell.resultSeq!==undefined) assert.ok(row);
    const entry=observedEntries.get(row);
    check.observe("("+target+" == "+some(entry)+")",true);
    const start=Number.isSafeInteger(cell.resultSeq)?log[cell.resultSeq].sourceEventSeqs[0]:undefined;
    check.observe("("+target+".bind (source "+journal+") == "+some(start)+")",true);
    if(row) {
      assert.equal(cell.isError,row.isError);
      if(start!==undefined)assert.equal(cell.outputDetail,log[cell.resultSeq].data.message.content[0].text);
      else assert.equal(cell.outputDetail,"Interrupted: interrupted");
    }
  }
  // Independently replay the assembler's input matches before observing its
  // projected snapshot. Derive the boundary from the location of the start.
  const ids=new Set(events.filter(e=>e.type==="tool/call" || e.type==="tool/result")
    .map(e=>e.type==="tool/call"?e.data.callId:e.data.message.source.callId));
  const windows=new Map();
  for(const id of ids) {
    const matches=[], start=events.find(e=>e.type==="tool/call" && e.data.callId===id);
    for(const e of events) {
      if(e.type==="tool/call" && e.data.callId===id) matches.push(".start "+q(e.data.arguments));
      if(e.type==="tool/result" && e.data.message.source.callId===id) matches.push(".result "+e.seq);
    }
    const stepEnd=start && events.find(e=>e.type==="step/end" && e.data.turn===start.data.turn && e.data.step===start.data.step);
    const turnEnd=start && events.find(e=>e.type==="turn/end" && e.data.turn===start.data.turn);
    const term="((replay .empty "+list(matches)+").bind (fun c => projected c "+some(stepEnd?.seq)+" "+some(turnEnd?.seq)+"))";
    const window=define("Window","⟨"+q(id)+","+list(events.map(e=>e.seq))+","+
      some(stepEnd?.seq)+","+some(turnEnd?.seq)+"⟩");
    windows.set(id,window);
    const actual=results.find(r=>r.callId===id);
    const stamp=actual && stampOf(actual,events);
    const entry=actual && "⟨"+q(id)+","+stamp+"⟩";
    const output=actual && (Number.isSafeInteger(actual.seq)
      ? "(.recorded "+actual.seq+" "+q(payload(actual.content,actual.isError,actual.error))+")"
      : stamp);
    check.observe("(rootEntry "+journal+" "+window+" == "+some(entry)+")",true);
    check.observe("(rootDisplay "+journal+" "+window+" == "+some(output)+")",true);
    check.observe("("+term+" == "+some(actual && stampOf(actual,events))+")",true);
  }
  const resident=list(results.map(r=>windows.get(r.callId)));
  for(const cell of cells) {
    const row=results.find(r=>r.seq===cell.resultSeq && r.callId===cell.callId);
    const display=row && (Number.isSafeInteger(cell.resultSeq)
      ? "(.recorded "+cell.resultSeq+" "+q(payload(row.content,cell.isError,row.error))+")"
      : stampOf(row,events));
    check.observe("(output "+q(cell.callId)+" "+journal+" "+resident+" == "+some(display)+")",true);
  }
  return cells.length;
}
function checkBoundaries() {
  const upstream=load(decl(loaded.tool,"interruption").getText(),"interruption");
  for (const kind of ["unresolved","session","turn","step"]) {
    for (const stepStatus of ["unknown","open","closed"]) {
      for (const turnStatus of ["unknown","open","closed"]) {
        const ends = [[undefined,undefined],[5,undefined],[undefined,7],[5,7]];
        for (const [stepEnd,turnEnd] of ends) {
          const location={kind,step:{status:stepStatus,end:stepEnd===undefined?undefined:{seq:stepEnd}},
            turn:{status:turnStatus,end:turnEnd===undefined?undefined:{seq:turnEnd}}};
          const result=upstream({start:{location}});
          const term=["boundary",q(kind),q(stepStatus),q(turnStatus),some(stepEnd),some(turnEnd)].join(" ");
          check.observe("("+term+" == "+some(result?.seq)+")",true);
        }
      }
    }
  }
}
async function run(){
  checkBoundaries();
  const s=session();
  await returned(s,1,"first"); await returned(s,2,"second",true);
  const pending=callBlock("pending",3);
  enter(s,3,pending);
  s.append("tool/call",{turn:3,step:1,callId:pending.id,name:pending.name,arguments:pending.arguments});
  const open=s.snapshotEvents().slice();
  close(s,3);
  const log=s.snapshotEvents();
  let cells=0;
  for(const mode of ["live","reload"]) {
    for(const rows of [log,open,log.slice(0,-1)]) cells+=observe(log,rows,mode);
  }
  const turnOnly=session(), call=callBlock("closed-turn",1);
  enter(turnOnly,1,call);
  turnOnly.append("tool/call",{turn:1,step:1,callId:call.id,name:call.name,arguments:call.arguments});
  turnOnly.append("turn/end",{turn:1,reason:"interrupted"});
  const ended=turnOnly.snapshotEvents();
  for(const mode of ["live","reload"]) cells+=observe(ended,ended,mode);
  const secondResult=log.find(e=>e.type==="tool/result" && e.data.turn===2);
  cells+=observe(log,log.slice(secondResult.seq),"reload");
  assert.ok(cells>12);
  console.log("Trajectory result origins:",cells,"cells;",check.write(),"Lean observations");
}
run().catch(e=>{console.error(e);process.exitCode=1});
