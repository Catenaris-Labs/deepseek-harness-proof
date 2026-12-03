// Compare the independent one-ID replay against real recovered messages, then
// compare the whole interrupted-turn suffix (including order, seqs and metadata).
const [compiler,dsh,out] = process.argv.slice(2);
const {literal,oracle} = require("./oracle.cjs");
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const tree = file("core/session/src/repair.ts");
const tracker = tree.statements.find(node=>node.name?.text === "ToolCallRecovery").getText();
const deps = ["CLOSER_TEXT","TOOL_OUTCOME_UNKNOWN","TOOL_NOT_STARTED","openTurnClosers","interruptedInboxRestores","interruptedTurnClosers"];
const {ToolCallRecovery,interruptedTurnClosers} = load(declarations(tree,deps)+"\n"+tracker,
  "({ToolCallRecovery,interruptedTurnClosers})",{SessionSeq:n=>n,brandString:s=>s,deepFreeze:Object.freeze});
const definitions = [
  "open HarnessSecurity HarnessSecurity.Fork HarnessSecurity.RecoveryKeys Lean",
  "private def parseFixture (s : String) := (Json.parse s).toOption.getD .null",
  'private def fields (c : Call) : Array String := #[c.id,toString c.turn,toString c.step,(c.started.map toString).getD "absent"]'
];
const check = oracle(out,"RecoveryKeyObservations","RecoveryKeys",definitions);
const json = obj=>"parseFixture "+literal(JSON.stringify(obj));
const event = (type,data,extra={})=>({type,data,...extra});
const begin = event("turn/start",{turn:1});
const step = n=>event("step/start",{turn:1,step:n});
const assistant = (n,ids)=>event("assistant/message",{turn:1,step:n,message:{
  content:[{type:"text",text:"fixture"},...ids.map(id=>({type:"tool-call",id,name:"fixture",arguments:"{}"}))]
}},{surfaceOp:"append"});
const start = (id,n)=>event("tool/call",{callId:id,turn:1,step:n,name:"fixture",arguments:"{}"});
const result = (id,n,source)=>event("tool/result",{turn:1,step:n,message:{
  role:"tool",toolCallId:id,source:{kind:"tool",callId:id},content:[],isError:false
}},{surfaceOp:"append",sourceEventSeqs:[source]});
const unrelated = event("session/title",{title:"fixture"});
const traces = [
  [begin,step(1),assistant(1,["p","q"]),start("p",1),start("q",1),unrelated,result("p",1,3),
    event("step/end",{turn:1,step:1}),step(2),assistant(2,["q"]),start("q",2),event("turn/end",{turn:1})],
  [begin,step(1),assistant(1,["p","p","q"]),start("p",1),unrelated,start("p",1),start("q",1)],
  [begin,step(1),assistant(1,["q","p"]),start("q",1),assistant(1,["p","q"]),unrelated],
  [begin,step(1),assistant(1,[]),unrelated,event("step/end",{turn:1,step:1}),step(2),
    assistant(2,["p"]),start("p",2),result("p",2,7)]
];
for (const [t,trace] of traces.entries()) {
  const events=trace.map((row,seq)=>({...row,seq,time:seq+100}));
  const history="history"+t;
  definitions.push("private def "+history+" : List Json := ["+events.map(json).join(",")+"]");
  const tracker=new ToolCallRecovery();
  for (let length=0;length<=events.length;length++) {
    if (length) tracker.observe(events[length-1]);
    const prefix="("+history+".take "+length+")", rows=tracker.results();
    for (const id of ["p","q","absent"]) {
      const selected=rows.filter(r=>r.data.message.toolCallId===id);
      check.observe("(("+prefix+".foldl (advance "+literal(id)+") none).toList.map fields).toArray",
        selected.map(r=>[id,String(r.data.turn),String(r.data.step),String(r.sourceEventSeqs?.[0]??"absent")]));
    }
    const actual=interruptedTurnClosers(events.slice(0,length));
    check.observe("(ColdRestore.repair "+prefix+" == some (["+actual.map(json).join(",")+"] : List Json))",true);
  }
}
console.log("Recorded "+check.write()+" recovery-table and complete repair observations.");
