// Persistent SessionManager entry points with filesystem calls recorded in memory.
const assert = require("node:assert/strict");
const path = require("node:path");
const [compiler,pi,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,pi);
const {literal,oracle} = require("./oracle.cjs");
const tree = file("coding-agent/src/core/session-manager.ts");
const moduleNames = ["createBranchedSession","getBranch","getSessionDir","_buildIndex","_hasConversation","_rewriteFile"];
const defs = ["open PiBranchFile Lean", "private def json (s : String) := (Json.parse s).toOption.getD .null"];
const checks = oracle(out,"PiBranchObservations","PiBranchFile",defs);
const json = v => "(json "+literal(JSON.stringify(v))+")";
const list = xs => "["+xs.join(",")+"]";
const row = (id,parentId,type,fields={}) => ({id,parentId,type,timestamp:"t-"+id,...fields});
const label = (id,parent,targetId,text) => row(id,parent,"label",{targetId,label:text});
const head = {type:"session",id:"source",cwd:"/work",version:3,timestamp:"original"};
const a = row("a",null,"message",{message:{role:"user",content:"root"}});
const b = row("b","a","custom",{data:{note:"opaque"},customType:"fixture"});
const left = label("left","a","a","first");
const chosen = row("cut","left","compaction",{firstKeptEntryId:"left",tokensBefore:8,summary:"chosen"});
const other = row("other","a","message",{message:{role:"assistant",content:"other branch"}});
const fixtures = [
  [[],["absent"]],
  [[row("cfg",null,"thinking_level_change",{thinkingLevel:"high"})],["cfg","missing"]],
  [[a,b,other],["b","a","other","missing"]],
  [[a,left,chosen,other,label("right","other","a","outside edit"),label("external","right","other","only outside")],["cut","left","other","external"]],
  [[a,left,chosen,label("update","cut","cut","keep"),label("clear","update","a",""),label("again","clear","a","back")],["again","cut","a"]],
  [[row("first",null,"label",{targetId:"unused",label:"ghost"})],["first"]],
  [[a,row("self","a","compaction",{firstKeptEntryId:"self"}),row("next","self","compaction",{firstKeptEntryId:"a"})],["self","next"]],
  [[a,label("l1","a","a","A"),label("l2","l1","a","B"),row("c","l2","compaction",{firstKeptEntryId:"l1"}),row("d","c","compaction",{firstKeptEntryId:"l2"})],["c","d"]]
];
const clock = "2025-04-01T12:00:00.000Z";
const parentFile = "/sessions/parent.jsonl";
let runs = 0;
for(const [entries,leaves] of fixtures) for(const leaf of leaves) {
  const rows = [head,...entries];
  const writes = [], opens = [], closes = [];
  let attempt = 0;
  const generateId = load(declarations(tree,["generateId"]),"generateId",{
    randomUUID:()=> "n"+String(++attempt).padStart(7,"0")+"-fixture"
  });
  const Session = methods(tree,moduleNames,{
    CURRENT_SESSION_VERSION:3, createSessionId:()=>"child", generateId,
    Date:class extends Date { constructor(){super(clock);} },
    join:path.posix.join, dirname:path.posix.dirname, mkdirSync:()=>{},
    openSync:(name,mode)=>{opens.push([name,mode]);return 7;},
    writeFileSync:(fd,line)=>{assert.equal(fd,7);writes.push(JSON.parse(line));},
    closeSync:fd=>closes.push(fd)
  });
  const s = Object.assign(new Session(),{fileEntries:rows,persist:true,flushed:true,sessionFile:parentFile,
    sessionDir:"/sessions",cwd:"/work",byId:new Map(),labelsById:new Map(),labelTimestampsById:new Map()});
  s._buildIndex();
  const name = "file"+runs++;
  defs.push("private def "+name+"Rows : List Json := "+list(rows.map(json)));
  // The model receives only the entropy sample sequence, independently of actual emitted labels.
  const entropy = Array.from({length:entries.length+1},(_,i)=>literal("n"+String(i+1).padStart(7,"0")));
  defs.push("private def "+name+"Context : Context := ⟨\"/work\","+literal(parentFile)+","+literal(clock)+",\"child\",fun i _ => ("+list(entropy)+" : List String)[i]?.getD \"\"⟩");
  const source = name+"Rows";
  defs.push("private def "+name+" := create "+name+"Context ("+source+".foldl indexEntry (fun _ => none)) "+rows.length+" "+literal(leaf)+" ("+source+".foldl indexLabel [])");
  if(!s.byId.has(leaf)) {
    assert.throws(()=>s.createBranchedSession(leaf),new RegExp("Entry "+leaf+" not found"));
    checks.observe(name+".isSome",false);
    assert.deepEqual(opens,[]);
    continue;
  }
  const dest = s.createBranchedSession(leaf);
  assert.equal(dest,"/sessions/2025-04-01T12-00-00-000Z_child.jsonl");
  checks.observe(name+".isSome",true);
  checks.observe("("+name+".map (·.rows) == some "+list(s.fileEntries.map(json))+")",true);
  checks.observe("("+name+".map (·.flushed) == some "+s.flushed+")",true);
  checks.observe("("+name+".map (fun f => if f.flushed then f.rows else []) == some "+list(writes.map(json))+")",true);
  assert.deepEqual(opens,s.flushed ? [[dest,"w"]] : []);
  assert.deepEqual(closes,s.flushed ? [7] : []);
}
console.log("Recorded "+checks.write()+" Pi persistent branch observations across "+runs+" fork requests.");
