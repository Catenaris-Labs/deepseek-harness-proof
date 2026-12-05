// Use real temporary files, Node's UTF-8 decoder, and the pinned SessionManager.open.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { StringDecoder } = require("node:string_decoder");
const [compiler, pi, out] = process.argv.slice(2);
const { source, api, load, declarations } = require("./pi-session-source.cjs")(compiler, pi);
const { literal, oracle } = require("./oracle.cjs");
const dir = fs.mkdtempSync(path.join(os.tmpdir(), "pi-open-"));
const file = path.join(dir, "session.jsonl");
const stamp = "2025-01-01T00:00:00.000Z";
const uuid = i => "ab"+String(i).padStart(6,"0")+"-0000-4000-8000-000000000000";
const decls = ["CURRENT_SESSION_VERSION","SESSION_READ_BUFFER_SIZE","SESSION_HEADER_READ_BUFFER_SIZE",
  "MAX_SESSION_HEADER_SCAN_BYTES","SessionHeaderScanLimitError","parseSessionEntryLine","loadEntriesFromFile",
  "parseSessionHeaderCandidate","readSessionHeader","getSessionHeaderCwd","getDefaultSessionDirPath",
  "generateId","migrateV1ToV2","migrateV2ToV3","migrateToCurrentVersion","SessionManager"];
let cap, draws, writes, repairs;
const { SessionManager, loadEntriesFromFile } = load(declarations(source,decls),
  "({SessionManager,loadEntriesFromFile})",{
    ...api, ...fs, StringDecoder, APP_NAME:"pi", normalizePath:path.normalize,resolvePath:path.resolve,
    getDefaultAgentDir:()=>dir, pathsEqual:(a,b)=>a===b, join:path.join,dirname:path.dirname,
    randomUUID:()=>uuid(draws++),createSessionId:()=>"fresh",
    Date:class extends Date {constructor(...args){super(...(args.length ? args : [stamp]));}},
    readSync:(fd,b,o,n,p)=>fs.readSync(fd,b,o,Math.min(n,cap),p),
    appendFileSync:(...args)=>{repairs++;return fs.appendFileSync(...args);},
    openSync:(name,flag)=>{if(flag==="w") writes++;return fs.openSync(name,flag);}
  });
const header = {type:"session",id:"local",cwd:"/work",version:3};
const message = (id,parentId,role,content) => ({type:"message",id,parentId,message:{role,content},timestamp:stamp});
const a = message("a",null,"user","你好 🌱");
const b = message("b","a","assistant",[{type:"text",text:"OK"}]);
const right = message("other","a","user","旁支");
const edit = {type:"context_edit",id:"edit",parentId:"b",targetId:"a",replacement:null};
const cp = {type:"compaction",id:"cut",parentId:"b",firstKeptEntryId:"a",tokensBefore:4,summary:"summary",timestamp:stamp};
const h1 = {type:"session",id:"legacy",cwd:"/work"};
const compact = (n,extra) => ({type:"compaction",summary:"old",tokensBefore:7,timestamp:stamp,firstKeptEntryIndex:n,...extra});
const lines = (...rows) => rows.map(r=>typeof r === "string" ? r : JSON.stringify(r)).join("\n");
const inputs = [null,""," ","false\nnull\n0\n\"\"","{","{}\n",lines("garbage",{type:"session",id:7}),
  lines(a,header),lines(header),lines(header,""),lines("bad",header,a,"","broken",b),lines(header,"bad",""),
  lines(header,a,b,"{\"type\":\"message\""),lines(header,a,"junk","",b,right),lines(header,a,b,right,edit),
  lines(header,a,b,cp),lines(header,a,b,right,edit,""),lines(header,a).replaceAll("\n","\r\n")+"\r",
  lines(h1,a,compact(1),compact(3),compact(5),message("forward",null,"hookMessage","legacy"),compact(-1)),
  lines({...h1,version:1},compact(2,{firstKeptEntryId:"old"}),{type:"label",targetId:"x",label:"L"},
    compact(0,{firstKeptEntryId:"header"}),compact(1.5),compact(99)),
  lines({...h1,version:2},message("legacy",null,"hookMessage","text")),
  lines({...header,version:4},a,b)];
const fresh = {type:"session",id:"fresh",version:3,timestamp:stamp,cwd:"/work"};
const json = v => "(json "+literal(JSON.stringify(v))+")";
// JSON-escaped line breaks are valid Lean escapes; keep individual physical chunks.
const chars = s => "("+JSON.stringify(s)+" : String).toList";
const defs = ["open PiDiskRecovery PiContextProjection Lean",
  "private def json (s : String) := (Json.parse s).toOption.getD .null",
  "private def uuid (i : Nat) : String := (["+Array.from({length:12},(_,i)=>literal(uuid(i))).join(",")+"] : List String)[i]?.getD \"\"",
  "private def millis (_ : String) : Json := toJson "+Date.parse(stamp),
  "private def fresh := "+json(fresh)];
const checks = oracle(out, "PiDiskObservations","PiDiskRecovery",defs);
function reset(input){fs.rmSync(file,{force:true});if(input!==null) fs.writeFileSync(file,input);repairs=0;writes=0;draws=0;}
function run(input, limit) {
  cap=limit;
  reset(input);
  const rows=loadEntriesFromFile(file);
  const repair=repairs===1;
  assert.ok(repairs<=1);
  if(input!==null) assert.equal(fs.readFileSync(file,"utf8"),input+(repair?"\n":""));
  reset(input);
  let state;
  try {
    const sm = SessionManager.open(file,dir,input===null||!rows.length ? "/work" : undefined);
    state={rows:sm.fileEntries,flushed:sm.flushed,rewrite:writes===1,projection:sm.buildSessionProjection()};
  } catch(e) {
    if(!String(e).includes("Session file is not a valid pi session:")) throw e;
    state=null;
  }
  assert.ok(writes<=1);
  assert.equal(repairs,Number(repair));
  if(writes) assert.equal(fs.readFileSync(file,"utf8"),state.rows.map(r=>JSON.stringify(r)+"\n").join(""));
  else if(input!==null) assert.equal(fs.readFileSync(file,"utf8"),input+(repair?"\n":""));
  else assert.equal(fs.existsSync(file),false);
  return {rows,repair,state};
}
try {
  let i=0;
  for(const input of inputs){
    const actual=run(input,Infinity);
    for(const cap of [1,7]) assert.deepEqual(run(input,cap),actual);
    const n="disk"+i++;
    // Character segments are independent of the Node byte-read schedules.
    const parts=Array.from(input??"").reduce((xs,c,j)=>{if(j%17===0) xs.push("");xs[xs.length-1]+=c;return xs;},[]);
    defs.push("private def "+n+"Parts : List (List Char) := ["+parts.map(chars).join(",")+"]");
    defs.push("private def "+n+" := finish jsonLine (chunks jsonLine "+n+"Parts)");
    defs.push("private def "+n+"Open := openRead "+(input!==null)+" "+Boolean(input?.length)+" fresh uuid "+n);
    checks.observe("("+n+".rows == ["+actual.rows.map(json).join(",")+"])",true);
    checks.observe(n+".appendLF",actual.repair);
    if(!actual.state){checks.observe(n+"Open.isNone",true);continue;}
    const s=actual.state;
    checks.observe("("+n+"Open == some ⟨["+s.rows.map(json).join(",")+"],"+s.flushed+","+s.rewrite+"⟩)",true);
    checks.observe("((recover jsonLine "+n+"Parts "+(input!==null)+" "+Boolean(input?.length)+
      " fresh uuid millis "+s.rows.length+").map asJson == some "+json(s.projection)+")",true);
  }
  // Cross the actual 1 MiB discovery and normal read limits without a mock limit.
  // Leading whitespace does not change the parsed session or any projected field.
  const small=lines(header,a,b);
  assert.deepEqual(run(" ".repeat(1024*1024+1)+small,Infinity),run(small,Infinity));
  console.log(checks.write()+" Pi disk comparisons generated from "+inputs.length+
    " file states, three byte-read schedules per state and one full-size discovery fallback.");
} finally {fs.rmSync(dir,{recursive:true,force:true});}
