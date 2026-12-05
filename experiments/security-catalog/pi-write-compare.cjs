// Exercise pinned SessionManager methods against real temporary JSONL files.
const assert = require("node:assert/strict");
const fs = require("node:fs"), os = require("node:os"), path = require("node:path");
const {StringDecoder} = require("node:string_decoder");
const [compiler,pi,out] = process.argv.slice(2);
const {source,api,load,declarations,methods} = require("./pi-session-source.cjs")(compiler,pi);
const {transcript} = require("./pi-compaction-source.cjs")(compiler,pi);
const {oracle,literal} = require("./oracle.cjs");
const dir = fs.mkdtempSync(path.join(os.tmpdir(),"pi-checkpoint-write-"));
const stamp = "2025-04-02T00:00:00.000Z", now = Date.parse(stamp);
const hdr = {type:"session",id:"local",version:3,cwd:"/work",timestamp:stamp};
const defs = ["open PiSessionWrite PiDiskRecovery PiContextProjection PiBranchFile Lean Fork",
  "private def json (s : String) : Json := (Json.parse s).toOption.getD .null",
  "private def initial (rows : List Json) (leaf : Option String) (flushed : Bool) : PiSessionWrite.Session := ⟨rows,rows.foldl indexEntry (fun _ => none),leaf,flushed⟩",
  "private def observeState (s : PiSessionWrite.Session) (keys : List String) := toJson [toJson s.rows,toJson s.leaf,toJson s.flushed,toJson (keys.map s.index)]"];
const checks = oracle(out,"PiWriteObservations","PiSessionWrite",defs);
const json = v => "(json "+literal(JSON.stringify(v))+")";
const rows = xs => "["+xs.map(json).join(",")+"]";
const strOpt = x => x==null?"none":"(some "+literal(x)+")";
const objOpt = x => x===undefined?"none":"(some "+json(x)+")";
const reader = load(declarations(source,["SESSION_READ_BUFFER_SIZE","parseSessionEntryLine","loadEntriesFromFile"]),
  "loadEntriesFromFile",{...fs,StringDecoder,normalizePath:path.normalize});
let destination, fault, requested, writes, candidate;
function call(name, fn, args) {
  requested.push(name);
  if(name==="write" || name==="append")writes.push(JSON.parse(args[1]));
  if(name===fault) {
    fault=undefined;
    if(name==="close")fn(...args);
    throw Error("synthetic I/O failure");
  }
  return fn(...args);
}
const Manager = methods(source,["appendCompaction","_appendEntry","_persist","_hasConversation","getEntries",
  "buildSessionProjection","_buildIndex","branch","resetLeaf"],{...api,...transcript,generateId:()=>candidate,dirname:path.dirname,
    Date:class extends Date {constructor(...args){super(...(args.length?args:[stamp]));}},
    mkdirSync:(...a)=>call("mkdir",fs.mkdirSync,a),openSync:(...a)=>call("open",fs.openSync,a),
    writeFileSync:(...a)=>call("write",fs.writeFileSync,a),closeSync:(...a)=>call("close",fs.closeSync,a),
    appendFileSync:(...a)=>call("append",fs.appendFileSync,a)});
const msg=(role,content)=>({type:"message",message:{role,content,timestamp:1}});
const user=msg("user","早上好 🌱"),assistant=msg("assistant",[{type:"text",text:"answer"}]);
const system=msg("system","system instruction");
const files={readFiles:["a"],modifiedFiles:["b"]};
const cp=(kept,details,usage,fromHook)=>({checkpoint:true,kept,details,usage,fromHook});
const check=cp(null,files,{input:2},false);
let count=0,failed=0,reads=0;
function sequence(name,actions,{enabled=true,hasFile=true}={}) {
  destination=path.join(dir,name+".jsonl");
  const sm=Object.assign(new Manager(),{fileEntries:[hdr],leafId:null,byId:new Map(),persist:enabled,
    flushed:false,sessionFile:hasFile?destination:undefined});
  for(const [i,action] of actions.entries()) {
    if(action.branch)sm.branch(action.branch);
    if(action.reset)sm.resetLeaf();
    const input=action.value??action, old=[...sm.fileEntries], leaf=sm.leafId, flushed=sm.flushed;
    const prior=fs.existsSync(destination)?reader(destination):undefined;
    const base="state"+count, row="row"+count;
    defs.push("private def "+base+" := initial "+rows(old)+" "+strOpt(leaf)+" "+flushed);
    candidate="row-"+i;fault=action.fail;requested=[];writes=[];
    if(input.checkpoint) {
      const derived="derived"+count;
      defs.push("private def "+derived+" := fromLeaf (fun _ => toJson ("+now+" : Nat)) "+old.length+" "+base+" "+
        literal(candidate)+" "+literal(stamp)+' "checkpoint" '+strOpt(input.kept)+" 17 "+
        objOpt(input.details)+" "+objOpt(input.usage)+" "+objOpt(input.fromHook));
      checks.observe(derived+".isSome",true);
      defs.push("private def "+row+" := "+derived+".getD .null");
    } else {
      defs.push("private def "+row+" := "+json({...input,id:candidate,parentId:leaf,timestamp:stamp}));
    }
    let ok=true;
    try {
      if(input.checkpoint)assert.equal(sm.appendCompaction("checkpoint",input.kept,17,input.details,input.fromHook,input.usage),candidate);
      else sm._appendEntry({...input,id:candidate,parentId:leaf,timestamp:stamp});
    } catch(e) {assert.equal(e.message,"synthetic I/O failure");ok=false;failed++;}
    assert.equal(ok,!action.fail);
    const mode=requested.includes("mkdir")?"create":requested.includes("append")?"append":"skip";
    const plan="(plan "+enabled+" "+hasFile+" "+base+" "+row+")";
    checks.observe("("+plan+" == ."+mode+")",true);
    const state="(settle "+base+" "+row+" "+plan+" "+ok+")";
    const keys=[...new Set([...old.map(e=>e.id),candidate,"unused"])];
    const view=[sm.fileEntries,sm.leafId,sm.flushed,keys.map(k=>sm.byId.get(k)??null)];
    checks.observe("(observeState "+state+".1 ["+keys.map(literal).join(",")+"] == "+json(view)+")",true);
    checks.observe(state+".2",ok);
    if(ok){
      const disk=fs.existsSync(destination)?reader(destination):undefined;
      const oldTerm=prior?"(some "+rows(prior)+")":"none";
      checks.observe("((written "+oldTerm+" "+base+" "+row+" "+plan+").map toJson == "+objOpt(disk)+")",true);
      const issued=mode==="create"?["mkdir","open",...sm.fileEntries.map(()=>"write"),"close"]:mode==="append"?["append"]:[];
      assert.deepEqual(requested,issued);
      assert.deepEqual(writes,mode==="create"?JSON.parse(JSON.stringify(sm.fileEntries)):mode==="append"?[JSON.parse(JSON.stringify(sm.fileEntries.at(-1)))]:[]);
      if(disk) {
        const reopened=Object.assign(new Manager(),{fileEntries:disk,byId:new Map(),labelsById:new Map(),labelTimestampsById:new Map()});
        reopened._buildIndex();
        const physical=fs.readFileSync(destination,"utf8");
        const chunks=Array.from(physical).reduce((parts,c,i)=>{
          if(i%31===0)parts.push("");parts[parts.length-1]+=c;return parts;
        },[]);
        const term="(recover jsonLine ["+chunks.map(s=>"("+JSON.stringify(s)+" : String).toList").join(",")+
          "] true true .null (fun _ => \"unused\") (fun _ => toJson ("+now+" : Nat)) "+disk.length+")";
        checks.observe("("+term+".map asJson == some "+json(reopened.buildSessionProjection())+")",true);
        reads++;
      }
    }
    count++;
  }
}
try{
  sequence("default",[system,check,user,cp("row-2"),assistant,cp("",null,undefined,true)]);
  sequence("branch",[user,system,{value:check,branch:"row-0"},{value:check,reset:true}]);
  sequence("first-assistant",[assistant,check]);
  sequence("memory",[user,check],{enabled:false});
  sequence("no-path",[user,check],{hasFile:false});
  for(const err of ["mkdir","open","write","close"])sequence("initial-"+err,[system,{value:user,fail:err}]);
  sequence("later-failure",[user,{value:check,fail:"append"},check]);
  console.log(checks.write()+" Pi session-write comparisons over "+count+" append operations, "+failed+
    " filesystem errors and "+reads+" successful cold reads.");
}finally{fs.rmSync(dir,{recursive:true,force:true});}
