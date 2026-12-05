// Execute the GET route, lineage builder, entry generator and persistence
// read/close path. Substitute the compressor to inspect logical ZIP entries.
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {literal,oracle} = require("./oracle.cjs");
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const checks = oracle(out,"ZipObservations","ZipExport");
const archive = file("session-query/session-log-export/src/archive.ts");
const route = file("session-query/session-log-export/src/index.ts");
const tracing = file("session-query/session-query/src/tracing.ts");
class Missing extends Error {}
const collect = (tree,names,env) => load(declarations(tree,names),"({"+names.join(",")+"})",env);
const {traceSession} = collect(tracing,["traceSession","cloneRecord","buildDescendants"],{SessionQueryError:Missing});
const funcs = ["sessionLogExportDeps","flushLiveSessionLog","readSessionLogText","serializeSessionLog",
  "safeSessionIdSegment","sessionLogZipEntries","sessionLogZipFilename","attachmentRefsInArtifact","collectEventAttachmentRefs","collectAttachmentRefs"];
const {session,sessionFormatLogFilename}=require("./session-format-fixture.cjs")(compiler,dsh);
const filename=load(declarations(archive,["SESSION_LOG_FILENAME"]),"SESSION_LOG_FILENAME",
  {sessionFormatLogFilename,SESSION_FORMAT_VERSION:session.SESSION_FORMAT_VERSION});

const api=collect(archive,funcs,{SessionPersistenceNotFoundError:Missing,SESSION_LOG_FILENAME:filename});
const option=s=>s===null?"none":"(some "+literal(s)+")";
const rows=[
  ["root",null,2],["other",null,1],["late","root",8],["early","root",4],
  ["leaf","early",5],["side","other",1],["twin","root",8]
];
function stored(id,parent,ts,other) {
  const h={version:session.SESSION_FORMAT_VERSION,id,createdAt:ts,...(parent!==null?{parentSession:parent}:{}),isSeeded:false};
  const label=id==="other"||id==="side"?other+id:id;
  const events=[{type:"session/title",seq:0,time:ts,data:{title:label}}];
  return {header:h,events,content:JSON.stringify({type:"session",...h,delegationDepth:0})+"\n"+JSON.stringify(events[0])+"\n"};
}
const order='(fun a b : ZipExport.Row => decide (a.createdAt < b.createdAt ∨ (a.createdAt = b.createdAt ∧ a.id ≤ b.id)))';
async function compare(records,id,flag,problem,other) {
  const db=new Map(records.map(([i,p,t])=>[i,stored(i,p,t,other)]));
  const requested=[],opened=[],closed=[],entries=[];
  let params;
  const deps={
    sessions:{get:i=>({id:i}),flush:async s=>{requested.push(s.id);}},
    sessionQuery:{traceSession:async i=>traceSession([...db.values()].map(({header})=>({header})),i)},
    sessionPersistence:{open:async(i,mode)=>{
      assert.equal(mode,"read");opened.push(i);
      if(problem===i+":missing"||!db.has(i)) throw new Missing();
      const data=db.get(i);
      return {header:data.header,read:async(start,end)=>{assert.equal(start,0);assert.equal(end,undefined);
        if(problem===i+":failed") throw Error("fixture unavailable");
        return {events:data.events};},close:async()=>{closed.push(i);}};
    }},attachments:{}
  };
  const get=collect(route,["sessionLogExportResponse"],{...api,brandString:x=>x,
    streamSessionLogZip:(...args)=>{params=args;return null;}}).sessionLogExportResponse;
  const url=new URL("https://local.invalid/archive");
  if(id!==null) url.searchParams.set("sessionId",id);
  if(flag!==null) url.searchParams.set("includeDescendants",flag);
  const response=await get({get:k=>deps[k]},new Request(url),0);
  let stopped=response.status!==200;
  if(params){
    const [ready,root,key,desc,,signal]=params;
    try {
      for await(const e of api.sessionLogZipEntries(ready,root,key,desc,signal)) {
        const i=JSON.parse(e.content.split("\n")[0]).id;
        assert.equal(e.content,db.get(i).content);
        assert.equal(e.path,entries.length?"subagents/"+i+"/"+filename:filename);
        entries.push(i);
      }
    } catch(err) {
      assert.ok(problem && (err.message.includes("has no stored log")||err.message==="fixture unavailable"),String(err));
      stopped=true;
    }
  }
  assert.deepEqual(opened,requested);
  assert.deepEqual(closed,opened.filter(i=>db.has(i)&&problem!==i+":missing"));
  const rowsTerm="["+records.map(([i,p,t])=>"⟨"+literal(i)+","+option(p)+","+t+"⟩").join(",")+"]";
  const plan="(ZipExport.selection "+option(id)+" "+option(flag)+" "+order+" "+rowsTerm+")";
  const observed=problem?.split(":")??[];
  const lookup="(fun k => if k = "+literal(observed[0]??"")+" then "+(observed[1]==="failed"?".failed":".missing")+
    " else if (["+[...db.keys()].map(literal).join(",")+"] : List String).contains k then .found k else .missing)";
  const prefix="(ZipExport.readLogs "+lookup+" ("+plan+'.getD []))';
  checks.observe(plan+".isSome",response.status!==400);
  checks.observe(prefix+".reads.toArray",opened);
  checks.observe("("+prefix+".entries.map Prod.snd).toArray",entries);
  checks.observe("("+plan+".isNone || "+prefix+".stopped)",stopped);
}
(async()=>{
  for(const flag of [null,"false","true","", "unknown"])for(const id of [null,"","root","early","other","absent"])
    await compare(rows,id,flag,null,"v1");
  for(const data of [rows,[...rows].reverse(),rows.filter(r=>r[0]!=="other"&&r[0]!=="side")])
    for(const issue of [null,"early:missing","leaf:failed","root:missing","root:failed","side:failed"])
      for(const flag of [null,"true"])await compare(data,"root",flag,issue,"v2");
  console.log("Recorded "+checks.write()+" ZIP route and lineage observations for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
