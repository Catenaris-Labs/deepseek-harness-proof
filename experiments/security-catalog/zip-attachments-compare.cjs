// Run the pinned attachment collector, ZIP generator, file stream head and
// error classifiers. Every object lives in a per-case in-memory store.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {literal,oracle}=require("./oracle.cjs");
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const tree=file("session-query/session-log-export/src/archive.ts");
const names=["sessionLogZipEntries","attachmentRefsInArtifact","collectEventAttachmentRefs","collectAttachmentRefs",
  "headOf","isUnreadableReference","UNREADABLE_ATTACHMENT_CODES","MISSING_ATTACHMENTS_FILENAME","MEDIA_TYPE_EXTENSIONS",
  "mediaEntryPath","fileEntryPath","safeSessionIdSegment"];
const {session,sessionFormatLogFilename}=require("./session-format-fixture.cjs")(compiler,dsh);
const filename=load(declarations(tree,["SESSION_LOG_FILENAME"]),"SESSION_LOG_FILENAME",
  {sessionFormatLogFilename,SESSION_FORMAT_VERSION:session.SESSION_FORMAT_VERSION});
const {sessionLogZipEntries}=load(declarations(tree,names),"({sessionLogZipEntries})",{
  SESSION_LOG_FILENAME:filename,flushLiveSessionLog:async()=>{},
  readSessionLogText:async(s,id)=>s.get(id)
});
const defs=[
  "open ZipExport ZipAttachments Lean",
  'private def str (v : Option Json) := ((v.bind (fun j => j.getStr?.toOption)).getD "undefined")',
  'private def fld (r : ZipAttachments.Ref) (k : String) := str (r.value.getObjVal? k).toOption',
  'private def label (r : ZipAttachments.Ref) := [if r.kind == .image then "image" else "file", fld r "attachmentId", fld r "name", fld r "stamp"]',
  'private def path (r : ZipAttachments.Ref) := if r.kind == .image then "media/" ++ fld r "attachmentId" ++ ".png" else let digest := (fld r "attachmentId").dropPrefix "sha256:" |>.toString; "files/" ++ (digest.take 2).toString ++ "/" ++ digest ++ "/" ++ fld r "name"',
  'private def getObj (missing fatal : String) (r : ZipAttachments.Ref) : ObjectRead String := if fld r "stamp" = fatal then .failed else if fld r "stamp" = missing then .omitted ("missing " ++ missing) else .payload (fld r "stamp")',
  'private def parseRows (xs : List String) := xs.filterMap (fun line => (Json.parse line).toOption)',
  'private def fixtureRows : List ZipExport.Row := [⟨"root",none,0⟩,⟨"child",some "root",1⟩,⟨"other",none,2⟩]'
];
const check=oracle(out,"ZipAttachmentObservations","ZipAttachments",defs);
const block=(type,id,stamp,name)=>({type,attachment:{attachmentId:"sha256:"+id,stamp,...(type==="image"?{mediaType:"image/png"}:{name})}});
const img=block("image","aa","first"), updated=block("image","aa","last");
const fileA=block("file","bb","file-one","one"), fileB=block("file","bb","file-two","two");
const extra=block("image","cc","extra");
const direct=(type,content)=>({type,data:{content}});
const message=(type,content)=>({type,data:{message:{content}}});
const stream=[{type:"chunk",chunk:{type:"block-start",block:extra}},{type:"chunk",chunk:{type:"block-end",block:fileA}}];
const sets=[
  [direct("user/message",[img,fileA]),direct("tool/ptc-dispatch",[updated]),message("tool/result",[fileB])],
  [message("system/message",[img]),message("developer/message",[fileA]),message("team/message/queued",[extra])],
  [{type:"agent/inbox/spliced",data:{inserted:[null,{content:[img,updated]}]}},
   {type:"compaction/summary",data:{summary:[fileA],rawOutput:[fileB]}}],
  [{type:"assistant/message",data:{message:{content:[img]},stream}},{type:"assistant/attempt",data:{stream}}],
  [null,{type:"session/title",data:{content:[extra]}},direct("user/message",[null,[],{type:"text",attachment:extra.attachment}])]
];
let n=0;
async function observe(rows,desc,missing,fatal){
  const trace=[];
  const child=[direct("user/message",[fileB,updated])];
  const outside=[direct("user/message",[extra])];
  const raw=xs=>["", "invalid-json",...xs.map(x=>JSON.stringify(x))];
  const db=new Map([["root",raw(rows)],["child",raw(child)],["other",raw(outside)]]);
  const encoded=key=>"parseRows ["+db.get(key).map(literal).join(",")+"]";
  const texts=new Map([...db].map(([k,lines])=>[k,lines.join("\n")]));
  function read(kind,r){
    trace.push([kind,r.attachmentId,r.name??"undefined",r.stamp]);
    if(r.stamp===fatal) throw Error("fixture failure");
    if(r.stamp===missing) throw Object.assign(Error("missing "+missing),{code:"ATTACHMENT_NOT_FOUND"});
    return new TextEncoder().encode(r.stamp);
  }
  const deps={sessionPersistence:texts,sessionQuery:{traceSession:async key=>{
    assert.equal(key,"root");return {descendants:[{session:{header:{id:"child"}},descendants:[]}]};}},
    attachments:{readImage:async r=>({data:read("image",r)}),async *readFileStream(r){const data=read("file",r); yield data.slice(0,1);yield data.slice(1);}}};
  const logs=[],files=[];let manifest=[],failed=false;
  try {
    for await(const entry of sessionLogZipEntries(deps,texts.get("root"),"root",desc)){
      if(entry.content!==undefined){
        if(entry.path==="attachments-missing.txt") manifest=entry.content.trimEnd().split("\n").map(l=>l.split("\t"));
        else {const key=entry.path.startsWith("subagents/")?"child":"root";assert.equal(entry.content,texts.get(key));logs.push(key);}
      } else {
        const chunks=[];
        if(entry.data)chunks.push(entry.data);else for await(const part of entry.chunks)chunks.push(part);
        files.push([entry.path,Buffer.concat(chunks).toString()]);
      }
    }
  } catch(e){assert.equal(e.message,"fixture failure");failed=true;}
  const i=n++;
  defs.push('private def decode'+i+' (k : String) := if k = "root" then '+encoded("root")+' else if k = "child" then '+encoded("child")+' else '+encoded("other"));
  defs.push('private def observed'+i+' := archive (fun a b => decide (a.createdAt ≤ b.createdAt)) fixtureRows "root" '+desc+
    ' (fun k => .found k) decode'+i+' str path (getObj '+literal(missing)+' '+literal(fatal)+')');
  const obs="observed"+i, objects="("+obs+".2.getD ⟨[],[],true,[]⟩)";
  check.observe("("+obs+".1.entries.map Prod.snd).toArray",logs);
  check.observe("("+objects+".files.map (fun (p,v) => #[p,v])).toArray",files);
  check.observe(objects+".failed",failed);
  check.observe('(((missingManifest '+objects+').getD "").splitOn "\\n" |>.filter (· != "") |>.map (fun line => (line.splitOn "\\t").toArray)).toArray',manifest);
  check.observe('('+objects+'.reads.map (fun r => (label r).toArray)).toArray',trace);
}
(async()=>{
  for(const xs of sets)for(const desc of [false,true])
    for(const [missing,fatal] of [["-","-"],["last","-"],["file-one","-"],["-","file-two"],["first","last"]])
      await observe(xs,desc,missing,fatal);
  console.log("Recorded "+check.write()+" ZIP entry and attachment observations for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
