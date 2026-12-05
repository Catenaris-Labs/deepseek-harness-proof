// Each child owns one attempt on a fresh temporary index. At a selected
// filesystem boundary the child exits immediately, bypassing JS finally.
// The parent reopens the target through an independent stock index instance.
const assert = require("node:assert/strict");
const crypto = require("node:crypto");
const fs = require("node:fs/promises");
const path = require("node:path");
const {spawnSync} = require("node:child_process");
const {setTimeout:wait} = require("node:timers/promises");
const {oracle,literal} = require("./oracle.cjs");
const [compiler,dsh,out,role,fileName,operation,stage] = process.argv.slice(2);
const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const body = p => file(p).statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
const atomicCode = body("util/atomic-write/src/index.ts");
const indexCode = body("llm/llm-deepseek/src/upload-index.ts");
const llm=name=>"llm/llm-deepseek/src/"+name+".ts";
function declValue(p,name,bindings={}){return load(declarations(file(p),[name]),name,bindings);}
const baseURL=declValue(llm("config"),"PUBLIC_BASE_URL");
const messagesApiRoot=declValue(llm("messages-api"),"messagesApiRoot");
const serializeAuthHeaders=declValue(llm("auth-headers"),"serializeAuthHeaders");
const deepSeekFileScope=declValue(llm("upload-index"),"deepSeekFileScope",{createHash:crypto.createHash,brandString:s=>s});
const headers={"x-api-key":"fixture"};
const scope=deepSeekFileScope(messagesApiRoot(baseURL),serializeAuthHeaders(headers)),variant="sha256:"+"b".repeat(64);
const row = (id,created) => ({scope,variantId:variant,attachmentId:variant,fileId:id,bytes:3,
  createdAt:created*1000,expiresAt:(created+3600)*1000});
const old=row("old",0), next=row("next",3600), late=old.expiresAt;
const CUT_EXIT=72;

function indexAt(filename,io={}) {
  const atomic=load(atomicCode,"({writeFileAtomic,withFileLock})",
    {...fs,...crypto,dirname:path.dirname,wait,HarnessError:Error,...io});
  const Index=load(indexCode,"DeepSeekUploadIndex",{...fs,...atomic,dirname:path.dirname,join:path.join,brandString:s=>s});
  return new Index(filename);
}
const injected=()=>Object.assign(new Error("fixture filesystem error"),{code:"EIO"});
async function child() {
  let renames=0;
  const io={
    async writeFile(name,data,options) {
      if(name.endsWith(".tmp")){
        assert.equal(options.flag,"wx");assert.equal(options.mode,0o600);
        if(stage==="beforeWrite")process.exit(CUT_EXIT);
        if(stage==="writeError")throw injected();
        if(stage==="partialTemp"){
          const bytes=Buffer.from(data);
          await fs.writeFile(name,bytes.subarray(0,Math.floor(bytes.length/2)),options);
          process.exit(CUT_EXIT);
        }
        await fs.writeFile(name,data,options);
        if(stage==="afterWrite")process.exit(CUT_EXIT);
        return;
      }
      if(name===fileName+".lock" && stage==="lockError")throw injected();
      return fs.writeFile(name,data,options);
    },
    async rename(from,to) {
      assert.equal(to,fileName);assert.equal(path.dirname(from),path.dirname(to));
      if(stage==="renameError")throw injected();
      await fs.rename(from,to);renames++;
      if(stage==="afterRename")process.exit(CUT_EXIT);
    },
    async rm(name,options) {
      if(name===fileName+".lock"){
        if(stage==="beforeUnlock")process.exit(CUT_EXIT);
        if(stage==="unlockError")throw injected();
      }
      await fs.rm(name,options);
      if(name===fileName+".lock" && stage==="afterUnlock")process.exit(CUT_EXIT);
    }
  };
  const db=indexAt(fileName,io);
  let reply;
  try {
    if(operation==="clear"||operation==="noClear"){
      await db.clear(operation==="clear"?scope:"f".repeat(64));reply="done";
    }else if(operation==="invalidate"||operation==="stale"){
      await db.remove(scope,[{variantId:variant,fileId:operation==="invalidate"?old.fileId:"previous"}]);reply="done";
    }else{
      const result=await db.commit(next,operation==="duplicate"?0:late,0);
      reply=(result.accepted?"accepted ":"existing ")+result.record.fileId;
    }
  }catch(e){assert.equal(e.code,"EIO");reply="failed";}
  process.stdout.write(JSON.stringify({reply,renames}));
}

function messageReader(){
  class LlmError extends Error {constructor(message,code){super(message);this.code=code;}}
  const api=load(body(llm("files-api")),"({DeepSeekFilesClient,DeepSeekFilesError,isFilesQuotaError})",
    {messagesApiRoot,LlmError,MESSAGES_FILES_BETA:"files-api-2025-04-14",attributionHeaders:()=>({}),retryAfterMs:()=>undefined});
  const Store=load(body(llm("file-store")),"DeepSeekFileStore",{...api,messagesApiRoot,serializeAuthHeaders,deepSeekFileScope,LlmError});
  const RequestFiles=load(body(llm("request-files")),"RequestFiles",{deadline:signal=>({signal,[Symbol.dispose](){}}),FILES_API_TIMEOUT:"timeout"});
  const serialize=load(body(llm("serialize")),"serialize",{LlmError,requestImageHandleText:()=>"image"});
  return async (index,expectHit)=>{
    let sends=0;
    const store=new Store({index,now:()=>0,fetch:async()=>{sends++;return Response.json({},{status:503});}});
    const conn={baseURL,headers,models:[],defaults:{thinking:"disabled"},maxTokens:5};
    const policy={expiresAfterSeconds:3600,refreshMarginSeconds:0,uploadMaxRetries:0,uploadConcurrency:1,uploadTimeoutMs:10000};
    const files=new RequestFiles(store,conn,policy,new AbortController().signal,()=>{});
    const attachment={attachmentId:variant},images=new Map([[variant,{attachment,variantId:variant,bytes:3,
      data:Uint8Array.of(1,2,3),mediaType:"image/png"}]]);
    if(!expectHit){
      await assert.rejects(files.resolveAll(images),e=>e.name==="FileResolutionFailure"&&e.cause?.code==="SERVER");
      assert.equal(sends,1);return "";
    }
    const ids=await files.resolveAll(images);
    assert.equal(sends,0);
    const output=serialize({model:"fixture",reasoningEffort:"off"},conn,[{role:"user",content:[{type:"image",attachment}]}],
      images,()=>({}),undefined,ids);
    return output.messages[0].content.find(b=>b.type==="image").source.file_id;
  };
}

async function compare() {
  const root=await fs.mkdtemp(path.join(path.resolve(out),"upload-storage-"));
  const readMessage=messageReader();
  const defs=[`open UploadIndex UploadStorage SecretFile
private def digest (s : String) := if s = inferenceApiRoot ++ String.singleton (Char.ofNat 0) ++
  headerText [("x-api-key","fixture")] then ${literal(scope)} else ""
private def grant : Authorization.Reply Authorization.Issued := .grant ⟨⟨"","","",""⟩,[("x-api-key","fixture")]⟩
private def variant := ${literal(variant)}
private def exchange (id : String) (created : Int) : Post :=
  ⟨[("x-api-key","fixture")],variant,⟨#[1,2,3],.png,"image.png",some 3600⟩,
    some ⟨some id,true,true,some 3,some created,some "image.png"⟩⟩
private def entropy : Entropy := ⟨[0,0,0,0,0,0],rfl⟩
private def host (creates renames : Bool) : Host :=
  ⟨true,some entropy,creates,false,(fun _ => if renames then none else some "EIO"),true⟩
private def attempt (act : Action) (h : Host) (exit : Exit) : Attempt :=
  ⟨act,true,"parent","index",some "rendered",h,exit⟩
private def seed := attempt (.post (exchange "old" 0) 0 0) (host true true) .returned
private def showReply : Option UploadStorage.Reply → String
  | none => "failed" | some .done => "done"
  | some (.file r accepted) => (if accepted then "accepted " else "existing ") ++ r.file
private def ids (rs : List Row) := (rs.map Row.file).toArray`];
  const oracleFile=oracle(out,"UploadStorageObservations","UploadStorage",defs);
  const cases=[
    ...["commit","first"].flatMap(op=>["beforeWrite","partialTemp","afterWrite","afterRename","beforeUnlock","afterUnlock","writeError","renameError","unlockError","lockError","complete"].map(s=>[op,s])),
    ...["clear","invalidate"].flatMap(op=>["afterWrite","afterRename","unlockError","complete"].map(s=>[op,s])),
    ...["duplicate","noClear","stale"].flatMap(op=>["beforeUnlock","unlockError","complete"].map(s=>[op,s]))
  ];
  let exits=0;
  for(const [index,[op,where]] of cases.entries()){
    const target=path.join(root,String(index),"index.json"), db=indexAt(target);
    const seeded=op!=="first";
    if(seeded)await db.commit(old,0,0);
    const result=spawnSync(process.execPath,[__filename,compiler,dsh,out,"child",target,op,where],
      {encoding:"utf8",timeout:12000});
    if(result.error)throw result.error;
    const cuts={beforeWrite:1,partialTemp:1,afterWrite:2,afterRename:3,beforeUnlock:3,afterUnlock:3};
    const stopped=Object.hasOwn(cuts,where);
    assert.equal(result.status,stopped?CUT_EXIT:0,result.stderr);
    if(stopped)exits++;
    const bytes=await fs.readFile(target,"utf8").catch(e=>{if(e.code==="ENOENT")return null;throw e;});
    const seen=bytes===null?[]:JSON.parse(bytes).records;
    if(bytes===null)assert.equal(seeded,false);
    const newReader=indexAt(target);
    const reopened=await newReader.get(scope,variant,0,0);
    assert.deepEqual(seen,reopened?[reopened]:[]);
    const outcome=stopped?{reply:"failed"}:JSON.parse(result.stdout);
    const published=seeded?(seen.length!==1||seen[0].fileId!==old.fileId):bytes!==null;
    if(!stopped)assert.equal(outcome.renames,published?1:0);
    if(where==="partialTemp"||where==="afterWrite"){
      const temps=(await fs.readdir(path.dirname(target))).filter(p=>p.endsWith(".tmp"));
      assert.equal(temps.length,1);
      const tmp=await fs.readFile(path.join(path.dirname(target),temps[0]),"utf8");
      if(where==="partialTemp")assert.throws(()=>JSON.parse(tmp),SyntaxError);
      else assert.ok(Array.isArray(JSON.parse(tmp).records));
    }
    const act=op==="clear"||op==="noClear"?".clear "+literal(op==="clear"?scope:"f".repeat(64)):
      op==="invalidate"||op==="stale"?".invalidate "+literal(scope)+" [(variant,"+literal(op==="invalidate"?old.fileId:"previous")+")]":
        '.post (exchange "next" 3600) '+(op==="duplicate"?0:late)+" 0";
    const end=stopped?"(.stopped "+cuts[where]+")":where==="unlockError"?".unlockError":".returned";
    const a="a"+index, prior=seeded?"[seed]":"[]",history="("+a+" :: "+prior+")";
    const attempt="attempt ("+act+") (host "+(where!=="writeError")+" "+(where!=="renameError")+") "+end;
    defs.push("private def "+a+" : Attempt := "+(where==="lockError"?"{ ("+attempt+") with ready := false }":attempt));
    const term="(run digest (recover digest "+prior+").1 "+a+")";
    oracleFile.observe("ids (recover digest "+history+").1",seen.map(r=>r.fileId));
    oracleFile.observe("showReply "+term+".reply",outcome.reply);
    oracleFile.observe(term+".published",published);
    oracleFile.observe("((lookup (recover digest "+history+").1 ⟨"+literal(scope)+',variant⟩ 0 0).map Row.file).getD ""',reopened?.fileId??"");
    const wire=await readMessage(newReader,!!reopened);
    oracleFile.observe('(reopenedMessage grant digest (fun _ => some variant) [⟨variant,'+history+',0,0⟩] variant).getD ""',wire);
    // This independent writer goes through the stock lock takeover path if
    // the child exited before unlink. Recovery must reread the on-disk winner.
    const retry=await newReader.commit(next,late,0);
    const retryName="retry"+index;
    defs.push("private def "+retryName+' := attempt (.post (exchange "next" 3600) '+late+" 0) (host true true) .returned");
    oracleFile.observe("showReply (run digest (recover digest "+history+").1 "+retryName+").reply",
      (retry.accepted?"accepted ":"existing ")+retry.record.fileId);
  }
  console.log("DSH upload storage: "+oracleFile.write()+" observations from "+cases.length+" disk histories, "+exits+" controlled child exits");
}
(role==="child"?child():compare()).catch(err=>{console.error(err);process.exitCode=1;});
