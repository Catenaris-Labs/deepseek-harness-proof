// Compare the four public Files operations and the upload-store cache/commit
// path using pinned source. Index reads, clock and HTTP replies are in memory.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const {literal,oracle} = require("./oracle.cjs");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
const tree = name => file("llm/llm-deepseek/src/" + name + ".ts");
const exported = (t,names,expr,env={}) => load(declarations(t,names),expr,env);
function moduleBody(t) { return t.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n"); }
class LlmError extends Error { constructor(m,code,opts){ super(m,opts); this.code=code; this.failure=opts??{}; } }
const shared = exported(tree("messages-api"),["messagesApiRoot","MESSAGES_FILES_BETA"],"({messagesApiRoot,MESSAGES_FILES_BETA})");
const baseURL = exported(tree("config"),["PUBLIC_BASE_URL"],"PUBLIC_BASE_URL");
const version = JSON.parse(fs.readFileSync(path.join(dsh,"packages/llm/llm/package.json"),"utf8")).version;
const attributionHeaders = exported(file("llm/llm/src/attribution.ts"),["PRODUCT","launchSuffix","APP_IDENTITY","userAgent","attributionHeaders"],
  "attributionHeaders",{process:{env:{}},version});
const files = load(moduleBody(tree("files-api")),"({DeepSeekFilesClient,DeepSeekFilesError,isFilesQuotaError})",
  {...shared,LlmError,attributionHeaders,retryAfterMs:()=>undefined,brandString:s=>s});
const serializeAuthHeaders = exported(tree("auth-headers"),["serializeAuthHeaders"],"serializeAuthHeaders");
const deepSeekFileScope = exported(tree("upload-index"),["deepSeekFileScope"],"deepSeekFileScope",{createHash,brandString:s=>s});
const Store = load(moduleBody(tree("file-store")),"DeepSeekFileStore",{
  ...shared,...files,LlmError,serializeAuthHeaders,deepSeekFileScope,timeoutOf:()=>undefined});
const {RequestFiles,FileResolutionFailure} = load(moduleBody(tree("request-files")),"({RequestFiles,FileResolutionFailure})",{
  deadline:signal=>({signal,[Symbol.dispose](){}}),FILES_API_TIMEOUT:"files-timeout"});
const defs = ["open FilesTransport Authorization Lean",
  'private def j (s : String) := (Json.parse s).toOption.getD .null',
  'private def snapshot : Option Packet → Json | none => .null | some p => toJson [toJson p.url,toJson p.httpMethod,toJson p.redirect,p.headers,p.body]'];
const check = oracle(out,"FilesObservations","FilesTransport",defs);
const json = v => "(j "+literal(JSON.stringify(v))+")";
const str = s => Array.from(s).some(c=>c.codePointAt(0)<32 || c.codePointAt(0)===127)
  ? "(String.ofList ("+literal(Array.from(s,c=>c.codePointAt(0)))+".toList.map Char.ofNat))" : literal(s);
const option = v => v===undefined ? "none" : "(some "+str(String(v))+")";
const knownId = "file-fixture-1";
function leanOp(op) {
  switch(op.kind) {
    case "upload": return "(.upload ⟨"+literal(Array.from(op.bytes))+",."+op.mime.split("/")[1]+","+str(op.name)+","+
      (Number.isSafeInteger(op.seconds)?"(some ("+op.seconds+"))":"none")+"⟩)";
    case "list": return "(.list "+option(op.after?.toWellFormed())+" "+option(op.limit)+")";
    default: return "(."+op.kind+" "+option(op.id.isWellFormed()?op.id:undefined)+")";
  }
}
const credentialTerm = (name,v) => "[("+literal(name)+","+str(v)+")]";
function capture(op) {
  const sends = [];
  const fetch = async (url,init)=>{
    const full = new URL(url);
    assert.equal(full.origin,new URL(baseURL).origin);
    let body=null, response;
    if(init.body !== undefined){
      body = [];
      for(const [key,v] of init.body){
        body.push(typeof v==="string"?[key,v]:[key,v.name,v.type,Array.from(await v.bytes())]);
      }
    }
    sends.push([url,init.method,init.redirect,Object.fromEntries(init.headers),body]);
    if(init.method==="DELETE") response={id:op.id??knownId,type:"file_deleted"};
    else if(url.includes("?")) response={data:[],has_more:false};
    else response={id:op.id??knownId,type:"file",mime_type:"image/png",size_bytes:op.bytes?.length??0,
      filename:"dsh-fixture.png",created_at:"2026-01-01T00:00:00Z"};
    return Response.json(response);
  };
  return {fetch,sends};
}
async function direct(name,v,op){
  const {fetch,sends} = capture(op);
  const client = new files.DeepSeekFilesClient({baseURL,headers:{[name]:v},fetch});
  try {
    switch(op.kind) {
      case "upload": await client.upload({data:op.bytes,mediaType:op.mime,filename:op.name,expiresAfterSeconds:op.seconds}); break;
      case "list": await client.list({after:op.after,limit:op.limit}); break;
      default: await client[op.kind](op.id);
    }
  } catch(e) {
    if (!(e instanceof URIError || e instanceof LlmError)) throw e;
    if(sends.length!==0) throw e;
  }
  assert.ok(sends.length<=1);
  check.observe("snapshot (prepare "+credentialTerm(name,v)+" "+leanOp(op)+") == "+json(sends[0]??null),true);
}
async function storeCase(name,mode){
  const bytes=Uint8Array.from([0,17,255]), mime="image/png", seconds=3600;
  const img={attachment:{attachmentId:"sha256:00000000"},variantId:"sha256:aabbccdd",mediaType:mime,data:bytes,bytes:bytes.length};
  const conn={baseURL,headers:{[name]:"fixture-secret"}};
  const {sends,fetch}=capture({bytes});
  const cached={variantId:img.variantId,fileId:knownId};
  const index={get:async()=>mode==="hit"?cached:undefined,
    commit:async record=>({record,accepted:mode!=="lost-commit"})};
  const store=new Store({index,fetch,now:()=>100});
  const policy={expiresAfterSeconds:seconds,refreshMarginSeconds:0,uploadMaxRetries:0,uploadTimeoutMs:2500,uploadConcurrency:1};
  const requests=new RequestFiles(store,conn,policy,new AbortController().signal,()=>{});
  const ids=await requests.resolveAll(new Map([["image",img]]));
  assert.equal(ids.get("image"),knownId);
  assert.equal(sends.length,mode==="hit"?0:mode==="lost-commit"?2:1);
  if(mode==="hit") return;
  // The filename is calculated independently from the pinned filename rule.
  const filename=exported(tree("file-store"),["OWNED_FILE_PREFIX","extension","filename"],"filename")(img);
  const op={kind:"upload",mime,name:filename,bytes,seconds};
  check.observe("snapshot (prepare "+credentialTerm(name,conn.headers[name])+" "+leanOp(op)+") == "+json(sends[0]),true);
  if(mode==="lost-commit") check.observe("snapshot (prepare "+credentialTerm(name,conn.headers[name])+
    " "+leanOp({kind:"delete",id:knownId})+") == "+json(sends[1]),true);
}
// The checkout uses these exact methods at the Files boundary. Supply one
// already-normalized image and an in-memory index, then enter through stream.
async function withService(service,route) {
  const key = route === "api-key";
  const bytes = Uint8Array.from([0,127,255]), seconds = 3600, mime = "image/png";
  const img = {attachment:{attachmentId:"sha256:0011223344556677"},variantId:"sha256:aabbccdd",
    mediaType:mime,data:bytes,bytes:bytes.length};
  const policy = {expiresAfterSeconds:seconds,refreshMarginSeconds:0,uploadMaxRetries:0,uploadTimeoutMs:500,uploadConcurrency:1};
  const connection = {baseURL,apiKeyEnv:"MODEL_KEY",filePolicy:policy};
  const {fetch,sends} = capture({bytes});
  const store=new Store({index:{get:async()=>undefined,commit:async record=>({record,accepted:true})},fetch,now:()=>100});
  const callback = exported(file("llm/llm-deepseek-" + route + "/src/index.ts"),
    key ? ["resolveAuth"] : ["requestCredential","resolveAuth"],"resolveAuth",{
      ctx:{deepseekAuth:service},name:route,settingsNs:route,LlmError,DeepSeekAuthError:LlmError,
      INVALID_CREDENTIAL_CODE:"INVALID_CREDENTIAL",QUOTA_EXCEEDED_CODE:"QUOTA",PROVIDER:route,cancelAccountTasks:()=>{}});
  const Adapter = load(tree("adapter").statements.find(ts.isClassDeclaration).getText(),"DeepSeekAdapter",{
    ...shared,RequestFiles,FileResolutionFailure,LlmAdapter:class{},LlmError,attributionHeaders,
    idleWatchdog:signal=>({signal,pulse(){},next:it=>it.next(),[Symbol.dispose](){}}),timeoutOf:()=>undefined,
    prepareImages:async messages=>({messages,versions:new Map([["image",img]])}),
    prepareFileIds:async(_m,vs,files)=>files.resolveAll(vs),inlineImages:m=>m,
    serialize:()=>({messages:[]}),prepareRequestExtensions:async()=>({payload:"{}",accept:async()=>{}}),
    parseSse:()=>[],translate:async function*(){},fetch:async()=>new Response("ok")});
  const adapter=new Adapter({options:()=>connection,resolveAuth:callback,resolveFiles:()=>store,resolveUserId:()=>"local"});
  try { for await (const _ of adapter.stream({provider:route,model:"m",messages:[]})) {} }
  catch(e) { if(e instanceof TypeError || e instanceof ReferenceError || sends.length) throw e; }
  assert.ok(sends.length<=1);
  const filename=exported(tree("file-store"),["OWNED_FILE_PREFIX","extension","filename"],"filename")(img);
  return {op:{kind:"upload",bytes,mime,name:filename,seconds},observed:sends[0]??null};
}

function record(id,inputs,route,result,reads) {
  defs.push(...inputs);
  const issue = "(Inference.stockGrant ." + (route==="api-key"?"key":"account") + " " + id + 'U "MODEL_KEY" ' + id + "S)";
  check.observe("snapshot (dispatch "+issue+".outcome "+leanOp(result.op)+") == "+json(result.observed),true);
  check.observe("("+issue+".reads.map (fun r => #[r.1,r.2])).toArray",reads);
}

async function compareCleanup() {
  const decisions = oracle(out,"FilesCleanupObservations","FilesCleanup",["open FilesCleanup"]);
  const row = (id,filename,created) => ({id,filename,created});
  const first = [row("A","dsh-first",9),row("B","image.png",1),row("C","dsh-next",5)];
  const second = [row("D","dsh-older",2),row("E","dsh-tie",5),row("F","other",4)];
  const page = (rows,more,lastId) => ({rows,more,lastId});
  const term = pages => "[" + pages.map(p=>"⟨[" + p.rows.map(r=>
    "⟨"+[literal(r.id),literal(r.filename),r.created].join(",")+"⟩").join(",")+"],"+p.more+","+option(p.lastId)+"⟩").join(",")+"]";
  const histories = [[],[page([],false)],[page(first,true,"cursor")],
    [page(first,true,"cursor"),page(second,false)],
    [page(first,true),page(second,false)],[page(first,true,"cursor"),page(second,true,"cursor")],
    [page(first,true,"one"),page([],true,"two"),page(second,false)],
    [page(second,true,"one"),page(first,false),page(second,false)]];
  for (const pages of histories) for(const count of [0,1,2,5]) for(const successes of [0,1,5]) {
    let read=0, after;
    const deletions=[];
    const fetch=async(url,init)=>{
      const target=new URL(url);
      if(init.method==="DELETE") {
        const id=decodeURIComponent(target.pathname.split("/").at(-1));
        deletions.push(id);
        if(deletions.length>successes) return Response.json({error:{message:"fixture"}},{status:503});
        return Response.json({id,type:"file_deleted"});
      }
      assert.equal(init.method,"GET"); assert.equal(target.searchParams.get("limit"),"1000");
      assert.equal(target.searchParams.get("after_id"),after??null);
      const p=pages[read++];
      if(!p) return Response.json({error:{message:"fixture"}},{status:503});
      after=p.lastId;
      return Response.json({data:p.rows.map(r=>({id:r.id,filename:r.filename,type:"file",size_bytes:0,
        mime_type:"image/png",created_at:new Date(r.created*1000).toISOString()})),has_more:p.more,last_id:p.lastId??null});
    };
    const store=new Store({index:{},fetch});
    try {
      const n=await store.reclaimOldestOwned({baseURL,headers:{"x-api-key":"fixture"}},count);
      assert.equal(n,deletions.length);
    } catch(e) { if(!(e instanceof files.DeepSeekFilesError) || e.failure.status!==503) throw e; }
    decisions.observe("(attempted "+count+" "+term(pages)+" "+successes+").toArray",deletions);
  }
  console.log("Files cleanup traces compared:",decisions.write());
}

async function finish(){
  const ops=[{kind:"list"},{kind:"list",after:"a b/中+😺",limit:12},{kind:"list",after:"",limit:0},
    {kind:"list",after:"!*'()~&=#",limit:1.5},{kind:"list",after:"\ud800",limit:NaN}];
  for(const id of ["file-123","a b/中+😺","file!(*')~","a&b?c#d","a%2Fb","\ud800"])
    for(const kind of ["retrieve","delete"]) ops.push({kind,id});
  for(const [mime,seconds] of [["image/png",3600],["image/jpeg",2592000],["image/gif",3599],["image/webp",2592001],
    ["image/webp",0],["image/gif",3600.5],["image/jpeg",NaN],["image/png",Infinity]])
    ops.push({kind:"upload",bytes:Uint8Array.from([0,31,128,255]),mime,name:"测试.png",seconds});
  for(const name of ["x-api-key","x-dsh-auth-token"]) {
    for(const op of ops) await direct(name,"fixture-value",op);
    for(const mode of ["hit","uploaded","lost-commit"]) await storeCase(name,mode);
  }
  for(const s of ["","  signed-in-token  ","\tfoo\tbar\t","\r\nvalue\r\n","foo\nbar","\u0000","令牌","é","\u0080","a\u000bb"])
    await direct("x-dsh-auth-token",s,{kind:"list"});
  await compareCleanup();
  await require("./upload-index-compare.cjs")({out,tree,file,load,moduleBody,shared,Store,RequestFiles,baseURL,LlmError});
  console.log("Files client and upload store observations:",check.write());
}
module.exports = {withService,record,finish};
if(require.main===module) finish().catch(e=>{console.error(e);process.exitCode=1;});
