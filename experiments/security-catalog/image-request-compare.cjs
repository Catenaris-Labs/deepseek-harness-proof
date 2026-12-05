// Offline: stock Session, image preparation and Messages serializer. Only the
// attachment backend and Files service return fixture bytes/ids; no network.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {createHash}=require("node:crypto");
const {oracle}=require("./oracle.cjs"),{jsonTerm}=require("./seed-event-compare.cjs"),{wireText}=require("./restore-header-compare.cjs");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,load}=require("./source-fixture.cjs")(compiler,dsh);
const {ts}=require("../lemmascript-catalog/source.cjs")(compiler);
const pins=require("./sources.json");
function native(name,exports,env={}){
  const raw=fs.readFileSync(path.join(dsh,"packages",name));assert.equal(createHash("sha256").update(raw).digest("hex"),pins["dsh:packages/"+name],name);
  const tree=file(name), body=tree.statements.filter(n=>!ts.isImportDeclaration(n)&&!ts.isExportDeclaration(n)).map(n=>n.getText()).join("\n");
  const mod=load(body,"exports",env);
  return Object.fromEntries(exports.split(",").map(k=>{assert.ok(Object.hasOwn(mod,k),name+" "+k);return [k,mod[k]];}));
}
const c=native("llm/llm/src/content.ts","projectOffloadedImages,offloadedImageText,requestImageHandleText,contentHasImage,requiredImageOffload"),
  dir="llm/llm-deepseek/src/";
class LlmError extends Error{constructor(m,code,details){super(m);this.code=code;this.details=details;}}
const geom=native("attachment/attachment/src/request-projection.ts","requestImageDimensions,longEdgeDimensions");
const dims=native(dir+"image-tokens.ts","deepSeekRequestImageDimensions",geom);
const pricing=native(dir+"request-pricing.ts","resolveRequestImageTarget",{...geom,...dims});
const calls=native(dir+"images.ts","prepareImages,prepareFileIds,inlineImages",{...c,...pricing,LlmError,IMAGE_OFFLOAD_REQUIRED_CODE:"IMAGE_OFFLOAD_REQUIRED"});
const replay=native(dir+"replay.ts","readReplay",{LlmError});
const {extractTextContent}=native("llm/llm/src/message.ts","extractTextContent");
const {serialize}=native(dir+"serialize.ts","serialize",{...c,...replay,extractTextContent,LlmError});
const {Session,session,stockProjections}=require("./session-format-fixture.cjs")(compiler,dsh);
const defs=['open Lean ImageRequest','private def json (s : String) := (Json.parse s).toOption.getD .null',
 'private def wireJson : Wire → Json | .text s => Json.mkObj [("type",toJson "text"),("text",toJson s)] | .file id => Json.mkObj [("type",toJson "image"),("source",Json.mkObj [("type",toJson "file"),("file_id",toJson id)])] | .inlineData mt body => Json.mkObj [("type",toJson "image"),("source",Json.mkObj [("type",toJson "base64"),("media_type",toJson mt),("data",toJson body)])]',
 'private def vs (r : Json) : Version := ⟨Fork.txt r "mediaType",Fork.nat r "width",Fork.nat r "height", (Fork.arr (Fork.val r "data")).map (fun n => UInt8.ofNat (n.getNat?.toOption.getD 0))⟩',
 'private def envOf (versions : Json) (files pathOn : Bool) : Resolver := ⟨fun r => if pathOn then some (Fork.txt r "fixturePath") else none, fun id => ((versions.getObjVal? id).toOption.map vs), if files then some (fun id => some ("file-" ++ id)) else none⟩'];
const check=oracle(out,"ImageRequestObservations","ImageRequest",defs);
const a="sha256:"+"a".repeat(64),b="sha256:"+"b".repeat(64);
const ref=(id,name)=>({attachmentId:id,mediaType:id===a?"image/png":"image/jpeg",bytes:11,width:16,height:19,
  ...(name===undefined?{}:{name}),fixturePath:'/normalized/"image"\\路径\n'+(name??id)});
const image=(r,offloaded)=>({type:"image",attachment:r,...(offloaded===undefined?{}:{offloaded})});
const a1=ref(a,'a"\t中😀'),a2=ref(a,'copy\ud800'),b1=ref(b);
const text=s=>({type:"text",text:s}),call=id=>({type:"tool-call",id,name:"lookup",arguments:"{}"});
function msg(role,content,slot="t"){
  const source={system:{kind:"system-prompt"},assistant:{kind:"model",provider:"fixture",model:"m"},tool:{kind:"tool",callId:slot}}[role]??{kind:"user"};
  const m={role,id:role,source,content,...(role==="tool"?{toolCallId:slot,isError:false}:{})};
  return {type:role==="tool"?"tool/result":role+"/message",surfaceOp:"append",data:role==="user"?m:{message:m,...(role==="assistant"?{turn:0,step:0,stream:[]}: {})}};
}
const off=(seq,...imageIndexes)=>({type:"image/offload",data:{targets:[{seq,imageIndexes}]}});
const extensions=native(dir+"request-extensions.ts","prepareRequestExtensions",{LlmError,errorChain:e=>String(e)});
const api=native(dir+"messages-api.ts","messagesApiRoot,MESSAGES_FILES_BETA,MESSAGES_TOOL_CHANGES_BETA");
async function atFetch({actual,conn,backend,access,inline,extra,failMode}){
  const stop=Error("captured offline request"), posts=[];
  class FileResolutionFailure extends Error{}
  class RequestFiles{
    beginAttempt(){}
    async resolveAll(v){if(inline)throw new FileResolutionFailure();return new Map([...v.keys()].map(k=>[k,"file-"+k]));}
    record(){}
  }
  const {DeepSeekAdapter}=native(dir+"adapter.ts","DeepSeekAdapter",{...api,...extensions,...calls,serialize,FileResolutionFailure,RequestFiles,
    LlmAdapter:class {},LlmError,attributionHeaders:()=>({}),fetch:async(url,init)=>{
      const req=new Request(url,init);assert.equal(req.method,"POST");assert.equal(req.url,"https://fixture.invalid/v1/messages");
      posts.push(JSON.parse(await req.text()));throw stop;
    }});
  const adapter=new DeepSeekAdapter({resolveFiles:()=>({}),resolveAttachments:()=>backend,resolveImageAccess:(_,r)=>access(r),
    resolveAuth:async()=>({headers:{}}),resolveUserId:()=>"fixture",prepareExtensions:async()=>({fields:extra,accept:async()=>{}})});
  try{await adapter.request({provider:"fixture",model:"m",messages:actual},{...conn,baseURL:"https://fixture.invalid"},new AbortController().signal,()=>{}).next();
    assert.fail("request returned before capture");
  }catch(e){if(failMode)assert.equal(e.code,"REQUEST_EXTENSION");else assert.equal(e,stop);}
  assert.equal(posts.length,failMode?0:1);
  return posts[0];
}
let count=0;
async function compare(events,{vision=true,store=true,fail="",pathOn=true,bytes=4,rawBudget,inlineBudget,maxImages,countQuantum,byteQuantum}={}){
  pathOn=pathOn&&store;
  const rows=events.map((e,seq)=>({...e,seq,time:0}));
  const actual=Session.fromRestore("case",structuredClone(rows),{id:"case",version:session.SESSION_FORMAT_VERSION,createdAt:0,isSeeded:false},0,"detached",stockProjections).deriveMessages();
  const n=count++,ms="irqMs"+n,env="irqEnv"+n;
  defs.push("private def "+ms+" := ((ImageOffload.stock {} [] ["+rows.map(jsonTerm)+"]).map ImageOffload.transcript).getD []");
  const reads=[],recorded=[],versions={},access=r=>pathOn?{readonlyPath:r.fixturePath}:undefined;
  const conn={models:[{id:"m",inputModalities:vision?["text","image"]:["text"],maxTokens:1000}],defaults:{thinking:"disabled"},
    maxRequestFilesBytes:rawBudget,maxInlineRequestImageBytes:inlineBudget,maxImagesPerRequest:maxImages,imageOffloadCountQuantum:countQuantum,
    imageOffloadByteQuantum:byteQuantum,inlineImageOffloadByteQuantum:byteQuantum};
  const backend=store?{async readImageRequest(r){
    reads.push(r);if(r.attachmentId===fail)throw Error("fixture read");
    const data=Array.from({length:bytes},(_,i)=>(i*97+(r.attachmentId===a?255:17))%256);
    const v={data,width:8,height:9,mediaType:r.mediaType,bytes:data.length};
    versions[r.attachmentId]=v;return {...v,data:Uint8Array.from(data)};
  }}:undefined;
  const before=structuredClone(actual);
  let prepared,err;
  try{prepared=await calls.prepareImages(actual,conn,"m",backend,access,new AbortController().signal);}
  catch(e){assert.ok(["IMAGE_OFFLOAD_REQUIRED","UNSUPPORTED_CONTENT"].includes(e.code)||e.message==="fixture read",e);err=e;}
  defs.push("private def "+env+" := envOf ("+jsonTerm(versions)+") false "+pathOn);
  const want=(term,v)=>check.observe("("+term+" == ("+jsonTerm(v)+"))",true);
  want("toJson "+ms,actual);
  want("toJson (attempted "+env+".access "+vision+" "+store+" (fun r => idOf r != "+wireText(fail)+") "+ms+")",reads);
  const opt=n=>n===undefined?"none":"some "+n;
  const bounds=cap=>"(⟨"+opt(cap)+","+opt(maxImages)+","+(byteQuantum??1)+","+(countQuantum??1)+"⟩ : Bounds)";
  const neededAt=(cap,inline)=>"needed "+env+".access "+ms+" (fun k => (("+env+".version k).map (fun v => v.bytes.length)).getD 0) "+bounds(cap)+" "+inline;
  const allowed="admissible "+vision+" "+store+" (projected "+env+".access "+ms+")";
  const reading="(reads "+env+".access "+ms+").all (fun r => idOf r != "+wireText(fail)+")";
  check.observe("("+allowed+" && "+reading+" && ("+neededAt(rawBudget,false)+" == 0))",!!prepared);
  if(err?.code==="IMAGE_OFFLOAD_REQUIRED")check.observe(neededAt(rawBudget,false),err.details.offloadImages);
  assert.deepEqual(actual,before);
  if(!prepared){assert.ok(err);return;}
  want("toJson ((projected "+env+".access "+ms+").map Message.blocks)",prepared.messages.map(m=>m.content));
  const ids=await calls.prepareFileIds(prepared.messages,prepared.versions,{async resolveAll(v){
    return new Map([...v.keys()].map(id=>[id,"file-"+id]));},record(v,id,where){recorded.push([id,where.message,where.image]);}});
  want("toJson (((reads "+env+".access "+ms+").map idOf))",[...ids.keys()]);
  want("toJson ((positions "+env+".access "+ms+").map (fun (id,m,i) => Json.arr #[toJson (\"file-\" ++ id),toJson m,toJson i]))",recorded);
  for(const inline of [false,true]){
    let history=prepared.messages;
    if(inline){try{history=calls.inlineImages(history,prepared.versions,conn);}catch(e){assert.equal(e.code,"IMAGE_OFFLOAD_REQUIRED");check.observe(neededAt(inlineBudget,true),e.details.offloadImages);continue;}}
    if(inline)check.observe(neededAt(inlineBudget,true),0);
    const opts={model:"m",messages:history};
    const body=JSON.parse(JSON.stringify(serialize(opts,conn,history,prepared.versions,access,undefined,inline?undefined:ids)));
    const wireEnv="(envOf ("+jsonTerm(versions)+") "+!inline+" "+pathOn+")";
    const fromInput=bs=>bs.flatMap(x=>x.type==="tool_result"?fromInput(x.content):x.type==="image"?[x]:[]);
    want("toJson ((wireMedia "+wireEnv+" {} "+ms+").map (List.map wireJson))",body.messages.flatMap(m=>fromInput(m.content)));
    if(n<2 || n===12 || n===21){
      const fieldMode=n===1?"fallback":"ordinary";
      const extra=fieldMode==="fallback"?{fixtureCounter:1n}:{fixtureContext:{mode:"fixture"}};
      const bodyAtFetch=await atFetch({actual,conn,backend,access,inline,extra});
      assert.deepEqual(bodyAtFetch.messages,body.messages);
      const baseFieldList="[(\"messages\"," + jsonTerm(body.messages)+")]";
      const extras=fieldMode==="ordinary"?"[(\"fixtureContext\"," + jsonTerm(extra.fixtureContext)+")]":"[(\"fixtureCounter\",Json.null)]";
      const fields="payloadFields "+baseFieldList+" "+extras+" "+(fieldMode==="ordinary")+" true";
      want("toJson (("+fields+").bind (fun fs => fs.lookup \"messages\"))",bodyAtFetch.messages);
      want("toJson ((wireMedia "+wireEnv+" {} "+ms+").map (List.map wireJson))",bodyAtFetch.messages.flatMap(m=>fromInput(m.content)));
      if(n===0){
        await atFetch({actual,conn,backend,access,inline,extra:{messages:[]},failMode:true});
        check.observe("(payloadFields "+baseFieldList+" [(\"messages\",Json.arr #[])] true true).isSome",false);
      }
    }
    // The serializer on a single user message, or a correctly paired tool
    // result, exposes every projected wire input including its exact text.
    for(const [i,m] of history.entries()){
      if(!["user","tool"].includes(m.role))continue;
      const single=m.role==="user"?[m]:[{...msg("assistant",[call(m.toolCallId)]).data.message},m];
      const turn=serialize({...opts,messages:single},conn,single,prepared.versions,access,undefined,inline?undefined:ids).messages.at(-1);
      const inputs=m.role==="tool"?turn.content[0].content:turn?.content??[];
      want("toJson ((encodeBlocks "+wireEnv+" (blocks ("+ms+"["+i+"]!))).map (List.map wireJson))",inputs);
    }
  }
}
(async()=>{
  const user=xs=>msg("user",xs),tool=xs=>msg("tool",xs),assistant=msg("assistant",[call("t")]);
  for(const pathOn of [true,false])for(const bytes of [0,1,2,3,4,7]){
    await compare([msg("system",[text("s")]),user([image(a1),text("x"),image(a2),image(b1)]),off(1,0),assistant,
      user([image(b1)]),tool([image(a2),image(b1)]),off(5,1)],{pathOn,bytes});
  }
  await compare([user([image(a1),image(a2)]),off(0,0,1)],{store:false,vision:false});
  await compare([user([image(a1)]),tool([image(b1)])],{store:false});
  await compare([user([image(a1)])],{vision:false});
  await compare([msg("system",[image(b1)]),user([image(a1)])]);
  await compare([user([image(a1),image(a2),image(b1)])],{fail:b});
  await compare([user([image(a1),image(b1)])],{fail:a});
  await compare([user([image(a1),image(a2)])],{rawBudget:4});
  await compare([user([image(a1)])],{inlineBudget:4});
  await compare([user([image(a1,true),text(""),image(a2,false)])]);
  await compare([user([image(b1),image(a1)]),off(0,1)],{pathOn:false});
  for(const opts of [{rawBudget:4,byteQuantum:4},{rawBudget:8,byteQuantum:2},{maxImages:2,countQuantum:2},
    {inlineBudget:8,byteQuantum:4},{maxImages:0,countQuantum:2},{rawBudget:0,bytes:0}]){
    await compare([user([image(a1),image(a2),image(b1),image(b1)])],opts);
  }
  await compare([user([image({...a1,name:"trailing\udfff",mediaType:"image/gif"}),image({...b1,name:"",mediaType:"image/webp"})]),off(0,0,1)]);
  await compare([user([image(b1)])],{bytes:256,pathOn:false});
  // Direct serializer entry: an unmarked image requires the selected version
  // and, in Files mode, the corresponding file id. A marked occurrence emits
  // its placeholder even if both resolution tables are empty.
  for(const marked of [false,true]){
    const m=msg("user",[image(a2,marked)]).data;
    const projected=c.projectOffloadedImages([m],r=>c.offloadedImageText(r,undefined));
    for(const versionsPresent of [false,true]){
      const version={width:4,height:6,data:Uint8Array.of(1,2),mediaType:"image/png",bytes:2};
      let result;
      try {result=serialize({model:"m"},{models:[],defaults:{}},projected,versionsPresent?new Map([[a,version]]):new Map(),
        ()=>undefined,undefined,new Map()).messages[0].content;}
      catch(e){assert.equal(e.code,"INVALID_REQUEST");}
      const v=versionsPresent?{[a]:{...version,data:[1,2]}}:{};
      const env="({envOf ("+jsonTerm(v)+") false false with files := some (fun _ => none)} : Resolver)";
      const term="(encodeBlocks "+env+" ["+jsonTerm(m.content[0])+"]).map (List.map wireJson)";
      if(result)check.observe("(toJson ("+term+") == ("+jsonTerm(result)+"))",true);
      else check.observe("("+term+").isSome",false);
    }
  }
  console.log(check.write()+" image request observations across "+count+" stock restored histories");
})().catch(e=>{console.error(e);process.exitCode=1});
