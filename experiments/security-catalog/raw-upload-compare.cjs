// The exact route, its owner check, body reader, FileUploads store, stage and
// WeakMap lookup run from source. The attachment backend records its inputs.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {oracle,literal:L}=require("./oracle.cjs");
const tree=file("client/file-upload/src/index.ts"),http=file("client/file-upload/src/http-route.ts"),
  protocol=file("client/file-upload/src/protocol.ts"),rpc=file("client/connection/src/rpc-host.ts");
class RemoteError extends Error {constructor(code,message,details){super(message);Object.assign(this,{code,details});}}
const shared={RemoteError,remoteErrorOf:e=>e instanceof RemoteError?e:undefined};
const path=load(declarations(protocol,["FILE_UPLOAD_PATH"]),"FILE_UPLOAD_PATH");
const handle=load(declarations(http,["requestBodyChunks","handleFileUploadHttp"]),"handleFileUploadHttp",{...shared,brandString:x=>x});
const routes=load(declarations(rpc,["ENDPOINT_SEGMENT_PATTERN","endpointFromPath","assertFetchRoute"]),
  "({endpointFromPath,assertFetchRoute})",{API_PATH:"/api"});
const Routes=methods(rpc,["registerFetchRoute","createSharedFetchHandler"],routes);
const cls=tree.statements.find(n=>n.name?.text==="FileUploads");
const needed=["stagedFiles","agentResolution","uploadStream","uploadImageStream","store","assertOrdinaryAgent","resolveAgent","stage","resolve","registerAgentResolver"];
const selected=cls.members.filter(n=>needed.includes(n.name?.text)||n.getText().startsWith("constructor("));
const Upload=load(declarations(tree,["readAtMost"])+"\nclass FileUploads extends Base {\n"+selected.map(n=>n.getText()).join("\n")+"\n}","FileUploads",
  {...shared,Base:class {constructor(ctx){this.ctx=ctx;}},FILE_UPLOAD_PATH:path,handleFileUploadHttp:handle,randomUUID:()=>"receipt"});
const defs=['open RawUpload','private def tbl (role : String) : HttpRouting.Tables := ⟨fun k v => if k = ruPath && v = "POST" then some 7 else none,false,fun _ => false,fun _ => false,fun _ => false,fun _ => role,fun _ => true⟩',
  'private def argsFor (w : Write) (b : Body) : Array String := match w.payload with | .file _ _ n => #["file",n.getD "absent",String.intercalate "," (b.chunks.flatten.map toString)] | .image bs mt n => #["image",n.getD "absent",String.intercalate "," (bs.map toString),mt]',
  'private def receiptFor (w : Option Write) (saveOK cancel live : Bool) := w.bind fun x => stage x (if saveOK then some 51 else none) cancel (fun _ => if live then some 10 else none) "receipt"'
];
const check=oracle(out,"RawUploadObservations","RawUpload",defs);
const opt=x=>x===undefined?"none":"some "+L(x);
let count=0;
async function run({role="owner",method="POST",wrongPath=false,header="application/octet-stream",sid="A",name,image,
  parts=[[1,2],[],[7]],limit=4,messageLimit=4,mode="live",sub=false,abort="none",saveOK=true,replaced=false,badRead=false}={}) {
  const a={id:"A",session:{header:{origin:sub?"subagent":"ordinary"}}}, other={id:"A",session:{header:{origin:"ordinary"}}};
  const control=new AbortController(),table=new Map(mode==="live"?[["A",a]]:[]),saves=[];
  const store=Object.assign(new Routes(),{fetchRoutes:new Map(),interceptors:new Map()});
  const owner={effect:fn=>fn()};
  const attachments={imageLimits:{mediaTypes:["image/png"],maxImageBytes:limit,maxMessageImageBytes:messageLimit},isAttachmentError:()=>false,
    async saveFileStream(o){
      assert.equal(o.signal,request.signal);
      // The file path invokes the backend before reading; keep the observed
      // call even if its consumer fails. Normal file cases consume every chunk.
      const row=["file",o.name??"absent",""];saves.push(row);
      const bytes=[];for await(const b of o.data)bytes.push(...b);row[2]=bytes.join(",");
      if(replaced)table.set("A",other);
      if(!saveOK)throw Error("fixture save failed");
      return attachment;
    },
    async saveImages(items){
      assert.equal(items.length,1);
      const [o]=items;saves.push(["image",o.name??"absent",Array.from(o.data).join(","),o.mediaType]);
      if(abort==="after")control.abort();if(replaced)table.set("A",other);
      if(!saveOK)throw Error("fixture save failed");
      return [attachment];
    }};
  const upload=new Upload({commands:{registerFileReceiptResolver(){}},effect:fn=>fn(),on(){},agents:table,attachments,
    connection:{fetch:{register:r=>store.registerFetchRoute(owner,r)}}});
  if(mode==="resume")upload.registerAgentResolver(async id=>{if(id!=="A")throw Error("fixture unknown");table.set(id,a);return a;});
  const url=new URL(wrongPath?"/api/other":path,"http://fixture");
  for(const [k,v] of [["sessionId",sid],["name",name],["mediaType",image]])if(v!==null&&v!==undefined)url.searchParams.set(k,v);
  let i=0;
  const body=new ReadableStream({pull(c){
    if(i<parts.length)c.enqueue(Uint8Array.from(parts[i++]));
    else if(badRead)c.error(Error("fixture read failed"));
    else {if(abort==="eof")control.abort();c.close();}
  }},{highWaterMark:0});
  const request=new Request(url,{method,headers:{"content-type":header},signal:control.signal,...method==="POST"?{body,duplex:"half"}:{}});
  if(abort==="early")control.abort();
  const attachment={value:51},bridge=store.createSharedFetchHandler("/api");
  const response=await bridge.fetch(request,{principal:{kind:role}});
  const token=Number(response.status===200&&(await response.json()).ok);
  assert.equal(upload.resolve(other,"receipt"),undefined);
  if(token)assert.equal(upload.resolve(a,"receipt").attachment,attachment);
  const n=count++,b="body"+n,w="write"+n;
  const bytes="["+parts.map(xs=>"["+xs.join(",")+"]").join(",")+"]";
  defs.push("private def "+b+" : Body := ⟨1,2,"+bytes+","+Boolean(abort==="early"&&parts.length)+","+!badRead+","+["early","eof"].includes(abort)+"⟩");
  const agent='(⟨"A",10,20,'+L(sub?"subagent":"ordinary")+"⟩ : Agent)";
  const lookup=enabled=>enabled?'(fun k => if k = "A" then some '+agent+' else none)':"(fun _ => none)";
  const h="⟨"+lookup(mode==="live")+","+lookup(mode==="resume")+',["image/png"],'+limit+","+messageLimit+"⟩";
  const q="⟨"+[opt(sid??undefined),opt(name),opt(image)].join(",")+"⟩";
  defs.push("private def "+w+' := routed (some (some 1)) {buffered := false} (tbl '+L(role)+") ⟨"+
    [L(url.pathname),L(method),L(header.split(";")[0].trim().toLowerCase()),"none"].join(",")+"⟩ 7 "+q+" "+b+" "+h);
  check.observe("("+w+".toList.map (fun x => argsFor x "+b+")).toArray",saves);
  check.observe("(receiptFor "+w+" "+saveOK+" "+(abort==="after")+" "+!replaced+").isSome",Boolean(token));
  return upload;
}
function sessionHistory(){
  const service=Object.create(Upload.prototype);
  service.stagedFiles=new WeakMap();
  service.ctx={agents:new Map()};
  const sessions=[{},{}],agents=sessions.map(session=>({id:"same-public-id",session}));
  const writes=[];
  for(const [live,actor,value] of [[0,0,1],[1,1,2],[1,0,3],[0,0,4],[1,1,5]]){
    service.ctx.agents.set("same-public-id",agents[live]);
    const stage=()=>service.stage(agents[actor],{type:"file",attachment:value});
    if(live===actor){assert.equal(stage(),"receipt");writes.push("⟨"+actor+', "receipt",'+value+",none⟩");}
    else assert.throws(stage);
    for(const [key,a] of agents.entries()) {
      const attachment=service.resolve(a,"receipt")?.attachment;
      const lookup="((["+writes.join(",")+"] : List Receipt).foldl publish (fun _ _ => none)) "+key+' "receipt"';
      check.observe("(("+lookup+").map Receipt.saved).toList.toArray",attachment===undefined?[]:[attachment]);
    }
  }
}
(async()=>{
  for(const img of [undefined,"image/png"]) for(const mode of ["live","resume","absent"]) {
    for(const args of [{},{role:"member"},{role:"owner",name:""},{sub:true},{sid:"other"},{replaced:true},{saveOK:false}])
      await run({image:img,mode,...args});
  }
  for(const args of [{sid:null},{sid:""},{method:"GET"},{wrongPath:true},{header:"text/plain"},{header:"Application/Octet-Stream; charset=binary"},
    {name:"a b"},{image:""},{image:"image/jpeg"},{parts:[]},{parts:[[]]},{limit:3},{messageLimit:2},{limit:1},{abort:"early"},
    {abort:"eof"},{abort:"after"},{badRead:true}])await run({image:"image/png",...args});
  sessionHistory();
  console.log("Recorded "+check.write()+" HTTP upload storage and receipt observations.");
})().catch(e=>{console.error(e);process.exitCode=1;});
