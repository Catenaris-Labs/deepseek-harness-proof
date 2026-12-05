// Exercise the versioned disk index, stock atomic writer and Files client.
// The index is on disk; all provider requests terminate in an in-memory Fetch.
const assert = require("node:assert/strict");
const fs = require("node:fs/promises");
const crypto = require("node:crypto");
const path = require("node:path");
const {setTimeout:wait} = require("node:timers/promises");
const {oracle,literal} = require("./oracle.cjs");
module.exports = async function compare({out,tree,file,load,moduleBody,shared,Store,RequestFiles,baseURL,LlmError}) {
  const atomic=load(moduleBody(file("util/atomic-write/src/index.ts")),"({writeFileAtomic,withFileLock})",{
    ...crypto,...fs,dirname:path.dirname,wait,HarnessError:Error
  });
  const {DeepSeekUploadIndex,deepSeekFileScope}=load(moduleBody(tree("upload-index")),"({DeepSeekUploadIndex,deepSeekFileScope})",{
    ...atomic,...fs,createHash:crypto.createHash,dirname:path.dirname,join:path.join,brandString:s=>s
  });
  const serialize=load(moduleBody(tree("serialize")),"serialize",{LlmError,requestImageHandleText:()=>"image"});
  const definitions=[`open UploadIndex
private def files (rs : List Row) := (rs.map Row.file).toArray
private def selectedFile (r : Option Row) := (r.map Row.file).getD ""
private def chosen (d : Decision) := match d with
  | .hit _ => "hit" | .skipped => "skipped" | .join _ => "join" | .start _ => "start"`];
  const oracleFile=oracle(out,"UploadIndexObservations","UploadIndex",definitions);
  const hash=s=>crypto.createHash("sha256").update(s).digest("hex");
  const dir=await fs.mkdtemp(path.join(path.resolve(out),"upload-index-"));
  const fileName=path.join(dir,"index.json");
  const receipts=[];
  class ObservedIndex extends DeepSeekUploadIndex {
    async commit(candidate,now,margin){
      const result=await super.commit(candidate,now,margin);
      receipts.push({candidate,result});return result;
    }
  }
  const index=new ObservedIndex(fileName), peer=new ObservedIndex(fileName);
  const headers=[{"x-api-key":"fixture-A"},{"x-api-key":"fixture-B"},{"x-dsh-auth-token":"fixture-A"}];
  const root=shared.messagesApiRoot(baseURL);
  const scopes=headers.map(h=>deepSeekFileScope(root,JSON.stringify(Object.entries(h))));
  const vars=["v1","v2","v3"].map(x=>"sha256:"+hash(x));
  const key=(s,v)=>"⟨"+literal(s)+","+literal(v)+"⟩";
  const make=(s,v,f,e)=>({scope:s,variantId:v,fileId:f,attachmentId:"sha256:"+hash("image"),expiresAt:e,createdAt:0,bytes:3});
  const row=r=>"⟨"+key(r.scope,r.variantId)+","+literal(r.fileId)+","+r.expiresAt+"⟩";
  const list=rs=>"["+rs.map(row).join(",")+"]";
  const view=async()=>{try{return JSON.parse(await fs.readFile(fileName,"utf8")).records;}catch(e){if(e.code==="ENOENT")return [];throw e;}};
  for(const [i,h] of headers.entries()){
    const [name,token]=Object.entries(h)[0], preimage=root+"\0"+JSON.stringify([[name,token]]);
    assert.equal(scopes[i],hash(preimage));
    const k="(stockKey id [("+literal(name)+","+literal(token)+")] "+literal(vars[0])+")";
    oracleFile.observe(k+".scope.toList.toArray.map Char.toNat",Array.from(preimage,c=>c.codePointAt(0)));
  }
  const strUnits=s=>"(String.ofList ("+literal(Array.from(s,c=>c.codePointAt(0)))+".toList.map Char.ofNat))";
  const tag=i=>i?"other-"+i:"first";
  async function publish(rec,now,margin){
    const before=await view(), w=await peer.commit(rec,now,margin);
    const expr="(commit "+list(before)+" "+row(rec)+" "+now+" "+margin+")";
    oracleFile.observe(expr+".accepted",w.accepted);
    oracleFile.observe(expr+".result.file",w.record.fileId);
    oracleFile.observe("files "+expr+".rows",(await view()).map(r=>r.fileId));
  }
  for(let s=0;s<3;s++) for(let v=0;v<2;v++) await publish(make(scopes[s],vars[v],tag(s*2+v),100+v*50),0,0);
  await publish(make(scopes[0],vars[0],"duplicate",200),0,10);
  for(const [n,m] of [[0,0],[89,10],[90,10],[100,0],[101,20]]){
    for(const s of scopes) for(const v of vars){
      const r=await index.get(s,v,n,m);
      oracleFile.observe("selectedFile (lookup "+list(await view())+" "+key(s,v)+" "+n+" "+m+")",r?.fileId??"");
    }
  }
  await publish(make(scopes[0],vars[0],"replacement",400),90,10);
  const oldGen={variantId:vars[0],fileId:"first"};
  for(const gen of [oldGen,{variantId:vars[1],fileId:"other-1"}]){
    const before=await view();await peer.remove(scopes[0],[gen]);
    oracleFile.observe("files (remove "+list(before)+" "+literal(scopes[0])+" [("+literal(gen.variantId)+","+literal(gen.fileId)+")])",
      (await view()).map(r=>r.fileId));
  }
  const prev=await view();await index.clear(scopes[1]);
  oracleFile.observe("files (clearScope "+list(prev)+" "+literal(scopes[1])+")",(await view()).map(r=>r.fileId));
  for(const malformed of [{formatVersion:2,records:prev},{formatVersion:3,records:[prev[0],prev[0]]},{formatVersion:3,records:[{}]}]){
    await fs.writeFile(fileName,JSON.stringify(malformed));
    assert.equal(await index.get(prev[0].scope,prev[0].variantId,0,0),undefined);
  }
  await fs.writeFile(fileName,JSON.stringify({formatVersion:3,records:[]}));

  const version={attachment:{attachmentId:"sha256:"+hash("retained")},variantId:vars[0],bytes:3,
    data:Uint8Array.of(1,2,3),mediaType:"image/png"};
  const versions=new Map([[version.attachment.attachmentId,version]]);
  const policy={expiresAfterSeconds:3600,refreshMarginSeconds:0,uploadMaxRetries:0,uploadTimeoutMs:10000,uploadConcurrency:1};
  const issued=[],removed=[],pending=[];
  const deleteUrls=[];
  let hold=false;
  const fetch=async(url,init)=>{
    assert.equal(init.redirect,"error"); assert.equal(new URL(url).origin,new URL(baseURL).origin);
    const hdr=new Headers(init.headers);
    const h=headers.find(candidate=>Object.entries(candidate).every(([k,v])=>hdr.get(k)===v));
    assert.ok(h);const scope=scopes[headers.indexOf(h)];
    if(init.method==="DELETE"){
      const id=decodeURIComponent(new URL(url).pathname.split("/").at(-1));removed.push({scope,id});deleteUrls.push(url);
      return Response.json({type:"file_deleted",id});
    }
    assert.equal(init.method,"POST");assert.equal(url,root+"/files");
    const id="file-native-"+(issued.length+1);issued.push({id,scope});
    if(hold){const gate=Promise.withResolvers();pending.push(gate);await gate.promise;}
    return Response.json({id,type:"file",mime_type:"image/png",size_bytes:3,filename:"dsh-fixture.png",created_at:"2026-01-01T00:00:00Z"});
  };
  const makeStore=idx=>new Store({index:idx,now:()=>100,fetch});
  const store=makeStore(index),otherStore=makeStore(peer);
  async function request(st,h){
    const connection={baseURL,headers:h,models:[],defaults:{thinking:"disabled"},maxTokens:10};
    const req=new RequestFiles(st,connection,policy,new AbortController().signal,()=>{});
    const ids=await req.resolveAll(versions);
    const result=serialize({model:"fixture",reasoningEffort:"off"},connection,
      [{role:"user",content:[{type:"image",attachment:version.attachment}]}],versions,()=>({}),undefined,ids);
    const id=result.messages[0].content.find(b=>b.type==="image").source.file_id;
    assert.equal(id,ids.get(version.attachment.attachmentId));return id;
  }
  async function until(predicate){
    const end=Date.now()+8000;
    while(!predicate()){if(Date.now()>end)throw Error("upload fixture synchronization timed out");await wait(2);}
  }
  hold=true;
  const a=request(store,headers[0]), joined=request(store,headers[0]), separate=request(store,headers[1]);
  await until(()=>issued.length===2 && [...store.inflight.values()].some(x=>x.waiters===2));
  const k=key(scopes[0],vars[0]);
  const start="(choose [] 100 0 (fun _ => none) "+k+" false 1)";
  oracleFile.observe("chosen "+start+".2","start");
  oracleFile.observe("chosen (choose [] 100 0 "+start+".1 "+k+" false 2).2","join");
  oracleFile.observe("chosen (choose [] 100 0 "+start+".1 "+key(scopes[1],vars[0])+" false 2).2","start");
  pending.splice(0).forEach(g=>g.resolve());hold=false;
  const [first,j,b]=await Promise.all([a,joined,separate]);assert.equal(first,j);assert.notEqual(first,b);
  for(const h of headers){
    const scope=scopes[headers.indexOf(h)], before=await view(), id=await request(otherStore,h);
    assert.ok(issued.some(r=>r.id===id&&r.scope===scope));
    const saved=await peer.get(scope,vars[0],100,0);
    oracleFile.observe("selectedFile (lookup "+list(await view())+" "+key(scope,vars[0])+" 100 0)",id);
    assert.equal(saved.fileId,id);
    const candidate=receipts.findLast(x=>x.candidate.scope===scope && x.candidate.fileId===id)?.candidate;
    const remote=candidate??saved;
    const [name,value]=Object.entries(h)[0];
    const grant='(.grant ⟨⟨"","","",""⟩,[('+literal(name)+','+literal(value)+')]⟩)';
    const preimage=root+"\0"+JSON.stringify(Object.entries(h));
    const digest="(fun input => if input = "+strUnits(preimage)+" then "+literal(scope)+' else "")';
    const resolved="image "+grant+" "+digest+" "+literal(vars[0])+" "+list(before)+" [] 100 100 0 (fun _ => none) false 1 ⟨"+literal(remote.fileId)+","+remote.expiresAt+"⟩";
    oracleFile.observe("(("+resolved+").map (fun x => x.row.file)).getD \"\"",id);
    if(before.some(r=>r.scope===scope&&r.variantId===vars[0]))assert.ok(before.some(r=>r.scope===scope&&r.fileId===id));
  }
  // Two store instances have independent in-flight maps and the same disk lock.
  await index.clear(scopes[0]);hold=true;
  const left=request(store,headers[0]), right=request(otherStore,headers[0]);
  await until(()=>pending.length===2);pending.splice(0).forEach(g=>g.resolve());hold=false;
  const [l,r]=await Promise.all([left,right]);assert.equal(l,r);
  const commits=receipts.filter(x=>issued.slice(-2).some(i=>i.id===x.candidate.fileId));
  assert.equal(commits.length,2);assert.equal(commits.filter(x=>x.result.accepted).length,1);
  const winner=commits.find(x=>x.result.accepted).candidate;
  for(const {candidate,result} of commits){
    const disk=result.accepted?[]:[winner];
    const expr="(finishShared ⟨1,"+k+",false⟩ ⟨"+literal(candidate.fileId)+","+candidate.expiresAt+"⟩ "+list(disk)+" 100 0)";
    oracleFile.observe(expr+".row.file",result.record.fileId);
    oracleFile.observe(expr+".uploaded",result.accepted);
    oracleFile.observe(expr+'.duplicateDelete.getD ""',removed.find(d=>d.id===candidate.fileId)?.id??"");
  }
  const stored=JSON.parse(await fs.readFile(fileName,"utf8"));
  assert.equal(stored.formatVersion,3);
  for(const rec of stored.records)assert.deepEqual(Object.keys(rec).sort(),
    ["scope","attachmentId","variantId","fileId","bytes","createdAt","expiresAt"].sort());
  if(process.platform!=="win32") assert.equal((await fs.stat(fileName)).mode & 0o077,0);
  assert.equal(removed.length,1);assert.notEqual(removed[0].id,r);assert.equal(removed[0].scope,scopes[0]);
  assert.equal((await index.get(scopes[0],vars[0],100,0)).fileId,r);
  const firstDisk=await view();
  const digestFor=h=>{
    const pre=root+"\0"+JSON.stringify(Object.entries(h));
    return "(fun x => if x = "+strUnits(pre)+' then '+literal(deepSeekFileScope(root,JSON.stringify(Object.entries(h))))+' else "")';
  };
  const grantFor=h=>{
    const [n,v]=Object.entries(h)[0];return '(.grant ⟨⟨"","","",""⟩,[('+literal(n)+','+literal(v)+')]⟩)';
  };
  assert.equal(await store.release(version,{baseURL,headers:headers[0]},policy),true);
  const packet="releasePacket "+grantFor(headers[0])+" "+digestFor(headers[0])+" "+list(firstDisk)+" "+literal(vars[0])+" 100 0";
  oracleFile.observe("(("+packet+").map FilesTransport.Packet.url).getD \"\"",deleteUrls.at(-1));
  assert.deepEqual(removed.at(-1),{id:r,scope:scopes[0]});
  assert.equal(await index.get(scopes[0],vars[0],100,0),undefined);
  assert.equal((await index.get(scopes[1],vars[0],100,0)).fileId,b);
  // One request contains two distinct retained images; serialization repeats
  // the second image. Capture the worker completion order at ensureUploaded.
  const newer={...version,attachment:{attachmentId:"sha256:"+hash("second")},variantId:vars[1]};
  const connection={baseURL,headers:headers[1],models:[],defaults:{thinking:"disabled"},maxTokens:10};
  const prepared=new Map([version,newer].map(v=>[v.attachment.attachmentId,v]));
  await store.ensureUploaded(newer,connection,policy);
  const disk=await view(),finished=[];
  class ObservedStore extends Store{
    async ensureUploaded(v,...args){
      const result=await super.ensureUploaded(v,...args);finished.push(v.attachment.attachmentId);return result;
    }
  }
  const both=new RequestFiles(new ObservedStore({index:peer,now:()=>100,fetch}),connection,
    {...policy,uploadConcurrency:2},new AbortController().signal,()=>{});
  const sendsBefore=issued.length, ids=await both.resolveAll(prepared);
  assert.equal(sendsBefore,issued.length);assert.equal(new Set(finished).size,2);
  const order=[newer,version,newer];
  const output=serialize({model:"fixture",reasoningEffort:"off"},connection,
    [{role:"user",content:order.map(v=>({type:"image",attachment:v.attachment}))}],prepared,()=>({}),undefined,ids);
  const imageIds=output.messages[0].content.filter(b=>b.type==="image").map(b=>b.source.file_id);
  const variantMap="(fun name => (["+[version,newer].map(v=>"("+literal(v.attachment.attachmentId)+","+literal(v.variantId)+")").join(",")+"] : List (String × String)).lookup name)";
  const workers="["+finished.map(a=>"⟨"+literal(a)+","+list(disk)+',[],(fun _ => none),false,0,100,100,0,⟨"",0⟩⟩').join(",")+"]";
  for(const [i,v] of order.entries()){
    const expr="wireFile "+grantFor(headers[1])+" "+digestFor(headers[1])+" "+variantMap+" "+workers+" "+literal(v.attachment.attachmentId);
    oracleFile.observe("("+expr+').getD ""',imageIds[i]);
  }
  // Record a sequence of stock uploads and cached requests against a fresh index.
  // Build Lean inputs from Fetch's form and raw reply, and compare the computed
  // rows to the index reader and the serialized id returned by RequestFiles.
  const historyPath=path.join(dir,"receipts.json");
  const accepted=[];
  class RecordingIndex extends DeepSeekUploadIndex {
    async commit(c,n,m){
      const outcome=await super.commit(c,n,m);
      accepted.push({candidate:c,outcome});return outcome;
    }
  }
  const historyIndex=new RecordingIndex(historyPath);
  function optionString(x){return typeof x==="string"?"(some "+literal(x)+")":"none";}
  function optionInt(x){return Number.isSafeInteger(x)?"(some ("+x+"))":"none";}
  const headerTerms=h=>"["+Object.entries(h).map(([n,v])=>"("+literal(n)+","+literal(v)+")").join(",")+"]";
  function replyTerm(raw,ok) {
    if(!ok||raw===null||typeof raw!=="object"||Array.isArray(raw))return "none";
    const created=typeof raw.created_at==="string"?Math.floor(Date.parse(raw.created_at)/1000):NaN;
    return "(some ⟨"+[optionString(raw.id),raw.type==="file",typeof raw.mime_type==="string",
      optionInt(raw.size_bytes),optionInt(created),optionString(raw.filename)].join(",")+"⟩)";
  }
  definitions.push("private def traceDigest (s : String) : String := "+
    headers.map((h,i)=>"if s = "+strUnits(root+"\0"+JSON.stringify(Object.entries(h)))+" then "+literal(scopes[i])+" else ").join("")+'""');
  let timeline="([] : List IndexEvent)",sequence=0;
  async function exercise(h,v,body,status=200) {
    const stamp=++sequence, prior=timeline;
    const base={id:"receipt-"+stamp,type:"file",mime_type:"image/png",size_bytes:3,
      filename:"response.png",created_at:"2026-01-01T00:00:00.987Z"};
    const raw=typeof body==="function"?body(base):{...base,...body};
    let event;
    const fetch=async(url,opts)=>{
      assert.equal(url,root+"/files");assert.equal(opts.method,"POST");
      const hdr=Object.fromEntries(new Headers(opts.headers));
      for(const [n,val] of Object.entries(h))assert.equal(hdr[n],val);
      const part=opts.body.get("file");
      assert.equal(part.type,"image/png");
      const data=Array.from(new Uint8Array(await part.arrayBuffer()));
      const seconds=Number(opts.body.get("expires_after[seconds]"));
      event="exchange"+stamp;
      definitions.push("private def "+event+" : Post := ⟨"+headerTerms(h)+","+literal(v.variantId)+",⟨"+
        literal(data)+",.png,"+literal(part.name)+","+optionInt(seconds)+"⟩,"+replyTerm(raw,status>=200&&status<300)+"⟩");
      return Response.json(raw,{status});
    };
    const connection={baseURL,headers:h,models:[],defaults:{thinking:"disabled"},maxTokens:10};
    const req=new RequestFiles(new Store({index:historyIndex,now:()=>100,fetch}),connection,policy,new AbortController().signal,()=>{});
    const attachments=new Map([[v.attachment.attachmentId,v]]),beforeCount=accepted.length;
    let ids;
    try {ids=await req.resolveAll(attachments);}
    catch(err){
      assert.equal(err.name,"FileResolutionFailure");
      assert.equal(err.cause?.code,status===503?"SERVER":"INVALID_RESPONSE");
      assert.ok(event);
    }
    let returned="";
    if(ids){
      const msg=serialize({model:"fixture",reasoningEffort:"off"},connection,
        [{role:"user",content:[{type:"image",attachment:v.attachment}]}],attachments,()=>({}),undefined,ids);
      returned=msg.messages[0].content.find(b=>b.type==="image").source.file_id;
    }
    const current="history"+stamp;
    if(event){
      // The commit is invoked only if the Files client and store decode the reply.
      const storedCandidate=accepted.slice(beforeCount);
      assert.ok(storedCandidate.length<=1);
      const observed=storedCandidate[0]?.candidate;
      oracleFile.observe("selectedFile (candidate traceDigest "+event+")",observed?.fileId??"");
      oracleFile.observe("((candidate traceDigest "+event+").map Row.expiry).getD 0",observed?.expiresAt??0);
      definitions.push("private def "+current+" : List IndexEvent := .post "+event+" 100 0 :: "+prior);
      timeline=current;
    }else{assert.equal(accepted.length,beforeCount);assert.ok(returned);}
    const worker="⟨"+literal(v.attachment.attachmentId)+","+prior+",[],(fun _ => none),false,0,100,100,0,"+
      (event?"some "+event:"none")+"⟩";
    const resolve="recordedResult "+grantFor(h)+" traceDigest (fun _ => some "+literal(v.variantId)+")";
    oracleFile.observe("(pickFile ("+resolve+") ["+worker+"] "+literal(v.attachment.attachmentId)+').getD ""',returned);
    const data=await fs.readFile(historyPath,"utf8").catch(e=>{if(e.code==="ENOENT")return '{"records":[]}';throw e;});
    oracleFile.observe("files (replay traceDigest "+timeline+")",JSON.parse(data).records.map(r=>r.fileId));
    return {sent:!!event,returned};
  }
  for(const invalid of [{id:""},{id:1},{type:"other"},{size_bytes:-1},{size_bytes:2},{size_bytes:1.5},
    {size_bytes:"3"},{size_bytes:2**53},{created_at:"invalid"},{created_at:"1960-01-01T00:00:00Z"},
    {mime_type:undefined},{filename:""},()=>[],()=>null]){
    assert.deepEqual(await exercise(headers[0],version,invalid),{sent:true,returned:""});
  }
  assert.deepEqual(await exercise(headers[0],version,{},503),{sent:true,returned:""});
  const uploaded=await exercise(headers[0],version,{});
  assert.ok(uploaded.sent&&uploaded.returned);
  assert.deepEqual(await exercise(headers[0],version,{}),{sent:false,returned:uploaded.returned});
  const independent=await exercise(headers[1],version,{});
  assert.ok(independent.sent&&independent.returned!==uploaded.returned);
  await historyIndex.clear(scopes[0]);
  definitions.push("private def cleared : List IndexEvent := .clear "+literal(scopes[0])+" :: "+timeline);
  timeline="cleared";
  assert.deepEqual(await exercise(headers[1],version,{}),{sent:false,returned:independent.returned});
  const replacement=await exercise(headers[0],version,{});
  assert.ok(replacement.sent&&replacement.returned!==uploaded.returned);
  // Both stores miss before either POST completes. Let the real index lock
  // decide the order; both workers must serialize the accepted reply's id.
  const racePrior=timeline, tickets=[];
  const contenders=await Promise.all([0,1].map(async i=>{
    const id="contender-"+i, h=headers[0], v=newer, label="contender"+i;
    const connection={baseURL,headers:h,models:[],defaults:{thinking:"disabled"},maxTokens:10};
    const fetch=async(url,opts)=>{
      if(opts.method==="DELETE"){
        assert.equal(decodeURIComponent(new URL(url).pathname.split("/").at(-1)),id);
        return Response.json({type:"file_deleted",id});
      }
      assert.equal(opts.method,"POST");assert.equal(url,root+"/files");
      const part=opts.body.get("file"), raw={id,type:"file",mime_type:"image/png",size_bytes:3,
        filename:"receipt.png",created_at:"2026-01-02T00:00:00.901Z"};
      assert.equal(new Headers(opts.headers).get("x-api-key"),h["x-api-key"]);
      const bytes=Array.from(new Uint8Array(await part.arrayBuffer()));
      definitions.push("private def "+label+" : Post := ⟨"+headerTerms(h)+","+literal(v.variantId)+",⟨"+
        literal(bytes)+",.png,"+literal(part.name)+","+optionInt(Number(opts.body.get("expires_after[seconds]")))+
        "⟩,"+replyTerm(raw,true)+"⟩");
      tickets.push(id);
      await until(()=>tickets.length===2);
      return Response.json(raw);
    };
    const req=new RequestFiles(new Store({index:new RecordingIndex(historyPath),now:()=>100,fetch}),
      connection,policy,new AbortController().signal,()=>{});
    const images=new Map([[v.attachment.attachmentId,v]]);
    const ids=await req.resolveAll(images);
    const output=serialize({model:"fixture",reasoningEffort:"off"},connection,
      [{role:"user",content:[{type:"image",attachment:v.attachment}]}],images,()=>({}),undefined,ids);
    const result=accepted.find(e=>e.candidate.fileId===id).outcome;
    return {label,id,accepted:result.accepted,file:output.messages[0].content.find(b=>b.type==="image").source.file_id};
  }));
  assert.equal(contenders.filter(x=>x.accepted).length,1);
  const won=contenders.find(x=>x.accepted),lost=contenders.find(x=>!x.accepted);
  for(const item of contenders){
    assert.equal(item.file,won.id);
    const during=item.accepted?"[]":"[.post "+won.label+" 100 0]";
    const worker="⟨"+literal(newer.attachment.attachmentId)+","+racePrior+","+during+
      ",(fun _ => none),false,0,100,100,0,some "+item.label+"⟩";
    const run="recordedResult "+grantFor(headers[0])+" traceDigest (fun _ => some "+literal(newer.variantId)+")";
    oracleFile.observe("(pickFile ("+run+") ["+worker+"] "+literal(newer.attachment.attachmentId)+').getD ""',item.file);
  }
  const afterRace="(.post "+lost.label+" 100 0 :: .post "+won.label+" 100 0 :: "+racePrior+")";
  oracleFile.observe("files (replay traceDigest "+afterRace+")",
    JSON.parse(await fs.readFile(historyPath,"utf8")).records.map(r=>r.fileId));
  console.log("DSH Files upload index: "+oracleFile.write()+" observations; "+issued.length+" uploads and "+removed.length+" deletions in the concurrent fixture, "+(sequence+contenders.length)+" receipt-history requests");
};
