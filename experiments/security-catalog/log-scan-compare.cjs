const fs=require("node:fs/promises"), path=require("node:path"), assert=require("node:assert/strict");
const {scheduler}=require("node:timers/promises");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {format,zstd,Session,session,adoptSessionEvent,errors}=require("./session-format-fixture.cjs")(compiler,dsh);
const {oracle,literal:L}=require("./oracle.cjs");
const defs=["open LogScan PromptHistory","set_option maxRecDepth 10000","set_option maxHeartbeats 800000",
  'private def bs (s : String) : Bytes := s.toUTF8.data.toList',
  'private def sliced (width : Nat) : Nat → Bytes → List Bytes | 0,_ => [] | fuel+1,b => if b.isEmpty then [] else b.take width :: sliced width fuel (b.drop width)',
  'private def bytesView (xs : Bytes) := (xs.map UInt8.toNat).toArray',
  'private def summary (r : Option (Restored Event)) (rid : String) : Array Nat := match r with | none => #[] | some v => #[v.events.length,v.inherited,v.committed,if (indexed v.inherited v.events).cache.known rid then 1 else 0]'];
const audit=oracle(out,"LogScanObservations","LogScan",defs);
const engine=file("session/session-persistence-jsonl/src/index.ts"),generation=file("session/session-persistence-jsonl/src/generation.ts");
const core=file("core/session/src/index.ts"),contract=file("session/session-persistence/src/storage-contract.ts");
const pick=(tree,ids,env={})=>load(declarations(tree,ids),"({"+ids.join(",")+"})",env);
const validation=pick(contract,["assertStoredId","validateStoredEvents"],{...session,...errors,adoptSessionEvent});
const {readStableSnapshot}=pick(generation,["identity","readStableSnapshot"]);
const fileOps={stat:p=>fs.stat(p,{bigint:true}),readFile:(p,signal)=>fs.readFile(p,{signal})};
const helpers=pick(engine,["assertZstdHeaderFrame","fileRevision","freezeStoredEvent","freezeStoredEvents","COLD_LOG_MEMO_MAX_ENTRIES",
  "ZSTD_DECODE_YIELD_INTERVAL_MS"],{brandString:x=>x});
const Disk=methods(engine,["encodeMaterialization","encodeEventBatch","readStoredLog","decodeStoredLog","readZstdPrefix",
  "assertStoredIdentity","locate","memoizeStoredLog"],{...format,...zstd,...validation,...session,...helpers,scheduler,stat:fs.stat,
  readStableJsonlFile:(p,s)=>readStableSnapshot(p,s,fileOps),...errors});
const controller=methods(file("api/session-controller/src/commands.ts"),["hasPromptRequest"],session);
const leanList=xs=>"["+xs.join(",")+"]";
const text=s=>JSON.stringify(s); // JSON escaping is also Lean-compatible for these printable fixture strings.
let serial=0;
let rewrite;
function msg(id,rpcId,kind="user"){
  return {role:"user",id,source:{kind,rpcId},content:[{type:"text",text:"多行\n正文🌲"}]};
}
function term(m){return "⟨"+[L(m.id),L(m.source.kind),"some "+L(m.source.rpcId)].join(",")+"⟩";}
function eventTerm(e) {
  const inserted=e.type==="agent/inbox/spliced"?e.data.inserted:[];
  const single=e.type==="user/message"?term(e.data):'⟨"","",none⟩';
  return "⟨"+e.seq+","+L(e.type)+","+single+","+leanList(inserted.map(term))+"⟩";
}
async function recoverableRows() {
  const head=Buffer.from(JSON.stringify(format.toHeaderLine({version:4,id:"recovery",createdAt:1,isSeeded:false}))+"\n");
  const splice=(seq)=>({seq,type:"agent/inbox/spliced",time:seq,data:{target:"next-turn",start:0,inserted:[msg("m"+seq,"R"+seq)]}});
  const a=format.eventLine(splice(0)),b=format.eventLine(splice(1));
  const invalidSeq=format.eventLine(splice(99));
  const end=JSON.stringify({seq:1,time:1,type:"turn/end",data:{turn:1,reason:"completed"}});
  const probes=new Map([[a,'.good "agent/inbox/spliced" 0'],[b,'.good "agent/inbox/spliced" 1'],
    [invalidSeq,'.badEvent "agent/inbox/spliced"'],[end,'.good "turn/end" 1'],["?",".badJson"]]);
  for(const mode of ["strict","recoverable"])for(const rows of [[a,b],[a,"?"],[a,"?",b],[a,invalidSeq,b],[a,"?",end],[a,invalidSeq,end]]) {
    const result=rows.reduce((state,row)=>{
      if(!state)return state;
      try{state.write(Buffer.from(row+"\n"));return state;}catch{return undefined;}
    },new format.SessionLogScanner(head,mode));
    const expected=result ? [result.finish()].map(v=>[v.events.length,v.committedBytes]) : [];
    const bvals=leanList(rows.map(r=>"bs "+text(r)));
    const decision=[...probes].map(([r,tag])=>"if b == bs "+text(r)+" then "+tag+" else ").join("")+".forbidden";
    audit.observe('((LogScan.scan '+L(mode)+' (fun _ b => '+decision+') (start '+head.length+' : Prefix Nat) '+bvals+
      ').map (fun p => #[p.events.length,p.committed])).toList.toArray',expected);
  }
}
async function flushedPrefix(raw) {
  const {createZstdCompress,constants}=require("node:zlib");
  const stream=createZstdCompress(),parts=[];
  stream.on("data",b=>parts.push(b));
  const ended=new Promise((resolve,reject)=>{stream.on("end",resolve);stream.on("error",reject);});
  stream.write(raw);
  await new Promise((resolve,reject)=>stream.flush(constants.ZSTD_e_flush,e=>e?reject(e):resolve()));
  const partial=Buffer.concat(parts);
  stream.end();await ended;
  return partial;
}

async function scenario(root,compression,seeded) {
  const id="fixture"+serial, meta={version:4,id,createdAt:1000,isSeeded:seeded,...seeded?{parentSession:"parent"}:{}};
  const events=[], append=(type,data)=>events.push({seq:events.length,type,time:1000+events.length,data,...type==="user/message"?{surfaceOp:"append"}:{}});
  const splice=m=>append("agent/inbox/spliced",{target:"next-turn",start:0,inserted:[m]});
  if(seeded){splice(msg("p","P"));append("session/end-seed",{inherited:true});}
  splice(msg("a","A"));append("user/message",msg("a","D"));splice(msg("b","B","retry"));
  const cut=seeded?1:0;
  const device=()=>Object.assign(new Disk(),{root,compression,coldLogMemo:new Map()});
  const encoder=device();
  const header=Buffer.from(JSON.stringify(format.toHeaderLine(meta,seeded?cut:undefined))+"\n");
  const upto=events.length-(seeded ? 2 : 1);
  const first=Buffer.from(await encoder.encodeMaterialization(meta,cut,events.slice(0,upto)));
  const last=Buffer.from(await encoder.encodeEventBatch(events.slice(upto)));
  const dest=format.generationLogPath(root,meta.cwd,id,4,compression);
  await fs.mkdir(path.dirname(dest),{recursive:true});
  const names=events.map((e,i)=>{
    const name="row"+serial+"x"+i;
    defs.push("private def "+name+" : Record Event := ⟨bs "+text(format.eventLine(e))+","+L(e.type)+","+eventTerm(e)+"⟩");
    return name;
  });
  const table="table"+serial;
  defs.push("private def "+table+" : List (Record Event) := "+leanList(names));
  const decode="decode"+serial;
  defs.push("private def "+decode+" (_ : Prefix Event) (b : Bytes) : Row Event := match "+table+
    '.find? (fun r => r.1 == b) with | none => .badJson | some r => .good r.2.1 r.2.2');
  serial++;
  const reader=new controller();
  reader.promptReceipts=new WeakMap();
  const samples=[0,1,Math.floor(last.length/2),last.length-1,last.length].map(n=>({bytes:last.subarray(0,n),complete:n===last.length}));
  if(compression==="zstd"){
    const bytes=await flushedPrefix(format.eventLines(events.slice(upto))+"\n"+'{"partial"');
    samples.push({bytes,complete:false,mustSalvage:true});
  }
  for (const {bytes,complete,mustSalvage} of samples) {
    const full=Buffer.concat([first,bytes]);
    const output=await fs.open(dest,"w");
    try{await output.writeFile(full);await output.sync();}finally{await output.close();}
    const cold=await device().readStoredLog(dest,id);
    assert.equal(cold.status,"current");
    assert.deepEqual(cold.events,events.slice(0,cold.events.length));
    const view=Session.fromRestore(id,cold.events,cold.meta,cold.inheritedEventCount,cold.eventState);
    assert.deepEqual(view.snapshotEvents().slice(0,cold.events.length),cold.events);
    let tailBytes, partCount=upto;
    if(complete){partCount=events.length;tailBytes=Buffer.alloc(0);}
    else if(compression==="none")tailBytes=bytes;
    else {try{tailBytes=await zstd.decompressZstdPrefix(bytes);}catch{tailBytes=Buffer.alloc(0);}}
    const extra="extra"+serial++;
    defs.push("private def "+extra+" : Bytes := "+leanList([...tailBytes]));
    const chunks="[(wire (bytesOf ("+table+".take "+partCount+"))),"+extra+"]";
    const read="read"+serial++;
    defs.push("private def "+read+" := readBody "+decode+" "+header.length+" "+cut+" false "+chunks+" (fun _ => true)");
    const committed=header.length+events.slice(0,cold.events.length).reduce((a,e)=>a+Buffer.byteLength(format.eventLine(e))+1,0);
    for(const rid of ["P","A","B","D"])audit.observe("summary "+read+" "+L(rid),
      [cold.events.length,cold.inheritedEventCount,committed,reader.hasPromptRequest(view,rid)?1:0]);
    if(compression==="none")audit.observe("("+read+".map Restored.committed).getD 0",cold.tornTruncateTo??full.length);
    if(compression==="zstd"){
      const torn=bytes.length>0 && !complete;
      if(mustSalvage)assert.deepEqual(cold.recoveredTail,events.slice(upto));
      const native="native"+serial++;
      const blocks="[(wire (bytesOf ("+table+".take "+partCount+")))]";
      const lastFrame=torn?"(some ("+first.length+","+extra+"))":"none";
      defs.push("private def "+native+" := readFrames "+decode+" "+header.length+" "+cut+" "+blocks+" "+lastFrame+" (fun _ => true)");
      audit.observe("("+native+".map (fun r => r.recoveredTail.length)).toList.toArray",[cold.recoveredTail.length]);
      const markerIds=events.filter(e=>e.type==="session/end-seed" && e.data.inherited===true).map(e=>e.seq);
      const marked="(fun (e : Event) => ("+leanList(markerIds)+" : List Nat).contains e.seq)";
      const known="recoveredKnown "+seeded+" "+marked+' ⟨0,"session/end-seed",⟨"","",none⟩,[]⟩ ';
      for(const rid of ["P","A","B","D"])audit.observe("("+known+L(rid)+" "+native+").toList.toArray",[reader.hasPromptRequest(view,rid)]);
      if(complete || mustSalvage){
        const execFile=require("node:util").promisify(require("node:child_process").execFile);
        const child=await execFile(process.execPath,[__filename,compiler,dsh,out,"--cold-read",root,dest,id]);
        const restored=JSON.parse(child.stdout);
        audit.observe("("+native+".map (fun r => r.view.events.length)).toList.toArray",[restored.rows]);
        for(const [i,rid] of ["P","A","B","D"].entries())audit.observe("("+known+L(rid)+" "+native+").toList.toArray",[restored.known[i]]);
      }
      audit.observe("("+native+".bind Recovery.truncateTo).toList.toArray",cold.tornTruncateTo===undefined?[]:[cold.tornTruncateTo]);
      for(const rid of ["P","A","B","D"])audit.observe("summary ("+native+".map Recovery.view) "+L(rid),
        [cold.events.length,cold.inheritedEventCount,committed,reader.hasPromptRequest(view,rid)?1:0]);
    }
    if (mustSalvage || (bytes.length===1 && !seeded) || (complete && seeded))
      await rewrite.sample({root,compression,dest,full,cold,device});
  }
  await assert.rejects(device().readStoredLog(dest,"another"),/does not match header id/);
  // Observe byte framing on the actual scanner, including UTF-8 split mid-codepoint.
  const body=Buffer.from(format.eventLines(events)+"\n");
  const clip=Buffer.concat([body,Buffer.from('{"partial"')]);
  for(const width of [1,7,45,clip.length]){
    const scanner=new format.SessionLogScanner(header);
    let count=0;
    for(let i=0;i<clip.length;i+=width){const b=clip.subarray(i,i+width);count++;scanner.write(b);}
    const result=scanner.finish();
    const layout="layout"+serial++;
    // Split at the same byte positions in Lean, including one-byte chunks.
    defs.push("private def "+layout+" := LogScan.chunks {} (sliced "+width+" "+count+" (wire (bytesOf "+table+") ++ bs "+text('{"partial"')+"))");
    audit.observe(layout+".lines.length",result.events.length);
    audit.observe("bytesView "+layout+".partialLine",[...clip.subarray(result.committedBytes-header.length)]);
  }
}
(async()=>{
  if(process.argv[5]==="--cold-read"){
    const [root,dest,id,compression="zstd",detail]=process.argv.slice(6);
    const disk=Object.assign(new Disk(),{root,compression,coldLogMemo:new Map()});
    const cold=await disk.readStoredLog(dest,id);
    const restored=Session.fromRestore(id,cold.events,cold.meta,cold.inheritedEventCount,cold.eventState);
    const query=new controller();query.promptReceipts=new WeakMap();
    if(detail==="events"){
      console.log(JSON.stringify({events:cold.events, known:["fresh0","fresh1"].map(r=>query.hasPromptRequest(restored,r)),
        inherited:cold.inheritedEventCount,cut:cold.tornTruncateTo,tail:cold.recoveredTail}));
      return;
    }
    console.log(JSON.stringify({rows:cold.events.length,known:["P","A","B","D"].map(r=>query.hasPromptRequest(restored,r))}));
    return;
  }
  rewrite=require("./cold-rewrite-compare.cjs")(compiler,dsh,out,format,zstd);
  const root=await fs.mkdtemp(path.join(out,"physical-log-"));
  try {await recoverableRows();for(const c of ["none","zstd"])for(const seeded of [false,true])await scenario(root,c,seeded);}
  finally{await fs.rm(root,{recursive:true,force:true});}
  await rewrite.finish();
  console.log("Recorded "+audit.write()+" physical session log observations.");
})().catch(e=>{console.error(e);process.exitCode=1;});
