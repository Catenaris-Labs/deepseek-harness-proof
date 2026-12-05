// Serialize actual append callbacks and exercise both native POSIX file write paths.
// Clock and public file header are fixed so the bytes of paired runs are comparable.
const fs=require("node:fs/promises"),path=require("node:path"),assert=require("node:assert/strict");
const {randomBytes}=require("node:crypto");
module.exports=function fixture(compiler,dsh,out){
  require("./extract-search-journal.cjs")(compiler,dsh,out);
  const {file,methods}=require("./source-fixture.cjs")(compiler,dsh);
  const time=1700000000123;
  const {Session,format,zstd}=require("./session-format-fixture.cjs")(compiler,dsh,class extends Date{static now(){return time;}});
  const Disk=methods(file("session/session-persistence-jsonl/src/index.ts"),
    ["persistBatch","materialize","materializePosix","syncDirPosix","writeSyncedTempFile",
      "encodeMaterialization","encodeEventBatch","appendLines","rollbackAppend"],
    {...format,...zstd,...fs,dirname:path.dirname,randomBytes});
  // Fail after a real append of seven bytes. Stock rollback opens its own
  // handle, truncates and syncs. The subsequent attempt uses the normal Disk.
  const failure = new Error("fixture short write");
  const Partial = methods(file("session/session-persistence-jsonl/src/index.ts"),
    ["persistBatch","encodeEventBatch","appendLines","rollbackAppend"], {
      ...format, ...zstd,
      async open(dest, flag) {
        const handle = await fs.open(dest, flag);
        if (flag !== "a") return handle;
        return {
          stat: () => handle.stat(), close: () => handle.close(), sync: () => handle.sync(),
          async writeFile(content) {
            await handle.writeFile(Buffer.from(content).subarray(0, 7));
            throw failure;
          }
        };
      }
    });
  const meta={version:4,id:"search-fixture",createdAt:time,isSeeded:false,cwd:"/fixture"};
  const header=JSON.stringify(format.toHeaderLine(meta));
  const q=JSON.stringify, ls=xs=>"["+xs.join(",")+"]", units=s=>ls(Array.from(s,c=>c.codePointAt(0)));
  const defs=["import JournalRetry","open Lean HarnessSecurity HarnessSecurity.SearchCredentialResult",
    'private def parse (s : String) : Option Authorization.Url := if s ∈ ["https://fixture.invalid/messages","https://fixture.invalid"] then some ⟨"https://fixture.invalid","","","fixture.invalid"⟩ else none'];
  const buffers=new Map(), frames=new Map(), tests=[], retries=[];
  let checks=0;
  const check=(term,value)=>{tests.push("#guard ("+term+") == "+value);checks++;};
  function bufferRef(bytes){
    const hex=bytes.toString("hex");
    if(!buffers.has(hex)){
      const n="buf"+buffers.size;buffers.set(hex,n);
      defs.push("private def "+n+" : ByteArray := ⟨#["+Array.from(bytes).join(",")+"]⟩");
    }
    return buffers.get(hex);
  }
  async function frame(text){
    if(!frames.has(text))frames.set(text,bufferRef(await zstd.compressZstdFrame(text)));
  }
  function start(){return Session.create(meta.id,[],meta);}
  async function observe({id,capture,record,unique,settled,sources,headerOnly}){
    defs.push(...sources);
    const all=capture.snapshotEvents();
    const actual=all.filter(e=>e.type==="web/deepseek-search-llm-request");
    assert.equal(actual.length,record.length);
    const slots=[],kept=new Map();
    let n=0;
    for(const event of all){
      if(event.type!=="web/deepseek-search-llm-request"){slots.push(".other "+q(format.eventLine(event)));continue;}
      const i=record[n++];assert.equal(event.time,time);
      const term=".search ⟨"+[i,id+"C",q(unique[i]),event.time].join(",")+"⟩";
      slots.push(term);kept.set(i,true);
    }
    for(const i of settled)if(!kept.has(i))slots.push(".search ⟨"+[i,id+"C",q(unique[i]),time].join(",")+"⟩");
    const second=capture.append("session/title",{title:"public tail"});
    const cut=headerOnly?0:Math.min(all.length,Math.max(1,all.length-1));
    const firstRows=all.slice(0,cut),nextRows=[...all.slice(cut),second];
    const firstSlots=slots.slice(0,cut),nextSlots=[...slots.slice(cut),".other "+q(format.eventLine(second))];
    const term=(name,cursor,sl)=>{defs.push("private def "+name+" := SearchJournal.lines (fun _ => "+id+"S) "+cursor+" "+ls(sl));return name;};
    const first=term(id+"First","0",firstSlots),next=term(id+"Next",first+".length",nextSlots);
    check(first,ls(firstRows.map(e=>q(format.eventLine(e)))));check(next,ls(nextRows.map(e=>q(format.eventLine(e)))));
    const files=[];
    for(const mode of ["none","zstd"]){
      const root=await fs.mkdtemp(path.join(out,"search-disk-"));
      try{
        const disk=Object.assign(new Disk(),{root,compression:mode,coldLogMemo:new Map(),tracker:{materialized(){}},
          ensureRootEncoding:async()=>{},rejectOppositeArtifact:async()=>{},rejectExistingLog:async()=>{}});
        // The new private directory has no previous generation. Use the stock
        // writer for encoding, no-overwrite link, write, sync, close and append.
        await disk.persistBatch(meta,firstRows,false,0);
        const dest=format.logPath(root,meta.cwd,meta.id,mode);
        const initial=await fs.readFile(dest);
        const partial = Object.assign(new Partial(), disk);
        await assert.rejects(partial.persistBatch(meta,nextRows,true,0), error => error === failure);
        const afterRollback = await fs.readFile(dest);
        assert.deepEqual(afterRollback, initial);
        files.push(afterRollback);
        await disk.persistBatch(meta,nextRows,true,0);
        const final=await fs.readFile(dest);
        assert.deepEqual(final.subarray(0,initial.length),initial);
        const delta=final.subarray(initial.length);
        const fstBody=format.eventLines(firstRows)+"\n", nxtBody=format.eventLines(nextRows)+"\n";
        if(mode==="zstd"){
          await frame(header+"\n");if(firstRows.length)await frame(fstBody);await frame(nxtBody);
          assert.equal(zstd.scanZstdFrames(initial).frames.length,firstRows.length?2:1);
          assert.equal(zstd.scanZstdFrames(delta).frames.length,1);
        }else{
          assert.equal(initial.toString(),header+"\n"+(firstRows.length?fstBody:""));assert.equal(delta.toString(),nxtBody);
        }
        const bytes=(stage,rows)=>"SearchJournal.bytes nativeFrame "+q(mode)+" "+stage+" "+rows;
        check(bytes("(.materialize "+q(header)+")",first),bufferRef(initial));
        check(bytes(".append",next),bufferRef(delta));
        const attempt = "JournalRetry.searchAttempt nativeFrame "+q(mode)+" (fun _ => "+id+"S) ";
        const failed = id+mode+"Failed";
        retries.push("private def "+failed+" := "+attempt+"⟨"+bufferRef(initial)+","+first+".length⟩ "+
          "⟨JournalRetry.faults [.write] 7,"+ls(nextSlots)+"⟩");
        check(failed+".file.contents",bufferRef(afterRollback));
        check(failed+".errors","[.write]");
        check("("+attempt+failed+".file ⟨JournalRetry.faults [],"+ls(nextSlots)+"⟩).file.contents",bufferRef(final));
        const history=ls([ls(firstSlots),ls(nextSlots)])+".foldl (SearchJournal.persist nativeFrame "+q(mode)+" "+q(header)+
          " (fun _ => "+id+"S)) ({} : SearchJournal.Image)";
        check("("+history+").contents",bufferRef(final));files.push(final);
      }finally{await fs.rm(root,{recursive:true,force:true});}
    }
    return files;
  }
  async function finish(){
    // Include isolated UTF-16 halves that a Lean String cannot represent, plus
    // control characters, combining marks and supplementary Unicode scalars.
    const alphabet=Array.from({length:32},(_,i)=>String.fromCharCode(i)).join("");
    const strings=[alphabet,'"\\\n\r\t',"/中文🧩e\u0301\u2028\u2029","\ud800A\udfff","\udfff\ud800","\ud800\udfff",""];
    for(const s of strings)check("SearchJournal.quote "+units(s),q(JSON.stringify(s)));
    for(const s of strings){
      const body={model:s,max_tokens:9007199254740991,messages:[{role:"user",content:[{type:"text",text:"Perform a web search for the query: "+s}]}],
        tools:[{type:"web_search_20250305",name:"web_search",max_uses:2}],thinking:{type:"disabled"}};
      const session=start();
      const event=session.append("web/deepseek-search-llm-request",{endpoint:"https://fixture.invalid/messages",apiVersion:s,body});
      const fields="⟨"+[units("https://fixture.invalid/messages"),units(s),units(s),units(s),9007199254740991,2].join(",")+"⟩";
      check("SearchJournal.eventLine "+fields+" "+event.seq+" "+event.time,q(format.eventLine(event)));
    }
    defs.push("private def nativeFrame (input : ByteArray) : ByteArray := "+
      [...frames].map(([text,b])=>"if input == "+q(text)+".toUTF8 then "+b+" else ").join("")+"ByteArray.empty");
    await fs.writeFile(path.join(out,"SearchJournalObservations.lean"),[...defs,...retries,...tests,""].join("\n"));
    console.log("Search journal source and file observations:",checks);
  }
  return {start,observe,finish};
};
