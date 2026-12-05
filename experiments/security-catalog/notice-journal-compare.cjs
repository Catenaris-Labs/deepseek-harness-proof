// The manager creates the notice and selects its live parent. The Agent and
// Inbox then publish through the installed Session and JSONL writer hooks.
const assert=require("node:assert/strict"),fs=require("node:fs/promises"),path=require("node:path");
const {randomBytes}=require("node:crypto");
module.exports=function fixture(compiler,dsh,out) {
  const {execFileSync}=require("node:child_process");
  const {file,methods,load}=require("./source-fixture.cjs")(compiler,dsh);
  const {oracle,literal}=require("./oracle.cjs");
  const fixture=require("./session-format-fixture.cjs")(compiler,dsh);
  const {format,zstd,Session}=fixture;
  const makeReader=require("./cold-reader-fixture.cjs")(compiler,dsh,fixture);
  const storage=file("session/session-persistence-jsonl/src/index.ts");
  const inboxSource=file("core/agent-loop/src/inbox.ts");
  const Inbox=methods(inboxSource,["splice","mutate"]);
  const apply=inboxSource.statements.flatMap(n=>n.declarationList?.declarations||[])
    .find(n=>n.name.text==="inboxProjectionDefinition").initializer.expression.properties.find(n=>n.name?.text==="apply");
  const fold=load("const fold={"+apply.getText()+"}","fold.apply");
  const Agent=methods(file("core/agent-loop/src/agent.ts"),["send","inject","followup","steer","wakeDriver"],
    {abortedCancelCause:signal=>signal.aborted?signal.reason:undefined});
  let id;
  const manager=require("./child-settlement-compare.cjs")(compiler,dsh,out,()=>id);
  const defs=['open NoticeJournal ChildSettlement Checkpoint AuditQueue',
    'private def ident : Identity := ⟨"run","local","child","parent",1,true⟩',
    'private def render (n : Nat) := "{\\"id\\":"++toString n++"}"',
    `private def add (id : String) (q : Inbox) (ad : Admission) (active same closing idle : Bool) (r : Report Nat) :=
       commit ident true "parent" (fun _ => some ⟨active,if same then 1 else 2,closing,if idle then "idle" else "busy"⟩) ad q r render id`,
    'private def view (e : Row) := #[e.owner,toString e.seq,e.tag,e.lane,toString e.start,e.messageId,e.kind,e.form,e.sender,e.reason,e.valueText.getD "absent"]',
    'private def afterIO (s : State Row) (ops : List (DiskAction Row)) := (ops.flatMap lowerDisk).foldl step s'];
  const check=oracle(out,"NoticeJournalObservations","NoticeJournal",defs);
  const coldDefs=["open NoticeRecovery LogScan", "set_option maxRecDepth 16000", "set_option maxHeartbeats 2000000",
    "private def bytes (s : String) : Bytes := s.toUTF8.data.toList",
    `private def decode (lines : Array String) (p : Prefix Nat) (b : Bytes) : LogScan.Row Nat :=
      if (lines[p.events.length]?).any (fun l => bytes l == b) then .good "agent/inbox/spliced" p.events.length else .badJson`];
  const reads=oracle(out,"NoticeRecoveryObservations","NoticeRecovery",coldDefs);
  let serial=0;
  async function run(c,session,store,writer) {
    const root=await fs.mkdtemp(path.join(out,"notice-journal-"));
    let failSync=false,failAppend=false,failInserted=false;
    const Disk=methods(storage,["persistBatch","materialize","materializePosix","syncDirPosix","writeSyncedTempFile",
      "encodeMaterialization","encodeEventBatch","appendLines","rollbackAppend"],{
      ...format,...zstd,...fs,dirname:path.dirname,randomBytes,
      async open(dest,flag,...args){
        const fd=await fs.open(dest,flag,...args);
        if(flag!=="a") return fd;
        return {stat:()=>fd.stat(),writeFile:data=>fd.writeFile(data),close:()=>fd.close(),sync:async()=>{
          if(failSync) throw Error("fixture append fsync");
          await fd.sync();
        }};
      }
    });
    try {
      writer.storage=Object.assign(new Disk(),{root,compression:c.compression,coldLogMemo:new Map(),tracker:{materialized(){}},
        ensureRootEncoding:async()=>{},rejectOppositeArtifact:async()=>{},rejectExistingLog:async()=>{}});
      writer.header={version:4,id:session.id,cwd:"/fixture",isSeeded:false,createdAt:1700000000000};
      let lanes={"next-turn":[],"next-step":[]};
      const append=session.append;
      session.append=(type,data)=>{
        if(failAppend) throw Error("fixture before commit");
        const ev=append(type,data);lanes=fold(lanes,ev);return ev;
      };
      const inbox=Object.assign(new Inbox(),{session,readState:()=>lanes,dispatch:{emit(){
        if(failInserted)throw Error("fixture after commit");
      }}});
      const parent=Object.assign(new Agent(),{inbox,lifetimeSignal:new AbortController().signal,
        setPhase(phase){this.phase=phase;},loopCtx:{agents:{withInitiator:()=>Promise.resolve()}}});
      let state="({} : State Row)";
      const name=kind=>kind+serial++;
      function projected(ev) {
        assert.equal(ev.data.inserted.length,1);
        const m=ev.data.inserted[0],value=m.content.find(b=>b.text?.startsWith("Structured result: "));
        return [session.id,String(ev.seq),ev.type,ev.data.target,String(ev.data.start),m.id,m.source.kind,
          m.source.form,m.source.senderSessionId,m.source.stopReason,value?.text??"absent"];
      }
      const output=await fs.realpath(root);
      const dest=format.logPath(output,writer.header.cwd,session.id,c.compression);
      async function cold() {
        const raw=await fs.readFile(dest);
        let bytes=raw;
        if (c.compression==="zstd") {
          const {frames,tornStart}=zstd.scanZstdFrames(raw);
          assert.equal(tornStart,undefined);
          const decoder=zstd.createZstdFrameDecoder();
          try {bytes=Buffer.concat(Array.from(decoder.decode(raw,frames),buf=>Buffer.from(buf)));}
          finally {decoder.close();}
        }
        const cut=bytes.indexOf(10)+1;
        const scanner=new format.SessionLogScanner(bytes.subarray(0,cut),"strict");
        scanner.write(bytes.subarray(cut));
        const result=scanner.finish();
        assert.equal(result.meta.id,session.id);
        assert.equal(result.committedBytes,bytes.length);
        const stored=await makeReader(output,c.compression).readStoredLog(dest,session.id);
        assert.deepEqual(stored.events,result.events);
        const restored=Session.fromRestore(session.id,stored.events,stored.meta,stored.inheritedEventCount,stored.eventState);
        assert.deepEqual(restored.log.slice(0,stored.events.length),stored.events);
        const lines=session.log.slice(0,writer.state.cursor).map(format.eventLine);
        const name="snapshot"+serial++;
        const body=bytes.subarray(cut).toString("utf8");
        // Split across the first JSON record to exercise byte framing independently of lines.
        const split=body.indexOf("{")+1;
        const text=s=>JSON.stringify(s);
        coldDefs.push("private def "+name+" := [bytes "+text(body.slice(0,split))+",bytes "+text(body.slice(split))+"]");
        const model=(id,route,resolved)=>"(cold "+(c.compression==="zstd")+" "+literal(id)+' "parent" '+literal(route)+
          ' "canonical" '+resolved+" (fun _ => some "+name+") [] "+cut+" 0 (decode "+literal(lines)+") (fun _ => true))";
        reads.observe("("+model("parent","canonical","none")+".map List.toArray).toList.toArray",
          [stored.events.map(e=>e.seq)]);
        if (!failSync && stored.events.length>1) {
          // Each lookup opens a fresh backend; no prior read can satisfy it from the memo.
          const fresh=execFileSync(process.execPath,[require.resolve("./log-scan-compare.cjs"),compiler,dsh,out,
            "--cold-read",output,dest,session.id,c.compression,"restored-prefix"],{encoding:"utf8"});
          assert.deepEqual(JSON.parse(fresh),stored.events);
          const alias=path.dirname(dest)+"/./"+path.basename(dest),copy=path.join(output,"copy");
          await fs.copyFile(dest,copy);
          for (const [id,p,route,resolve] of [["parent",alias,"alias",'(some ("same","same"))'],
            ["parent",copy,"other",'(some ("copy","same"))'],["other",dest,"canonical","none"]]) {
            let reopened;
            try {reopened=await makeReader(output,c.compression).readStoredLog(p,id);}
            catch (err) {assert.match(err.message,/does not match header id|and cwd identify/);}
            reads.observe("("+model(id,route,resolve)+".map List.toArray).toList.toArray",
              reopened ? [reopened.events.map(e=>e.seq)] : []);
          }
        }
        return result.events;
      }
      async function submit(cfg) {
        const at=session.log.length;
        const {closing=false,idle=false,aborted=false,active=true,same=true,resident=false,
          parentClosing=false,inputClosed=false,dispose=false}=cfg;
        id=cfg.id;
        failAppend=!!cfg.failAppend;failInserted=!!cfg.failInserted;
        const ctl=new AbortController();if(aborted)ctl.abort({kind:"user"});
        const phase=idle?"idle":"running";
        parent.phase={kind:phase,abort:ctl,lastTurn:0};
        const laneTerm=k=>"["+lanes[k].map(m=>literal(m.id)).join(",")+"]";
        const q="⟨"+[laneTerm("next-turn"),laneTerm("next-step"),literal(phase),aborted,at].join(",")+"⟩";
        const ad="⟨"+[resident,parentClosing,!inputClosed,true,!failAppend].join(",")+"⟩";
        const report='(settle (ε := Unit) ident (.ok (⟨"completed",[],some 17,none⟩ : Report Nat)) '+dispose+' false false).offered';
        const candidate=name("candidate");
        defs.push("private def "+candidate+" := add "+literal(id)+" "+q+" "+ad+" "+
          [active,same,closing,idle].join(" ")+" "+report);
        const {delivered}=await manager.drive({captured:()=>({value:{id:17}})},{
          ...cfg,idle,forward:(method,m)=>parent[method==="queue"?"followup":method](m)
        });
        const added=session.log.slice(at);
        check.observe("("+candidate+".map view).toList.toArray",added.map(projected));
        if(failInserted){assert.equal(delivered,undefined);assert.equal(added.length,1);}
        const next=name("buffer");
        const writerFor=c.backend && c.owned ? '(fun sid => if sid = "parent" then some 0 else none)' : '(fun _ => none)';
        defs.push("private def "+next+" := recordAt "+writerFor+" 0 "+state+" "+candidate);
        state=next;
        check.observe("("+state+".buffered.map view).toArray",writer.buffered.map(projected));
      }
      let priorBytes=Buffer.alloc(0),priorCursor=0;
      async function flush(materialized,fail) {
        failSync=fail;
        if(fail) await assert.rejects(store.flush(session)); else await store.flush(session);
        const model=name("disk");
        defs.push("private def "+model+" := afterIO "+state+" [.beginWrite,.finishWrite "+materialized+
          (fail?' (fun op => if op = "file-sync" then .failed else .ok)':' (fun _ => .ok)')+"]");
        state=model;
        const bytes=await fs.readFile(dest);
        if(fail) {
          assert.deepEqual(bytes,priorBytes);
          assert.equal(writer.state.cursor,priorCursor);
        } else {
          const batch=session.log.slice(priorCursor,writer.state.cursor);
          const header=materialized ? priorBytes : Buffer.from(await writer.storage.encodeMaterialization(writer.header,0,[]));
          const suffix=Buffer.from(await writer.storage.encodeEventBatch(batch));
          assert.deepEqual(bytes,Buffer.concat([header,suffix]));
          priorBytes=bytes;
          priorCursor=writer.state.cursor;
        }
        const events=await cold();
        assert.deepEqual(events,session.log.slice(0,writer.state.cursor));
        check.observe("("+state+".ack.map view).toArray",events.map(projected));
        check.observe("("+state+".buffered.map view).toArray",writer.buffered.map(projected));
      }
      await submit({id:"one",idle:true});
      await assert.rejects(fs.stat(dest),{code:"ENOENT"});
      if (!c.owned || !c.backend) {
        await store.flush(session);
        assert.equal(session.log.length,1);
        assert.equal(writer.state.cursor,0);
        check.observe(state+".ack.length",writer.state.cursor);
        await assert.rejects(fs.stat(dest),{code:"ENOENT"});
        return;
      }
      await flush(false,false);
      for(const cfg of [{id:"two",aborted:true},{id:"three",closing:true,aborted:true,resident:true,inputClosed:true},
        {id:"one"},{id:"four",resident:true,inputClosed:true},{id:"five",resident:true,parentClosing:true},
        {id:"six",active:false},{id:"seven",same:false},{id:"eight",failAppend:true},
        {id:"nine",failInserted:true},{id:"ten",resident:true,dispose:true}]) await submit(cfg);
      await flush(true,true);await flush(true,false);
    } finally {await fs.rm(root,{recursive:true,force:true});}
  }
  return {run,write:()=>check.write(),writeRecovery:()=>reads.write()};
};
