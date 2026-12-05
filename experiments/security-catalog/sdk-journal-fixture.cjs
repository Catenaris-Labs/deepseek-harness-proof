// Checkpoint a live SDK step through the SessionStore and the installed JSONL
// tracker. The temporary backend has one process and no competing kernel lease.
const assert=require("node:assert/strict");
const fs=require("node:fs/promises"),path=require("node:path");
module.exports=function makeCheckpoint({file,load,declarations,methods,fixture,Disk,reader,
  installCheckpoint,util,out}) {
  const {SessionStore,session,format,errors}=fixture;
  const spec=file("session/session-persistence/src/storage-contract.ts");
  const helpers=load(declarations(spec,["assertContiguous","materializeAppendBatch","materializeCreateHeader"]),
    "({assertContiguous,materializeAppendBatch,materializeCreateHeader})",{...util,...errors});
  const storage=file("session/session-persistence-jsonl/src/storage.ts");
  const {JsonlSessionHandle,JsonlBackendTracker}=load(declarations(storage,["JsonlSessionHandle","JsonlBackendTracker"]),
    "({JsonlSessionHandle,JsonlBackendTracker})",{...helpers,...errors,brandString:x=>x,
      LIVE_WRITE_BATCH_MAX_DELAY_MS:200,setTimeout:()=>1,clearTimeout:()=>{}});
  const Service=methods(file("session/session-persistence-jsonl/src/index.ts"),["create","open","releaseHandle"],{
    ...format,...session,...errors,...helpers,JsonlSessionHandle
  });
  return async function checkpoint(header,current,web,failListener,compression,absent) {
    const root=await fs.mkdtemp(path.join(out,"sdk-journal-"));
    const tracker=new JsonlBackendTracker("jsonl"), callbacks=new Map(),checks=[];
    const disk=Object.assign(new Disk(),{root,compression,coldLogMemo:new Map(),tracker,
      ensureRootEncoding:async()=>{},rejectExistingLog:async()=>{},rejectOppositeArtifact:async()=>{},
      acquireWriteLease:async()=>({release:async()=>{}}),findLog:async()=>undefined,
      releaseHandle:Service.prototype.releaseHandle});
    const ctx={inject(){},logger:{warn(message){throw Error(message);}},
      effect(setup){
        const operation=setup();
        const disposers=typeof operation==="function"?[operation]:Array.from(operation);
        return async()=>{for(const dispose of disposers.reverse())await dispose();};
      },
      on(name,fn){
        const listeners=callbacks.get(name)??[];
        callbacks.set(name,listeners);
        listeners.push(fn);
        return ()=>{const i=listeners.indexOf(fn);if(i!==-1)listeners.splice(i,1);};
      },
      events:{dispatch:(_mode,[,name])=>callbacks.get(name)||[]}};
    const store=ctx.sessions=new SessionStore(ctx);
    const uninstall=tracker.install(ctx);
    const handle=absent?undefined:await Service.prototype.create.call(disk,header);
    let releaseLookup,unwind;
    if(absent){
      let started;
      const lookup=new Promise(resolve=>{started=resolve;});
      const blocked=new Promise(resolve=>{releaseLookup=resolve;});
      disk.findLog=async()=>{started();await blocked;return undefined;};
      unwind=assert.rejects(Service.prototype.open.call(disk,header.id,"write"),errors.SessionPersistenceNotFoundError);
      await Promise.race([lookup,unwind.then(()=>{throw Error("missing pending lookup");})]);
    }
    const detach=store.enter(current);
    store.announce(current);
    installCheckpoint(ctx);
    if(failListener)ctx.on("session/flush",()=>{throw Error("fixture secondary listener");});
    const filename=format.logPath(root,header.cwd,header.id,compression);
    const emptyPeer=fixture.Session.fromRestore(header.id,[],header,0,"detached",fixture.stockProjections);
    await assert.rejects(store.flush(emptyPeer),/not live/);
    let readCount=0;
    async function inspect(visit) {
      const rows=visit.rows=current.snapshotEvents();
      if(handle){
        assert.equal(tracker.writers.get(header.id),handle);
        const cold=await reader(root,compression).readStoredLog(filename,header.id);
        assert.deepEqual(cold.events,rows);
        assert.equal(handle.state.cursor,rows.length);
        visit.synced=cold.events;readCount++;
      }else{
        assert.equal(tracker.writers.get(header.id),null);
        await assert.rejects(fs.stat(filename),{code:"ENOENT"});
        visit.synced=[];
      }
    }
    web.checkpoint=async(exec,next)=>{
      assert.equal(exec.agent.session,current);
      const visit={id:exec.callId,name:exec.name,args:exec.arguments,before:handle?.state.cursor??0};
      checks.push(visit);
      try{
        return await callbacks.get("tools/execute")[0](exec,async()=>{
          await inspect(visit);visit.passed=true;return next();
        });
      }catch(e){
        if(!failListener || e.message!=="fixture secondary listener")throw e;
        await inspect(visit);throw e;
      }
    };
    return {checks,get reads(){return readCount;},async close(){
      // Quiesce the writer before removing the temporary directory.
      try{
        if(releaseLookup){releaseLookup();await unwind;assert.ok(!tracker.writers.has(header.id));}
        await handle?.close();
        detach();
        const detachReplacement=store.enter(emptyPeer);
        try{
          store.announce(emptyPeer);
          let ran=false;
          await assert.rejects(callbacks.get("tools/execute")[0]({agent:{session:current},signal:new AbortController().signal},
            ()=>{ran=true;}),/not live/);
          assert.equal(ran,false);
        }finally{detachReplacement();}
      }finally{try{await uninstall();}finally{await fs.rm(root,{recursive:true,force:true});}}
    }};
  };
};
