// Checkpoint a live SDK step through the SessionStore and the installed JSONL
// tracker. The temporary backend has one process and no competing kernel lease.
const assert=require("node:assert/strict");
const fs=require("node:fs/promises"),path=require("node:path");
module.exports=function makeCheckpoint({file,load,declarations,methods,fixture,Disk,reader,
  installCheckpoint,util,out,compiler,dsh}) {
  const {SessionStore,session,format,errors}=fixture;
  const spec=file("session/session-persistence/src/storage-contract.ts");
  const helpers=load(declarations(spec,["assertContiguous","materializeAppendBatch","materializeCreateHeader"]),
    "({assertContiguous,materializeAppendBatch,materializeCreateHeader})",{...util,...errors});
  const storage=file("session/session-persistence-jsonl/src/storage.ts");
  const {JsonlSessionHandle,JsonlBackendTracker}=load(declarations(storage,["JsonlSessionHandle","JsonlBackendTracker"]),
    "({JsonlSessionHandle,JsonlBackendTracker})",{...helpers,...errors,brandString:x=>x,
      LIVE_WRITE_BATCH_MAX_DELAY_MS:200,setTimeout:()=>1,clearTimeout:()=>{}});
  const Service=methods(file("session/session-persistence-jsonl/src/index.ts"),["create","open","releaseHandle"],{
    ...format,...session,...errors,...helpers,JsonlSessionHandle,dirname:path.dirname
  });
  const makeLoop=require("./writer-publication-runtime.cjs")(compiler,dsh,fixture);
  function environment(root,compression) {
    const tracker=new JsonlBackendTracker("jsonl"), callbacks=new Map();
    const disk=Object.assign(new Disk(),{root,compression,coldLogMemo:new Map(),tracker,
      ensureRootEncoding:async()=>{},rejectExistingLog:async()=>{},rejectOppositeArtifact:async()=>{},
      acquireWriteLease:async()=>({release:async()=>{}}),findLog:async()=>undefined,
      create:Service.prototype.create,releaseHandle:Service.prototype.releaseHandle});
    const agents=new Map();
    const ctx={inject(){},fiber:{state:"active",assertActive(){}},get:k=>k==="sessionPersistence"?disk:undefined,
      agents:{turnBoundaryOf:()=>({lastTurn:0}),async announce(){},get:k=>agents.get(k),
        enter(agent){assert.ok(!agents.has(agent.id));agents.set(agent.id,agent);return ()=>agents.delete(agent.id);}},logger:{warn(message){throw Error(message);}},
      effect(setup){
        const operation=setup();
        const disposers=typeof operation==="function"?[operation]:Array.from(operation);
        let done=false;return async()=>{if(done)return;done=true;for(const dispose of disposers.reverse())await dispose();};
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
    for(const projection of fixture.stockProjections)store.registerMessageProjection(projection);
    return {tracker,callbacks,disk,agents,ctx,store,uninstall};
  }
  // Fork the physical artifact so that recovery cannot affect the live tool.
  // Both real write-open/resume cycles below operate on the same copy.
  async function resumeCopy(header,compression,original) {
    const root=await fs.mkdtemp(path.join(out,"resume-copy-"));
    const filename=format.logPath(root,header.cwd,header.id,compression);
    const {disk,ctx,store,tracker,uninstall}=environment(root,compression);
    try {
      await fs.mkdir(path.dirname(filename),{recursive:true});
      await fs.copyFile(original,filename);
      const read=()=>reader(root,compression).readStoredLog(filename,header.id);
      Object.assign(disk,{open:Service.prototype.open,findLog:async id=>id===header.id?{currentPath:filename}:undefined,
        acquireLease:async()=>({release:async()=>{}}),requireStoredLog:read});
      const writes=[];
      const persist=disk.persistBatch.bind(disk);
      disk.persistBatch=async(meta,batch,...args)=>{
        await persist(meta,batch,...args);
        writes.push(batch);
      };
      const before=(await read()).events, announcements=[];
      ctx.on("session/created",session=>{
        assert.equal(store.get(header.id),session);
        announcements.push({session,events:session.snapshotEvents()});
      });
      async function resume() {
        const count=announcements.length;
        const published=await makeLoop(ctx).resume(ctx,{resumeSessionId:header.id});
        try {
          assert.equal(store.get(header.id),published.agent.session);
          const events=published.agent.session.snapshotEvents();
          assert.equal(announcements.length,count+1);
          assert.equal(announcements[count].session,published.agent.session);
          assert.deepEqual(announcements[count].events,events);
          assert.deepEqual((await read()).events,events);
          return events;
        } finally {await published.dispose();}
      }
      const first=await resume();
      assert.deepEqual(before.concat(writes.flat()),first);
      assert.equal(tracker.writers.has(header.id),false);
      const count=writes.length, bytes=await fs.readFile(filename);
      const second=await resume();
      assert.equal(writes.length,count);
      assert.deepEqual(second,first);
      assert.deepEqual(await fs.readFile(filename),bytes);
      return {before,first,second};
    } finally {try {await uninstall();} finally {await fs.rm(root,{recursive:true,force:true});}}
  }
  return async function checkpoint(header,detached,web,failListener,compression,absent) {
    const root=await fs.mkdtemp(path.join(out,"sdk-journal-"));
    const {tracker,callbacks,disk,agents,ctx,store,uninstall}=environment(root,compression);
    const checks=[];
    const published=absent?undefined:await makeLoop(ctx).createAgent(ctx,{sessionId:header.id,meta:header});
    const current=published?.agent.session??detached;
    const handle=published && tracker.writers.get(header.id);
    if(published){assert.ok(handle);assert.equal(store.get(header.id),current);assert.equal(agents.get(header.id),published.agent);}
    let releaseLookup,unwind;
    if(absent){
      let started;
      const lookup=new Promise(resolve=>{started=resolve;});
      const blocked=new Promise(resolve=>{releaseLookup=resolve;});
      disk.findLog=async()=>{started();await blocked;return undefined;};
      unwind=assert.rejects(Service.prototype.open.call(disk,header.id,"write"),errors.SessionPersistenceNotFoundError);
      await Promise.race([lookup,unwind.then(()=>{throw Error("missing pending lookup");})]);
    }
    const detach=absent?store.enter(current):undefined;
    if(absent)store.announce(current);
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
    return {checks,current,resumeCopy:()=>resumeCopy(header,compression,filename),agent:published?.agent,get reads(){return readCount;},async flushRead(){
      assert.ok(handle);
      await store.flush(current);
      const stored=await reader(root,compression).readStoredLog(filename,header.id);
      const reopened=fixture.Session.fromRestore(header.id,stored.events,stored.meta,stored.inheritedEventCount,
        stored.eventState,fixture.stockProjections);
      assert.deepEqual(reopened.snapshotEvents().slice(0,stored.events.length),stored.events);
      return stored.events;
    },async close(){
      // Quiesce the writer before removing the temporary directory.
      try{
        if(releaseLookup){releaseLookup();await unwind;assert.ok(!tracker.writers.has(header.id));}
        if(published)await published.dispose();else detach();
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

// Shared native Session and POSIX writer for file-backed turn tests.
module.exports.testRuntime=function testRuntime(compiler,dsh,out) {
  const fixture=require("./session-format-fixture.cjs")(compiler,dsh);
  const source=require("./source-fixture.cjs")(compiler,dsh);
  const io=require("./posix-journal-fixture.cjs")(compiler,dsh,fixture,source);
  const {installCheckpoint}=require("./waterfall-fixture.cjs")(compiler,dsh,fixture.createToolResultMessage);
  const valueSource=source.file("util/values/src/index.ts").statements.map(n=>n.getText())
    .filter(s=>!s.startsWith("import ")&&!s.startsWith("export {")).join("\n");
  const util=source.load(valueSource,"({snapshotJsonValue,isJsonValue,deepFreeze,assertNever})");
  const open=module.exports({...source,...io,fixture,installCheckpoint,util,out,compiler,dsh});
  return {fixture,source,open};
};
