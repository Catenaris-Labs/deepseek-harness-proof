// Exercise the stock AgentLoop transaction and JSONL handle/tracker. The
// scheduler, Cordis fibers and storage I/O completions are fixture boundaries.
const assert=require("node:assert/strict");
const path=require("node:path");
const [compiler,root,out]=process.argv.slice(2);
const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,root);
const {oracle,literal:q}=require("./oracle.cjs");
const fixture=require("./session-format-fixture.cjs")(compiler,root);
const {SessionStore,session,format,errors,stockProjections}=fixture;
const storage=file("session/session-persistence-jsonl/src/storage.ts");
const contract=file("session/session-persistence/src/storage-contract.ts");
const pick=(tree,ids,env={})=>load(declarations(tree,ids),"({"+ids.join(",")+"})",env);
const guards=pick(contract,["materializeCreateHeader","materializeAppendBatch","assertContiguous"],
  {snapshotJsonValue:structuredClone,...errors});
const {JsonlBackendTracker,JsonlSessionHandle}=pick(storage,["JsonlBackendTracker","JsonlSessionHandle"],
  {...guards,...errors,brandString:x=>x,errorChain:String,LIVE_WRITE_BATCH_MAX_DELAY_MS:200,setTimeout:()=>1,clearTimeout(){}});
const Service=methods(file("session/session-persistence-jsonl/src/index.ts"),["create","open","releaseHandle"],
  {...session,...format,...guards,...errors,JsonlSessionHandle,dirname:path.dirname});
const makeLoop=require("./writer-publication-runtime.cjs")(compiler,root,fixture);
const defs=["open WriterPublication JournalRoute",
  "private def slotView : Slot → String | .free => \"free\" | .claimed => \"claimed\" | .writing h => toString h"];
const audit=oracle(out,"WriterPublicationObservations","WriterPublication",defs);
const stages=xs=>"["+xs.map(x=>"."+x).join(",")+"]";
async function sample(mode,opts={}) {
  const id="subject",tracker=new JsonlBackendTracker("jsonl"),marks=[],listeners=new Map();
  const row={seq:0,time:1,type:"session/title",data:{title:"inherited"}};
  const header={id,cwd:"/fixture",createdAt:1,version:session.SESSION_FORMAT_VERSION,isSeeded:false};
  const cancel=new AbortController();
  let storageFinished;
  const settledStorage=new Promise(r=>{storageFinished=r;});
  const diskRows=mode==="resume"?[row]:[];
  let captured,initializing=false,ownedDispose,handle,reached,release;
  const barrier=new Promise(r=>{reached=r;}),proceed=new Promise(r=>{release=r;});
  const backend=Object.assign(new Service(),{tracker,ensureRootEncoding:async()=>{},
    findLog:async()=>{if(opts.hold){reached();await proceed;}return mode==="resume"?{currentPath:"/fixture/log"}:undefined;},
    requireStoredLog:async()=>({status:"current",meta:header,events:diskRows.slice(),inheritedEventCount:0,eventState:"detached"}),
    persistBatch:async(_header,batch)=>{if(opts.failWrite)throw Error("fixture append");diskRows.push(...batch);tracker.materialized(id);},
    persistHeader:async()=>tracker.materialized(id),acquireLease:async()=>({release:async()=>{}}),acquireWriteLease:async()=>({release:async()=>{}})});
  const ctx={fiber:{assertActive(){},state:"active"},inject(){},
    effect(setup){const r=setup();const ds=typeof r==="function"?[r]:Array.from(r);let done=false;
      return async()=>{if(done)return;done=true;for(const f of ds.reverse())await f();};},
    on(k,fn){const xs=listeners.get(k)??[];listeners.set(k,xs);xs.push(fn);return ()=>{const i=xs.indexOf(fn);if(i!==-1)xs.splice(i,1);};},
    events:{dispatch:(_,[,k])=>listeners.get(k)??[]},logger:{warn(x){throw Error(x);}},
    get:key=>key==="sessionPersistence"?backend:undefined};
  const store=ctx.sessions=new SessionStore(ctx);
  for(const projection of stockProjections)store.registerMessageProjection(projection);
  const uninstall=tracker.install(ctx);
  if(opts.abort){
    for(const name of ["create","open"]){
      const original=backend[name].bind(backend);
      backend[name]=async(...args)=>{try{return await original(...args);}finally{storageFinished();}};
    }
  }
  const old=opts.occupied?".claimed":".free";
  if(opts.occupied)tracker.claimWrite(id);
  function checkPrefix(){
    const observed="(completed ."+mode+" "+old+" "+marks.length+")";
    audit.observe(observed+" == "+stages(marks),true);
    const slot=tracker.writers.get(id);
    audit.observe("slotView ((tableAfter (fun _ => "+old+") (changes ."+mode+" "+q(id)+" 0 "+observed+")) "+q(id)+")",
      slot===undefined?"free":slot===null?"claimed":"0");
    if(slot)assert.equal(slot,handle);
  }
  function mark(s){marks.push(s);checkPrefix();}
  for(const [name,stage] of [["claimWrite","reserve"],["registerCreated","reserve"],["adopt","install"]]){
    const stock=tracker[name].bind(tracker);
    tracker[name]=(...args)=>{const v=stock(...args);if(name==="adopt")handle=v;mark(stage);return v;};
  }
  const attach=store.enter.bind(store),announce=store.announce.bind(store);
  store.enter=s=>{const off=attach(s);assert.equal(s,captured);mark("sessionEnter");return off;};
  store.announce=s=>{announce(s);mark("sessionAnnounce");};
  ctx.agents={turnBoundaryOf:()=>({lastTurn:0}),enter(a){assert.equal(a.session,captured);mark("agentEnter");return ()=>{};},
    async announce(){if(opts.failAnnounce)throw Error("fixture announcement");mark("agentAnnounce");}};
  const loop=makeLoop(ctx,dispose=>{ownedDispose=dispose;return ()=>{};});
  const init=loop.initializeAgent.bind(loop),suffix=loop.appendUnstoredSuffix.bind(loop);
  loop.initializeAgent=async(owner,options)=>{
    assert.equal(options.stored.handle,handle);assert.equal(handle.id,options.session.id);captured=options.session;
    initializing=true;mark("handoff");const v=await init(owner,options);mark("ready");return v;
  };
  loop.appendUnstoredSuffix=async(stored,s)=>{
    const start=stored.storedCount, vals=s.snapshotEvents().map(e=>e.seq);
    const term="suffix "+start+" (["+vals+"] : List Nat)";
    let v;
    try{v=await suffix(stored,s);}catch(err){
      assert.equal(stored.storedCount,start);
      audit.observe("("+term+" false).isNone",true);
      throw err;
    }
    audit.observe("(("+term+" true).map Prod.snd).toList.toArray",[stored.storedCount]);
    audit.observe("(("+term+" true).map (fun v => v.1.toArray)).toList.toArray",[diskRows.slice(start).map(e=>e.seq)]);
    assert.deepEqual(diskRows,s.snapshotEvents());
    if(initializing)mark("suffix");return v;
  };
  const setup=opts.failSetup?()=>{throw Error("fixture setup");}:undefined;
  const call=mode==="direct"?loop.create(id,{}, {cwd:"/fixture"}):
    mode==="factory"?loop.createAgent(ctx,{sessionId:id,setup,meta:{cwd:"/fixture",isSeeded:Boolean(opts.parent)},...(opts.seed?{seed:[row]}:{}),
      ...(opts.parent?{inheritedEventCount:1,parentSource:{sessionId:"parent",endSeq:1}}:{}),
      ...(opts.signal?{signal:cancel.signal}:{})}):loop.resume(ctx,{resumeSessionId:id,setup,signal:cancel.signal});
  const outcome=call.then(value=>({value}),error=>({error}));
  try{
    if(opts.hold){
      await Promise.race([barrier,outcome.then(()=>{throw Error("did not reach storage wait");})]);
      checkPrefix();assert.equal(store.get(id),undefined);
      if(opts.abort){
        cancel.abort(Error("fixture abort"));assert.match((await outcome).error.message,/fixture abort/);
        assert.equal(store.get(id),undefined);release();await settledStorage;
      }else release();
    }
    const result=await outcome;
    if(opts.occupied || opts.failWrite || opts.failAnnounce || opts.failSetup || opts.abort){
      assert.ok(result.error);
      if(opts.occupied){
        assert.ok(result.error instanceof (mode==="resume"?errors.SessionAlreadyOwnedError:errors.SessionAlreadyExistsError));checkPrefix();
      }
      if(opts.failSetup){assert.match(result.error.message,/fixture setup/);assert.equal(marks.at(-1),"sessionAnnounce");}
      if(opts.failWrite)assert.match(result.error.message,/fixture append/);
      if(opts.failAnnounce)assert.match(result.error.message,/fixture announcement/);
      assert.equal(store.get(id),undefined);
    }else{
      if(result.error)throw result.error;
      const agent=mode==="direct"?result.value:result.value.agent;
      assert.equal(agent.session,captured);assert.equal(store.get(id),captured);
      assert.equal(tracker.writers.get(id),handle);assert.ok(marks.includes("ready"));
    }
    audit.observe("Stage.ready ∈ "+stages(marks)+" |> decide",Boolean(result.value));
  }finally{
    if(ownedDispose && marks.includes("ready"))await ownedDispose();
    await uninstall();
  }
}
(async()=>{
  for(const mode of ["direct","factory","resume"]){
    await sample(mode,{hold:true});await sample(mode,{occupied:true});await sample(mode,{failAnnounce:true});
  }
  await sample("factory",{hold:true,signal:true,abort:true});
  await sample("resume",{hold:true,abort:true});
  await sample("factory",{failSetup:true});await sample("resume",{failSetup:true});
  await sample("factory",{seed:true,signal:true});
  await sample("factory",{seed:true,parent:true});
  await sample("factory",{seed:true,failWrite:true});
  await sample("factory",{seed:true,parent:true,failWrite:true});
  console.log("Agent publication: "+audit.write()+" source comparisons");
})().catch(e=>{console.error(e);process.exitCode=1;});
