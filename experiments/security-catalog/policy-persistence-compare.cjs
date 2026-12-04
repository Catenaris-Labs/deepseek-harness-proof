const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {registry,session,append,setSandboxMode} = require("./policy-cache-fixture.cjs")(compiler,dsh);
const {file,methods,declarations,load} = require("./source-fixture.cjs")(compiler,dsh);
const {oracle,literal:L} = require("./oracle.cjs");
const tree = file("session/session-projection-cache/src/index.ts");
const valueTree = file("util/values/src/index.ts");
const nativeClone = load(declarations(valueTree,["hasIntrinsicConstructor","isIntrinsicObjectPrototype",
  "hasPlainArrayPrototype","hasPlainObjectPrototype","enumerableStringKeys","walkJsonValue","snapshotJsonValue"]),"snapshotJsonValue");
const idFunctions = ["lifecycleIdentityOf","identityOf","identityMatches","currentLifecycleMatches","lifecycleIdentityMatches"];
const ids = load(declarations(tree,idFunctions),"({"+idFunctions.join(",")+"})",{SessionLogOffset:x=>x});
const audit = oracle(out,"PolicyPersistenceObservations","PolicyPersistence",["open PolicyCache PolicyPersistence",
  'private def obs (w : Write (Option String)) := w.calls.map (fun | .checkpoint => "checkpoint" | .clean => "clean" | .flush => "flush" | .detach => "detach" | .put => "put") |>.toArray',
  'private def val (r : Cold (Option String)) := match r with | .ok _ v => v.getD "<unset>" | _ => "<failed>"']);
const opt = v => v === undefined ? "none" : "(some "+L(v)+")";
const hdr = h => "(⟨"+[h.version,h.createdAt,opt(h.cwd),h.isSeeded,h.cut].join(",")+"⟩ : Header)";
const identity = i => "(⟨"+[opt(i.formatVersion),i.createdAt,opt(i.cwd),opt(i.isSeeded),opt(i.inheritedEventCount)].join(",")+"⟩ : Identity)";
const sample = {id:"one",version:4,createdAt:12,cwd:"/fixture",isSeeded:false,cut:0};
const event = e => "⟨"+[e.type,e.data.mode??"",e.data.policy??""].map(L).join(",")+"⟩";
const history = es => "["+es.map(event).join(",")+"]";
function identityCases(){
  for(const h of [sample,{...sample,isSeeded:true,cut:2},{...sample,cwd:undefined}]){
    const own=ids.identityOf(h,h.cut);
    for(const formatVersion of [undefined,3,4])for(const [field,value] of [
      ["createdAt",11],["cwd",undefined],["cwd","/fixture"],["isSeeded",undefined],["isSeeded",true],
      ["inheritedEventCount",undefined],["inheritedEventCount",0],["inheritedEventCount",2]]){
      const i={...own,formatVersion,[field]:value};
      audit.observe("matchesHeader "+identity(i)+" "+hdr(h),ids.identityMatches(i,own));
    }
  }
}
async function writes(){
  for(const owner of ["same","other","missing"])for(const fault of ["ok","gap","flush","no-listeners","json","put","header"]){
    const {reg,mode}=await registry(true), calls=[], table=new Map();
    const h=fault==="header"?{...sample,cut:1}:sample;
    const s=session(h.id);s.header=h;s.inheritedEventCount=h.cut;
    mode.stateOf(s);
    setSandboxMode(s,"read-only");
    if(fault==="gap")s.log[0]={...s.log[0],seq:3};
    const Cache=methods(tree,["write","recordFor","hydratePrepared","put","requireTable"],{
      ...ids,SessionLogOffset:x=>x,snapshotJsonValue:rows=>{calls.push("detach");return nativeClone(rows);}
    });
    const cache=Object.assign(new Cache(),{markClean:()=>calls.push("clean"),
      table:{get:k=>table.get(k),put:async(k,r)=>{calls.push("put");if(fault==="put")throw Error("put");table.set(k,r);}},
      ctx:{sessions:{get:()=>owner==="same"?s:owner==="other"?session(s.id):undefined,
        flush:async()=>{calls.push("flush");if(fault==="flush")throw Error("flush");
          // This event is newer than the snapshot and must be applied on reopening.
          setSandboxMode(s,"workspace-write");await Promise.resolve();return fault!=="no-listeners";}},
        sessionProjections:{checkpoint:s=>{calls.push("checkpoint");const rows=reg.checkpoint(s);
          if(fault==="json")rows.nonJson={ver:1,seq:0,val:undefined};return rows;},
          hydrate:(...args)=>reg.hydrate(...args)}}});
    let failed=false;
    try{await cache.write(s);}catch{failed=true;}
    assert.equal(failed,!table.has(s.id));
    const rows=fault==="gap"?"none":"(some ⟨1,0,some (some \"read-only\")⟩)";
    const source="write \"one\" 3 "+(owner==="same"?"(some 3)":owner==="other"?"(some 4)":"none")+
      " "+hdr(h)+" "+rows+" "+(fault!=="flush")+" "+(fault!=="json")+" "+(fault!=="put");
    audit.observe("obs ("+source+")",calls);
    audit.observe("("+source+" : Write (Option String)).saved.isSome",table.has(s.id));
    if(!table.has(s.id))continue;
    const saved=table.get(s.id);
    assert.deepEqual(saved.identity,ids.identityOf(h,h.cut));
    const row=saved.rows.sandboxMode;
    audit.observe("((("+source+" : Write (Option String)).saved.map (fun r => r.row.watermark)).getD (-2))",row.seq);
    audit.observe("((("+source+" : Write (Option String)).saved.bind (fun r => r.row.parsed)).join.getD \"<unset>\")",row.val??"<unset>");
    const reopen=session(s.id,s.log);reopen.header=h;reopen.inheritedEventCount=h.cut;
    cache.hydratePrepared(reopen,reopen.snapshotEvents());
    audit.observe("val (prepared mode none 1 ("+source+").saved \"one\" "+hdr(h)+" (numbered 0 "+history(s.log)+"))",mode.stateOf(reopen)??"<unset>");
  }
}
async function reads(){
  const {reg,mode}=await registry(true);
  const Cache=methods(tree,["recordFor","hydratePrepared","requireTable"],{...ids,SessionLogOffset:x=>x});
  const rowCases=[{ver:1,seq:0,val:"read-only"},{ver:1,seq:0,val:42},{ver:3,seq:0,val:"read-only"},
    {ver:1,seq:5,val:"read-only"}];
  for(const key of ["one","another"])for(const old of [false,true])for(const row of rowCases){
    const s=session(sample.id);s.header=sample;
    setSandboxMode(s,"workspace-write");append(s,{type:"turn/start",data:{}});
    const i={...ids.identityOf(sample,0),createdAt:old?10:12};
    const cache=Object.assign(new Cache(),{table:new Map([[key,{identity:i,rows:{sandboxMode:row}}]]),
      ctx:{sessionProjections:reg}});
    cache.hydratePrepared(s,s.snapshotEvents());
    const r="(some ⟨"+L(key)+","+identity(i)+",⟨"+row.ver+","+row.seq+","+
      (row.val===42?"none":"some (some "+L(row.val)+")")+"⟩⟩)";
    audit.observe("val (prepared mode none 1 "+r+" \"one\" "+hdr(sample)+" (numbered 0 "+history(s.log)+"))",mode.stateOf(s)??"<unset>");
    // Rehydrate at an older cut. The reply describes that cut; the object keeps its newer cell.
    const before=mode.stateOf(s), restoredMode=s.log[0].data.mode;
    const older=reg.hydrate(s,{},s.log.slice(0,1),0);
    const c=reg.registrations.get("sandboxMode").cells.get(s);
    const installed="(install (some ⟨2,"+opt(before??undefined)+"⟩) (⟨1,"+opt(restoredMode)+"⟩ : Cell (Option String)))";
    audit.observe(installed+".count",c.observedSeq+1);
    audit.observe(installed+'.state.getD "<unset>"',c.state??"<unset>");
    assert.equal(older.asOfSeq,0);
  }
}
async function coldWrites(){
  const {reg,mode}=await registry(true);
  const Cache=methods(tree,["recordFor","requireTable","coldSnapshot","hydratePrepared","put"],{
    ...ids,SessionLogOffset:x=>x,snapshotJsonValue:nativeClone});
  const slots=new Map(), commits=[],warnings=[];
  const cache=Object.assign(new Cache(),{table:{get:k=>slots.get(k),put:(k,r)=>new Promise((resolve,reject)=>{
    commits.push(ok=>{if(ok){slots.set(k,r);resolve();}else{reject(Error("storage"));}});
  })},ctx:{sessionProjections:reg,logger:{warn:m=>warnings.push(m)}}});
  const s=session(sample.id);s.header=sample;
  const steps=[];
  for(const [newMode,success] of [["read-only",true],["workspace-write",false],
    [null,false],["danger-full-access",true],[null,true]]){
    if(newMode)setSandboxMode(s,newMode);
    else append(s,{type:"turn/start",data:{}});
    const snap=cache.coldSnapshot(sample,0,s.snapshotEvents());
    assert.equal(snap.asOfSeq,s.seq-1);
    const next=commits.shift();assert.ok(next);next(success);
    await new Promise(resolve=>setImmediate(resolve));
    steps.push("("+history([s.log.at(-1)])+","+success+")");
    const pair="(refreshes mode none 1 \"one\" "+hdr(sample)+" none [] ["+steps.join(",")+"])";
    const saved=slots.get(sample.id).rows.sandboxMode;
    audit.observe("("+pair+".2.map (fun r => r.row.watermark)).getD (-2)",saved.seq);
    audit.observe("(("+pair+".2.bind (fun r => r.row.parsed)).join.getD \"<unset>\")",saved.val);
    const reopened=session(s.id,s.log);reopened.header=sample;
    cache.hydratePrepared(reopened,reopened.snapshotEvents());
    audit.observe("val (prepared mode none 1 "+pair+".2 \"one\" "+hdr(sample)+" (numbered 0 "+pair+".1))",mode.stateOf(reopened)??"<unset>");
  }
  assert.equal(warnings.length,2);
  // Two outstanding refreshes commit in reverse order. The older row remains
  // a valid prefix of this log and the prepared object still sees the newest mode.
  const older=[...s.snapshotEvents()];
  cache.coldSnapshot(sample,0,older);
  setSandboxMode(s,"workspace-write");cache.coldSnapshot(sample,0,s.snapshotEvents());
  commits.pop()(true);commits.pop()(true);
  const reopened=session(s.id,s.log);reopened.header=sample;
  cache.hydratePrepared(reopened,reopened.snapshotEvents());
  const old="(refreshRow mode none 1 \"one\" "+hdr(sample)+" none (numbered 0 "+history(older)+"))";
  audit.observe("val (prepared mode none 1 "+old+" \"one\" "+hdr(sample)+" (numbered 0 "+history(s.log)+"))",mode.stateOf(reopened));
}


(async()=>{identityCases();await writes();await reads();await coldWrites();
  console.log("Recorded "+audit.write()+" projection-cache identity, write and reopen observations.");})()
  .catch(e=>{console.error(e);process.exitCode=1;});
