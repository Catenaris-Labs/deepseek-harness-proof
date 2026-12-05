// Schedule actual Map operations, including both sides of the historical
// related-source await. Native misses stop at the stable-reader/preparer call.
const assert=require("node:assert/strict"),fs=require("node:fs/promises"),path=require("node:path");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {oracle,literal}=require("./oracle.cjs");
const source=file("session/session-persistence-jsonl/src/index.ts");
const contract=file("session/session-persistence/src/storage-contract.ts");
const pick=(tree,names,env={})=>load(declarations(tree,names),"({"+names.join(",")+"})",env);
const sentinel=new Error("fixture miss"), io=new Error("fixture interruption after invalidation");
const {assertStoredId}=pick(contract,["assertStoredId"]);
const helpers=pick(source,["fileRevision","COLD_LOG_MEMO_MAX_ENTRIES","freezeStoredEvent","freezeStoredEvents"],{brandString:x=>x});
const identity=n=>({dev:1n,ino:2n,size:BigInt(n),mtimeNs:3n,ctimeNs:4n});
let probeRevision=0;
const Driver=methods(source,["readStoredLog","requireStoredLog","loadStoredMigration","publishStoredMigration",
  "persistBatch","persistHeader","truncateTornTail","memoizeStoredLog"],{...helpers,SESSION_FORMAT_VERSION:4,
  stat:async()=>identity(probeRevision),readStableJsonlFile:async()=>{throw sentinel;}});
const signal=new AbortController().signal;
const defs=["open StoredMemo",
  'private def row (k : String) (v : Snapshot String) := #[k,v.header,v.status,v.revision,v.body]',
  'private def cacheView (s : State String) := (s.order.filterMap (fun k => (s.cache k).map (row k))).toArray',
  'private def answer : Result String → Array String | .quiet => #[] | .miss k => #["miss",k] | .refused k => #["refused",k] | .hit k v => #["hit"] ++ row k v'];
const oracleRun=oracle(out,"StoredMemoObservations","StoredMemo",defs);
let serial=0;
const rev=n=>helpers.fileRevision(identity(n));
const payload=v=>v.events[0].data.inserted[0].content[0].text;
const row=(k,v)=>[k,v.meta.id,v.status,v.revision,payload(v)];
async function scenario(otherBody,service) {
  const disk=Object.assign(new Driver(),{coldLogMemo:new Map(),tracker:{closeCompletion:async()=>{}},
    findLog:async()=>({sourceVersion:4,sourcePath:"fixture"}),prepareStoredMigration:async()=>{throw sentinel;},
    generationFailure:(_key,_source,err)=>err,ensureRootEncoding:async()=>{throw io;},repair:async()=>{throw io;}});
  const observed=[], jobs=new Map(), prepared=new Map();
  let state="({} : State String)",gate;
  function verify(action,outcome=[]) {
    const step="memo"+serial++;
    defs.push("private def "+step+" := step "+state+" ("+action+")");
    state=step+".1";
    oracleRun.observe("answer "+step+".2",outcome);
    oracleRun.observe("cacheView "+state,Array.from(disk.coldLogMemo,([k,v])=>row(k,v)));
    if(outcome[1]==="B")observed.push(outcome);
  }
  function store(k,status,n,body,header=k) {
    const r=rev(n);
    const term=".store "+literal(k)+" ⟨"+[header,status,r,body].map(literal).join(",")+"⟩";
    const message={role:"user",id:"notice",content:[{type:"text",text:body}]};
    const frozen=helpers.freezeStoredEvents([{seq:0,type:"agent/inbox/spliced",time:1,data:{target:"next-turn",start:0,inserted:[message]}}]);
    const v={meta:{id:header},status,revision:r,...frozen,publication:{value:{publish:async()=>identity(7)}},
      validateRelatedSources:()=>{gate.entered=true;return gate.promise;}};
    try {assertStoredId(k,v.meta);} catch(e) {assert.match(e.message,/identity mismatch/);verify(term,["refused",k]);return;}
    disk.memoizeStoredLog(k,v);
    if(status==="prepared")prepared.set(k,v);
    verify(term);
  }
  async function current(k,n) {
    probeRevision=n;
    let result;
    try{result=service ? await disk.requireStoredLog(k,signal) : await disk.readStoredLog("fixture",k,signal);}
    catch(e){assert.strictEqual(e,sentinel);}
    verify(".current "+literal(k)+" "+literal(rev(n)),result?["hit",...row(k,result)]:["miss",k]);
  }
  async function begin(t,k,n) {
    gate=Promise.withResolvers();
    const pending=disk.loadStoredMigration(k,{},rev(n),signal).then(v=>({v}),err=>({err}));
    const started=gate.entered;
    if(started) jobs.set(t,{...gate,pending,k});
    else assert.strictEqual((await pending).err,sentinel);
    verify(".prepareHit "+t+" "+literal(k)+" "+literal(rev(n)),started?[]:["miss",k]);
  }
  async function finish(t,ok) {
    const job=jobs.get(t);jobs.delete(t);
    if(ok)job.resolve();else job.reject(io);
    const {v,err}=await job.pending;
    if(!ok)assert.strictEqual(err,io);
    verify(".finish "+t+" "+ok,ok?["hit",...row(job.k,v)]:["refused",job.k]);
  }
  async function invalidate(k,method) {
    await assert.rejects(disk[method]({id:k},[],true,0),e=>e===io);
    verify(".invalidate "+literal(k));
  }
  async function publish(k){
    const v=await disk.publishStoredMigration(k,prepared.get(k));
    assert.strictEqual(v.events,prepared.get(k).events);
    verify(".store "+literal(k)+" ⟨"+[k,"current",rev(7),payload(prepared.get(k))].map(literal).join(",")+"⟩");
  }
  store("A","current",1,otherBody);store("B","current",1,"visible");
  await current("A",1);await current("B",2);store("C","current",2,"third");
  await current("B",1);store("B","prepared",3,"prepared");await current("B",3);
  await begin(1,"B",3);await begin(2,"B",3);await begin(3,"A",1);
  await invalidate("B","persistBatch");store("B","current",4,"new");
  store("A","prepared",4,otherBody);await begin(4,"A",4);
  await finish(1,true);await finish(2,false);await finish(4,true);
  await publish("B");await current("B",7);await current("B",3);
  store("C","current",5,"third","B");await invalidate("A","persistHeader");await invalidate("B","truncateTornTail");
  await current("B",7);return observed;
}
// Current-generation cache hits return the exact stored object. Exercise both
// physical formats with a live reader and independently written V4 artifacts.
async function physical(compression) {
  const fixture=require("./session-format-fixture.cjs")(compiler,dsh);
  const makeReader=require("./cold-reader-fixture.cjs")(compiler,dsh,fixture);
  const temp=await fs.mkdtemp(path.join(out,"stored-memo-"));
  const root=await fs.realpath(temp), reader=makeReader(root,compression);
  const files=new Map();
  let state="({} : State String)";
  function advance(action) {
    const name="fileMemo"+serial++;
    defs.push("private def "+name+" := step "+state+" ("+action+")");
    state=name+".1";return name;
  }
  async function write(k,body) {
    const header={version:4,id:k,cwd:"/fixture",createdAt:1,isSeeded:false};
    const dest=fixture.format.logPath(root,header.cwd,k,compression);
    const m={role:"user",id:"msg",source:{kind:"user"},content:[{type:"text",text:body}]};
    const event={seq:0,time:1,type:"agent/inbox/spliced",data:{target:"next-turn",start:0,inserted:[m]}};
    await fs.mkdir(path.dirname(dest),{recursive:true});
    await fs.writeFile(dest,await reader.encodeMaterialization(header,0,[event]));
    files.set(k,{dest,body});
  }
  async function read(k) {
    const {dest,body}=files.get(k),old=reader.coldLogMemo.get(k);
    const probe=helpers.fileRevision(await fs.stat(dest,{bigint:true}));
    const stored=await reader.readStoredLog(dest,k);
    assert.equal(stored.revision,probe);
    assert.equal(payload(stored),body);
    const hit=stored===old;
    const query=advance(".current "+literal(k)+" "+literal(probe));
    oracleRun.observe("answer "+query+".2",hit?["hit",...row(k,stored)]:["miss",k]);
    if(!hit) advance(".store "+literal(k)+" ⟨"+[stored.meta.id,stored.status,stored.revision,body].map(literal).join(",")+"⟩");
    oracleRun.observe("cacheView "+state,Array.from(reader.coldLogMemo,([id,v])=>row(id,v)));
    return hit;
  }
  try {
    await write("parent","p");await write("child","c");await write("other","o");
    const hits=[];
    for (const k of ["parent","child","parent","other","child"]) hits.push(await read(k));
    await write("child","a different length of private text");
    hits.push(await read("child"),await read("child"));
    assert.deepEqual(hits,[false,false,true,false,false,false,true]);
  } finally {await fs.rm(temp,{recursive:true,force:true});}
}
(async()=>{
  for(const service of [false,true]){
    const a=await scenario("first private value",service),b=await scenario("second private value",service);
    assert.deepEqual(a,b);
  }
  for(const compression of ["none","zstd"])await physical(compression);
  console.log("Session cache observations:",oracleRun.write());
})().catch(e=>{console.error(e);process.exitCode=1;});
