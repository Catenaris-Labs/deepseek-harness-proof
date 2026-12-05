const fs = require("node:fs/promises");
const assert = require("node:assert/strict");
const {oracle} = require("./oracle.cjs");
const q = JSON.stringify;
const key = "scope/item";
const old = {kind:"api-key",key:"stale"};
const latest = {kind:"api-key",key:"fresh"};
const opt = (v,fn) => v === undefined ? "none" : "(some "+fn(v)+")";

function term(g,v) {
  if(v.kind === "grant") return "(.grant "+g.term(v.payload)+")";
  const rows = env => "["+Object.entries(env).map(([k,s])=>"("+q(k)+","+q(s)+")").join(",")+"]";
  return "(.apiKey "+opt(v.key,q)+" "+opt(v.env,rows)+")";
}

module.exports = async function compare({yaml,Local,filename,out,graph,setContentionObserver}) {
  const defs = ["open RecordMutation CredentialRecordFile",
    "private def called : Plan n → Bool | .blocked _ => false | _ => true",
    "private def input : Plan n → Option (Stored n) | .keep v | .refused v _ | .write v _ => v | .blocked _ => none",
    "private def rejection : Plan n → Array String | .blocked e | .refused _ e => #[e.name,e.message] | _ => #[]",
    "private def host : SecretFile.Host := ⟨true,some ⟨[0,0,0,0,0,0],rfl⟩,true,false,fun _ => none,true⟩"];
  const checks = oracle(out,"RecordMutationObservations","RecordMutation",defs);
  let index = 0;
  function declare(root) {
    const g = graph(root), name = "graph"+index++;
    defs.push("private def "+name+" : Heap "+g.size+" := "+g.heap);
    return {...g,name};
  }
  function compareGrantCopy(before,after,dest) {
    // Relate the caller's JS objects to independently allocated cold YAML
    // objects. Compare their sharing, complete own fields and binary64 leaves.
    const src = declare(before), pairs = new Map();
    function pair(a,b) {
      if(a===null || typeof a!=="object") { assert.equal(a,b); return; }
      if(pairs.has(a)) { assert.equal(pairs.get(a),b); return; }
      pairs.set(a,b);
      assert.equal(Array.isArray(a),Array.isArray(b));
      assert.deepEqual(Object.keys(a),Object.keys(b));
      for(const k of Object.keys(a)) pair(a[k],b[k]);
    }
    pair(before,after);
    const ids = src.objects.map(obj=>dest.indexOf(pairs.get(obj)));
    assert.equal(new Set(ids).size,ids.length);
    assert.ok(ids.every(Number.isInteger));
    const f = "copy"+index, mapping = ids.map((n,i)=>"| "+i+" => ⟨"+n+",by decide⟩").join(" ");
    defs.push("private def "+f+" (i : Fin "+src.size+") : Fin "+dest.size+" := "+
      (ids.length?"match i.val with "+mapping+" | _ => ⟨0,by decide⟩":"⟨0,by decide⟩"));
    checks.observe("copyVal "+f+" "+src.start+" == "+dest.term(after),true);
    if(ids.length) {
      const domain = "(List.finRange "+src.size+")";
      checks.observe("decide ("+domain+".map "+f+").Nodup",true);
      checks.observe(domain+".all (fun i => ("+dest.name+" ("+f+" i)).kind == ("+src.name+" i).kind && "+
        "("+dest.name+" ("+f+" i)).fields == ("+src.name+" i).fields.map (fun (k,v) => (k,copyVal "+f+" v)))",true);
    }
  }
  const oldText = yaml.stringify({version:1,records:{[key]:old}});
  const sibling = {kind:"api-key",key:"untouched"};
  async function sample(next,mode="normal") {
    const records = mode==="badFile" ? {[key]:{kind:"grant"}} : mode==="absent" ? {"other/id":sibling} :
      mode==="nullSection" ? null : {[key]:latest,"other/id":sibling};
    const doc = yaml.stringify({version:1,records});
    const decoded = yaml.parseDocument(doc).toJS().records;
    const g = declare([decoded,next?.payload]);
    const oldTerm = term(g,old), original = "⟨some "+q(oldText)+",[("+q(key)+","+oldTerm+")]⟩";
    const candidate = opt(next,v=>term(g,v));
    let callback = "(fun _ => .ok "+candidate+")";
    if(mode==="stop") callback = '(fun _ => .error ⟨"Error","stopped"⟩)';
    if(mode==="rotate") callback = '(fun seen => if seen = some '+term(g,latest)+' then .ok '+candidate+' else .ok none)';
    const plan = "plan"+index;
    defs.push("private def "+plan+" : Plan "+g.size+" := locked "+g.name+" "+q(filename)+" "+q(key)+" "+original+
      " (attempt "+g.name+' (fun _ => "") '+q(filename)+" "+q(doc)+" "+g.term(decoded)+") "+callback);
    const ctx = "⟨true,"+(mode==="nullSection"?"none":'(some "rendered")')+","+(mode!=="noticeFails")+",true⟩";
    const effect = "(effects "+plan+' "/fixture" '+q(filename)+" "+ctx+" host)";
    const state = "(after "+plan+" (some "+oldTerm+') "/fixture" '+q(filename)+" "+ctx+" host)";
    await fs.writeFile(filename,doc,{mode:0o600});
    let invoked=false,seen,notified=false,reply,error;
    const provider = Object.assign(new Local(),{spec:{filename},text:oldText,values:new Map(),
      records:new Map([[key,old]]),operations:Promise.resolve(),closed:false,ctx:{logger:{warn(){}}},
      notifyUpdated:()=>assert.fail("unexpected ref notice"),notifyRecordUpdated:k=>{
        if(!invoked) return; // Reconciliation has its own earlier notifications.
        assert.equal(k,key);
        assert.equal(provider.records.get(k),next);
        notified=true;
        if(mode==="noticeFails")throw Error("notice failed");
      }});
    try {
      reply = await provider.modifyRecord(key,async current=>{
        seen=current;invoked=true;
        if(mode==="stop") throw Error("stopped");
        if(mode==="rotate" && current?.key!=="fresh") return undefined;
        return next;
      });
    } catch(e) { error=e; }
    const bytes = await fs.readFile(filename,"utf8");
    checks.observe("called "+plan,invoked);
    checks.observe("input "+plan+" == "+opt(seen,v=>term(g,v)),true);
    if(mode!=="noticeFails" && mode!=="nullSection")
      checks.observe("rejection "+plan,error?[error.name,error.message]:[]);
    else assert.ok(error);
    checks.observe(effect+".notice.isSome",notified);
    checks.observe(effect+".acknowledgedWrite",notified && !error);
    const cached = await provider.readRecord(key);
    checks.observe(state+" == "+opt(cached,v=>term(g,v)),true);
    if(!notified) assert.equal(bytes,doc);
    if(!error) assert.equal(reply,next??seen);
    await fs.access(filename+".lock").then(()=>assert.fail("lock still exists"),e=>assert.equal(e.code,"ENOENT"));
    if(notified) {
      assert.equal(bytes,provider.text);
      const raw = yaml.parseDocument(bytes).toJS().records;
      const coldGraph = declare(raw);
      const cold = Object.assign(new Local(),{spec:{filename},values:new Map(),records:new Map(),closed:false,
        ctx:{logger:{warn:(...args)=>assert.fail(String(args))}},notifyUpdated(){},notifyRecordUpdated(){}});
      await cold.refresh();
      const actual = await cold.readRecord(key);
      if(actual.kind==="grant") assert.deepEqual(actual.payload,next.payload);
      const row = "(parseOne "+coldGraph.name+' (fun _ => "") '+q(filename)+" "+q(key)+" "+coldGraph.term(raw[key])+")";
      // A cold parser allocates fresh JS identities. Identify its grant root
      // in the independently decoded input graph after checking its content.
      if(actual.kind==="grant") {
        assert.deepEqual(actual.payload,raw[key].payload);
        compareGrantCopy(next.payload,raw[key].payload,coldGraph);
      }
      const expected = actual.kind==="grant" ? {kind:actual.kind,payload:raw[key].payload} : actual;
      checks.observe("(match "+row+" with | .ok v => some v | .error _ => none) == some "+term(coldGraph,expected),true);
      if(next.kind==="api-key") {
        const normalized = next.env===undefined?undefined:Object.fromEntries(Object.entries(next.env).filter(([k])=>k!=="__proto__"));
        assert.equal(actual.key,next.key);
        assert.deepEqual(actual.env,normalized);
      }
      const installed = [];
      for(const [name,r] of cold.records) {
        if(r.kind==="grant") assert.deepEqual(r.payload,raw[name].payload);
        const expectedRecord = r.kind==="grant" ? {kind:r.kind,payload:raw[name].payload} : r;
        installed.push("("+q(name)+","+term(coldGraph,expectedRecord)+")");
      }
      const freshAttempt = "(attempt "+coldGraph.name+' (fun _ => "") '+q(filename)+" "+q(bytes)+" "+coldGraph.start+")";
      checks.observe("(match CredentialRefresh.select "+q(filename)+" [] ⟨none,[]⟩ "+freshAttempt+
        " with | .install c [] => c.data == ["+installed.join(",")+"] | _ => false)",true);
      if(records?.["other/id"]) assert.deepEqual(await cold.readRecord("other/id"),sibling);
    }
  }
  for(const mode of ["normal","rotate","absent","badFile","stop","nullSection","noticeFails"])
    await sample({kind:"api-key",key:"rotated",env:{WORK:"enabled"}},mode);
  await sample(undefined);
  await sample(undefined,"absent");
  for(const keyValue of [undefined,"value","换一份🔑",""]) {
    for(const env of [undefined,{},{"A":"one"},Object.fromEntries([["A","two"],["__proto__","fixture"]]),
      {"bad-name":"one",A:""},{A:"","bad-name":"two"}]) {
      await sample({kind:"api-key",...keyValue===undefined?{}:{key:keyValue},...env===undefined?{}:{env}});
    }
  }
  const shared={p:"fixture"},cycle={};cycle.next=cycle;
  for(const payload of [null,true,1.5,[shared,shared],{a:{b:"private"}},Infinity,new Date(0),cycle])
    await sample({kind:"grant",payload});
  // Two independent provider queues share only the filesystem lock. Hold A
  // until B's real exclusive create has failed and the retry loop calls wait.
  const seed = {kind:"api-key",key:"seed"};
  const original = yaml.stringify({version:1,records:{[key]:seed}});
  await fs.writeFile(filename,original,{mode:0o600});
  function provider() {
    return Object.assign(new Local(),{spec:{filename},text:original,values:new Map(),records:new Map([[key,seed]]),
      operations:Promise.resolve(),closed:false,ctx:{logger:{warn:(...a)=>assert.fail(String(a))}},notifyUpdated(){},notifyRecordUpdated(){}});
  }
  const a=provider(),b=provider();
  let releaseFirst,markEntered,timer;
  const firstEntered=new Promise(resolve=>{markEntered=resolve;});
  const firstMayFinish=new Promise(resolve=>{releaseFirst=resolve;});
  const bounded=new Promise((_,reject)=>{timer=setTimeout(()=>reject(Error("lock fixture timed out")),10000);});
  let retries=0,seen,textAtSecond,first,second;
  setContentionObserver(()=>{retries++;releaseFirst();});
  try {
    first=a.modifyRecord(key,async current=>{
      assert.deepEqual(current,seed);markEntered();
      await firstMayFinish;
      return {kind:"api-key",key:current.key+"A"};
    });
    await Promise.race([firstEntered,bounded,first.then(()=>{throw Error("callback never entered");})]);
    second=b.modifyRecord(key,async current=>{
      seen=current;textAtSecond=await fs.readFile(filename,"utf8");
      return {kind:"api-key",key:current.key+"B"};
    });
    await Promise.race([Promise.all([first,second]),bounded]);
    assert.ok(retries>0);
    assert.deepEqual(seen,{kind:"api-key",key:"seedA"});
    const raw=yaml.parseDocument(textAtSecond).toJS().records;
    const g=declare(raw), prior="⟨some "+q(original)+",[("+q(key)+","+term(g,seed)+")]⟩";
    const cb='(fun v => match v with | some (.apiKey (some s) _) => .ok (some (.apiKey (some (s ++ "B")) none)) | _ => .ok none)';
    const plan="(locked "+g.name+" "+q(filename)+" "+q(key)+" "+prior+" (attempt "+g.name+
      ' (fun _ => "") '+q(filename)+" "+q(textAtSecond)+" "+g.start+") "+cb+")";
    checks.observe("input "+plan+" == some "+term(g,seen),true);
    const final=await b.readRecord(key);
    assert.deepEqual(final,{kind:"api-key",key:"seedAB"});
    assert.deepEqual(yaml.parse(await fs.readFile(filename,"utf8")).records[key],final);
    checks.observe("after "+plan+" (some "+term(g,seed)+') "/fixture" '+q(filename)+
      ' ⟨true,some "rendered",true,true⟩ host == some '+term(g,final),true);
  } finally {
    clearTimeout(timer);
    releaseFirst();setContentionObserver(undefined);
    await Promise.allSettled([first,second]);
  }
  console.log(checks.write()+" locked record mutation observations");
};
