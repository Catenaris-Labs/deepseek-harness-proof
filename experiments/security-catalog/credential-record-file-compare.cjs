// Use the YAML decoder only to encode inputs. Expected results come from the
// pinned provider's watcher, record methods and Settings RPC over a real file.
const fs = require("node:fs/promises");
const assert = require("node:assert/strict");
const {oracle} = require("./oracle.cjs");
const q = JSON.stringify;

function graph(root) {
  const ids = new Map(), nodes = [];
  function term(value) {
    if (value === null) return ".null";
    switch (typeof value) {
      case "undefined": return ".undef";
      case "string": return "(.text "+q(value)+")";
      case "boolean": return "(.boolean "+value+")";
      case "number": {
        const bits = Buffer.alloc(8);
        bits.writeDoubleBE(value);
        return "(.number "+bits.readBigUInt64BE()+")";
      }
      case "object": {
        if (!ids.has(value)) {
          const i = nodes.length;
          ids.set(value,i);
          nodes.push(null);
          const kind = Array.isArray(value) ? "array" : Object.getPrototypeOf(value) === Object.prototype ? "plain" : "foreign";
          const fields = Object.entries(value).map(([key,v]) => "("+q(key)+","+term(v)+")");
          nodes[i] = "⟨."+kind+",["+fields.join(",")+"]⟩";
        }
        return "(.ref ⟨"+ids.get(value)+",by decide⟩)";
      }
      default: return ".unsupported";
    }
  }
  const start = term(root);
  const entries = nodes.map((node,i) => "| "+i+" => "+node).join(" ");
  return {start,term:value=>{
    if(value!==null && typeof value==="object") assert.ok(ids.has(value),"object outside the encoded input graph");
    return term(value);
  },objects:[...ids.keys()],indexOf:value=>ids.get(value),size:Math.max(1,nodes.length),heap:nodes.length ?
    "fun i => match i.val with "+entries+" | _ => ⟨.plain,[]⟩" : "fun _ => ⟨.plain,[]⟩"};
}

module.exports = async function compare({yaml,Local,helpers,filename,out,controller,model,id,reply,setContentionObserver}) {
  const defs = ["open CredentialRecordFile",
    "private def errors (o : Except CredentialRefresh.Diagnostic α) := match o with | .error e => #[e.name,e.message] | .ok _ => #[]",
    "private def rows (o : Except CredentialRefresh.Diagnostic (Store n)) : Store n := match o with | .ok s => s | _ => []"];
  const checks = oracle(out,"CredentialRecordFileObservations","CredentialRecordFile",defs);
  let seq = 0;
  function input(root) {
    const g = graph(root), name = "heap"+seq++;
    defs.push("private def "+name+" : Heap "+g.size+" := "+g.heap);
    return {...g,name};
  }
  const key = "scope/item";
  const records = v => ({[key]:v});
  async function sample(doc) {
    const decoded = yaml.parseDocument(doc,{prettyErrors:true,uniqueKeys:true}).toJS().records;
    const g = input(decoded);
    const quote = q(JSON.stringify(decoded?.[key]?.kind) ?? "undefined");
    const parsed = "(parse "+g.name+" (fun _ => "+quote+") "+q(filename)+" "+g.start+")";
    const snapshot = "(rows "+parsed+")";
    const notices = [], warnings = [], previous = {kind:"api-key",key:"previous fixture"};
    const oldText = "version: 1\nrecords: {old/entry: {kind: api-key, key: previous fixture}}\n";
    await fs.writeFile(filename,doc,{mode:0o600});
    const local = Object.assign(new Local(),{spec:{filename},text:oldText,values:new Map(),
      records:new Map([["old/entry",previous]]),operations:Promise.resolve(),closed:false,
      ctx:{logger:{warn:(...args)=>warnings.push(args)}},notifyUpdated:k=>notices.push(k),notifyRecordUpdated:k=>notices.push(k)});
    await local.refresh();
    const err = warnings[1]?.[0];
    checks.observe("errors "+parsed,err ? [err.name,err.message] : []);
    if (err) {
      assert.deepEqual(warnings[0],["credentials-local: reload failed at %s; keeping the last good document",filename]);
      assert.equal(local.text,oldText);
      assert.deepEqual([...local.records],[["old/entry",previous]]);
      assert.deepEqual(notices,[]);
      controller.ctx = {get:()=>local};
      for (const action of ["set","unset"]) {
        const message = action === "set" ? await model.storeCredential("TARGET","fixture") : await model.removeCredential("TARGET");
        const edit = action === "set" ? '(.set "fixture")' : ".unset";
        const previousCache = '⟨some '+q(oldText)+',[("old/entry",.apiKey (some "previous fixture") none)]⟩';
        const attempt = "(attempt "+g.name+" (fun _ => "+quote+") "+q(filename)+" "+q(doc)+" "+g.start+")";
        const refusal = "(writeMessage "+q(filename)+" "+previousCache+" "+attempt+" (fun _ => none))";
        const reason = '(CredentialRpc.reason "TARGET" '+edit+" true "+refusal+")";
        checks.observe("(CredentialRpc.wire "+q(id)+" "+reason+").text == "+q(reply()),true);
        checks.observe("(CredentialRpc.modelsMessage "+reason+").toList.toArray",[message]);
        assert.equal(await fs.readFile(filename,"utf8"),doc);
        assert.deepEqual(notices,[]);
      }
      return;
    }
    assert.equal(local.text,doc);
    const list = await local.listRecords();
    for(const entry of list) assert.deepEqual(Object.keys(entry).sort(),["key","kind"]);
    checks.observe("((listed "+snapshot+").map (fun p => #[p.1,p.2])).toArray",list.map(v=>[v.key,v.kind]));
    for(const k of [key,"old/entry"]) {
      const info = await local.describeRecord(k);
      assert.deepEqual(info,info.configured ? {configured:true,kind:info.kind,writable:true} : {configured:false,writable:true});
      checks.observe("(described "+snapshot+" "+q(k)+").toList.toArray",info.kind ? [info.kind] : []);
    }
    for(const {key:k} of list) {
      const value = await local.readRecord(k);
      let expected;
      if (value.kind === "grant") {
        assert.deepEqual(value.payload,decoded[k].payload);
        expected = "(.grant "+g.term(decoded[k].payload)+")";
      } else {
        const option = x => x === undefined ? "none" : "(some "+q(x)+")";
        const env = value.env === undefined ? "none" : "(some ["+Object.entries(value.env).map(([k,v])=>"("+q(k)+","+q(v)+")")+"])";
        expected = "(.apiKey "+option(value.key)+" "+env+")";
      }
      checks.observe(snapshot+".lookup "+q(k)+" == some "+expected,true);
    }
  }
  const wrap = records => yaml.stringify({version:1,...records===undefined?{}:{records}});
  for(const value of [undefined,null,{},[],false,{"incomplete":{}},{"Bad/id":null},{"scope/id/x":{}},
    ...[null,[],{},{kind:"other"},{kind:{tag:"fixture"}},{kind:"api-key"},{kind:"api-key",key:""},
    {kind:"api-key",key:7},{kind:"api-key",env:[]},{kind:"api-key",env:{"bad-name":"fixture"}},
    {kind:"api-key",env:{A:""}},{kind:"api-key",env:{A:9}},{kind:"api-key",extra:"unused"},
    {kind:"grant"},{kind:"grant",extra:0,payload:null},{kind:"grant",payload:null},
    {kind:"grant",payload:Infinity},{kind:"grant",payload:[1,NaN]}].map(records)]) await sample(wrap(value));
  for(const secret of ["fixture one","另一个值🔑"]) {
    await sample(wrap({[key]:{kind:"api-key",key:secret,env:Object.fromEntries([["A",secret],["__proto__",secret]])},
      "scope/other":{kind:"grant",payload:{a:[false,secret,-2.5]}}}));
    await sample("version: 1\nrecords:\n  scope/item:\n    kind: grant\n    payload: {first: &shared ["+q(secret)+"], second: *shared}\n");
  }
  await sample("version: 1\nrecords:\n  scope/item:\n    kind: grant\n    payload: &cycle [*cycle]\n");
  for(const v of [new Date(0),1n,undefined,Object.create(null),-0,Number.MIN_VALUE,Number.MAX_VALUE,
    NaN,Infinity,-Infinity,{a:[1,"a",false]},[undefined,Infinity],[Infinity,undefined]]) {
    const g = input(v), place = "record validation";
    let fault = [];
    try { helpers.assertJsonValue(place,v,new Set()); } catch (e) { fault = [e.name,e.message]; }
    checks.observe("(match checkPayload "+g.name+" "+q(place)+" "+g.start+" with | some e => #[e.name,e.message] | none => #[])",fault);
  }
  await require("./record-mutation-compare.cjs")({yaml,Local,filename,out,graph,setContentionObserver});
  console.log(checks.write()+" local credential record file observations");
};
module.exports.graph = graph;
