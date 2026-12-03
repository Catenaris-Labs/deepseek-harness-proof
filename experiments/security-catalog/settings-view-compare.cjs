// Execute DSH's real schema runtime, both stock schemas, and the controller over private in-memory form entries.
const assert=require("node:assert/strict");
const fs=require("node:fs"), path=require("node:path");
const [compiler,root,out]=process.argv.slice(2);
const {ts,parse}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,root);
const {literal:L,oracle}=require("./oracle.cjs");
const get=(tree,names,env={})=>load(declarations(tree,names),"{"+names.join(",")+"}",env);
const definitions=["open HarnessSecurity.SettingsView",
  "def pairWire (fs : Fields) := (fs.flatMap (fun (k,v) => [k,v])).toArray",
  'def schemaWire (s : Form) := ([toString s.uid,s.rootType,s.rootMetadata] ++ s.children.flatMap (fun c => [c.name,toString c.uid,c.typeName,c.metadata])).toArray',
  'def wire (o : Output) : Array (Array String) := #[((o.notice.toList.flatMap fun (n,r) => [n,toString r]).toArray)] ++ (o.descriptor.toList.flatMap (fun v => [#[v.ns,toString v.auto,v.applies,toString v.revision],schemaWire v.schema,pairWire v.value,pairWire v.base,pairWire v.user,(v.secrets.flatMap (fun (p,b) => p ++ [toString b])).toArray])).toArray'];
const checks=oracle(out,"SettingsViewObservations","SettingsView",definitions);
const compiled=new Map();
function vendor(name) {
  if(!compiled.has(name)){
    const source=fs.readFileSync(path.join(root,"vendor",name+".ts"),"utf8");
    const code=ts.transpileModule(source,{compilerOptions:{target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.CommonJS}}).outputText;
    compiled.set(name,Function("exports","require","globalThis",code));
  }
  return compiled.get(name);
}
const fiber=parse(fs.readFileSync(path.join(root,"vendor/cordis/src/fiber.ts"),"utf8"));
const resolveConfig=load(fiber.statements.find(n=>ts.isFunctionDeclaration(n)&&n.name.text==="resolveConfig").getText(),"resolveConfig",{ValidationError:Error});
const schemaSource=file("settings/settings/src/schema.ts"), settings=file("settings/settings/src/index.ts");
const redact=get(file("settings/settings/src/redact.ts"),["isRecord","walk","redactSecrets"]);
const controller=file("api/settings-controller/src/index.ts");
const Host=methods(controller,["provider","describe","write","update","mutate","replace"],{
  ...get(controller,["namespaceView"]),settingsNamespaceRequestSchema:{safeParse:x=>({success:true,data:x})},Remote:()=>undefined
});
const constants=get(file("web/web-search-deepseek/src/provider.ts"),["DEEPSEEK_DEFAULT_MODEL","DEEPSEEK_DEFAULT_API_VERSION","DEEPSEEK_DEFAULT_MAX_TOKENS","DEEPSEEK_DEFAULT_MAX_USES"]);
function world(){
  const globals=Object.create(globalThis);
  globals.__schemastery_index__=0;
  function execute(name,deps={}) {
    const exports={};
    vendor(name)(exports,id=>{assert.ok(Object.hasOwn(deps,id),id);return deps[id];},globals);
    return exports;
  }
  const misc=execute("cosmokit/src/misc"), vol=execute("cosmokit/src/volatile");
  const types=execute("cosmokit/src/types",{"./misc.ts":misc,"./volatile.ts":vol});
  const z=execute("schemastery/src/index",{"@deepseek-ai/cosmokit":{...misc,...vol,...types}}).default;
  const search=get(file("web/web-search-deepseek/src/index.ts"),["DEFAULT_API_KEY_ENV","Config"],{z,...constants}).Config;
  const account=get(file("account/deepseek-account/src/index.ts"),["Config"],{Schema:z}).Config;
  const helpers=get(schemaSource,["plainConfig","plainSchema","volatileForm","projectForm","isExpression","isVolatilePath"],{z,...vol,...redact});
  const Forms=methods(settings,["describe","schema","write","update","replace","mutate"],{...helpers,...redact,
    ...get(settings,["inheritedConfig","cloneJsonShaped","isPlainObject","member","applyPathOp","mergeLayers"],{resolveConfig}),
    FiberState:{ACTIVE:"active"},interpolate:(_ctx,v)=>v});
  const notices=[],forms=new Forms(),host=new Host();
  Object.assign(forms,{revisions:new Map(),presentations:new Map(),writable:true});
  host.ctx={get:()=>forms};
  const entry=(ns,schema)=>({id:ns,options:{id:ns},fiber:{uid:7,ctx:{fiber:{}},state:"active",runtime:{Config:schema}}});
  const target=entry("web-search-deepseek",search),accountEntry=entry("deepseek-account",account);
  const acct={entry:accountEntry,inherited:{},override:{}};
  let rows;
  forms.ownerContext={emit:(event,...args)=>{assert.equal(event,"settings/document-updated");notices.push(args);},
    configEditor:{configuration:()=>rows,entries:()=>rows.map(row=>row.entry),
      edit:async(e,mutate)=>{
        assert.equal(e,target);
        const row=rows.find(x=>x.entry===e);
        const next=mutate(target.options.config,row.inherited);
        row.override=next;
        target.options.config=next;
        target.fiber.effectiveConfig=resolveConfig(target.fiber.runtime,next);
      }}};
  function input(s){
    notices.length=0;
    accountEntry.options.config={requestHeaders:s.headers,accountRequestHeaders:s.headers};
    accountEntry.fiber.effectiveConfig=resolveConfig(accountEntry.fiber.runtime,accountEntry.options.config);
    if(!s.active){rows=[acct];return;}
    target.options.config=s.raw;
    target.fiber.effectiveConfig=resolveConfig(target.fiber.runtime,s.effective);
    forms.presentations.set(target.fiber.ctx.fiber,{auto:s.auto});
    rows=[acct,{entry:target,inherited:s.base,override:s.user}];
  }
  return {host,forms,helpers,target,input,notices,globals};
}
const opt=v=>v===undefined?"none":"(some "+L(v)+")";
function layer(obj) {
  const rows=Object.entries(obj).filter(([,v])=>v!==undefined);
  return "(fun k => "+rows.map(([k,v])=>"if k = "+L(k)+" then some "+L(JSON.stringify(v))+" else ").join("")+"none)";
}
const baseline={model:"public-model",apiKeyEnv:"DSH_SEARCH_CREDENTIAL",maxUses:3,extra:"outside the form"};
function sample(key,baseKey,userKey,rawKey=key,auto=true) {
  const config=(publics,secret)=>secret===undefined?{...publics}:{...publics,apiKey:secret};
  return {active:true,auto,raw:config(baseline,rawKey),effective:config(baseline,key),
    base:config({baseURL:"https://service.invalid"},baseKey),user:config({maxTokens:71},userKey),
    headers:{test:key??"unset"}};
}
let serial=0;
function inputs(w) {
  const row=w.forms.ownerContext.configEditor.configuration().find(r=>r.entry===w.target);
  if(!row)return {term:"none"};
  const index=w.globals.__schemastery_index__;
  try {
    const raw=w.target.options.config;
    const pub=JSON.stringify([w.target.fiber.uid,w.target.fiber.runtime.Config.toJSON(),
      Object.entries(raw).map(([k,v])=>k==="apiKey"?[k]:[k,v])]);
    // Intern the potentially large public fingerprint by exact bytes, retaining equality.
    if(!fingerprints.has(pub))fingerprints.set(pub,"raw-"+fingerprints.size);
    const ref="settingsFrame"+serial++;
    const layers=[w.helpers.plainConfig(w.target.fiber.effectiveConfig),
      w.helpers.plainConfig(resolveConfig(w.target.fiber.runtime,row.inherited)),row.override];
    const auto=w.forms.presentations.get(w.target.fiber.ctx.fiber)?.auto??true;
    definitions.push("def "+ref+" : Frame := ⟨⟨"+L(fingerprints.get(pub))+","+opt(raw.apiKey)+"⟩,"+
      auto+","+index+","+layers.map(layer).join(",")+"⟩");
    return {term:"some "+ref};
  } finally {
    // Oracle-only allocations must not advance the source runtime's schema IDs.
    w.globals.__schemastery_index__=index;
  }
}
const fingerprints=new Map();
function observed(v,notices) {
  const fields=[notices.flatMap(([name,n])=>[name,String(n)])];
  if(v){
    assert.deepEqual(Object.keys(v),["ns","autoGenerate","schema","value","base","user","applies","secrets","revision"]);
    fields.push([v.ns,String(v.autoGenerate),v.applies,String(v.revision)]);
    const {uid,refs}=v.schema, root=refs[uid];
    assert.deepEqual(Object.keys(v.schema).sort(),["refs","uid"]);
    assert.deepEqual(Object.keys(root).sort(),["dict","meta","type"]);
    const children=Object.entries(root.dict);
    assert.equal(Object.keys(refs).length,children.length+1);
    assert.equal(new Set([uid,...children.map(([,id])=>id)]).size,children.length+1);
    const schemaWire=[String(uid),root.type,JSON.stringify(root.meta)];
    for(const [name,id] of children) {
      const child=refs[id];
      assert.deepEqual(Object.keys(child).sort(),["meta","type"]);
      schemaWire.push(name,String(id),child.type,JSON.stringify(child.meta));
    }
    fields.push(schemaWire);
    for(const map of [v.value,v.base,v.user])fields.push(Object.entries(map).flatMap(([k,x])=>[k,JSON.stringify(x)]));
    fields.push(v.secrets.flatMap(e=>{assert.deepEqual(Object.keys(e),["path","set"]);return [...e.path,String(e.set)];}));
  }
  return fields;
}
function inspect(sequence) {
  const w=world(),terms=[],outputs=[],bytes=[];
  for(const s of sequence) {
    w.input(s);
    const meta=inputs(w);
    terms.push(meta.term);
    const result=w.host.describe();
    bytes.push(JSON.stringify([result,w.notices]));
    assert.deepEqual(Object.keys(result),["writable","hasDocument","namespaces"]);
    assert.equal(result.writable,true);assert.equal(result.hasDocument,true);
    assert.equal(result.namespaces.length,s.active?1:0);
    outputs.push(observed(result.namespaces[0],w.notices));
  }
  checks.observe("(history none ["+terms.join(",")+"]).map wire |>.toArray",outputs);
  return bytes;
}
function cases(rename) {
  const a=rename("alpha"), b=rename("beta"), c=rename("gamma"), off={active:false,headers:{test:a}};
  return [
    [off,off,sample(a,b,c),sample(a,b,c),sample(b,b,c),off,off,sample(a,c,a)],
    [sample(undefined,a,b),sample("",b,a),sample(b,undefined,undefined),sample(b,c,a,b,false)],
    [sample(a,a,a),sample(a,b,c,a,false),sample(a,b,c,a,true)],
    [sample(a,b,c),sample(c,b,a,c),sample(a,b,c),sample(b,c,a)],
    [sample(a,b,c,"fixed"),sample(b,c,a,"fixed")]
  ];
}
for(const [i,seq] of cases(x=>x).entries()){
  const bytes=inspect(seq);
  assert.deepEqual(inspect(cases(x=>"renamed-"+x)[i]),bytes);
}
async function writeResponses(){
  for(const mode of ["update","mutate","replace"]){
    const replies=[];
    for(const key of ["first-synthetic-key","different-synthetic-key"]){
      const w=world();w.input(sample("initial","base","user"));
      const terms=[],outputs=[],describe=w.forms.describe.bind(w.forms);
      let last;
      w.forms.describe=options=>{
        const meta=inputs(w), start=w.notices.length;
        const rows=describe(options);
        terms.push("("+(options?.redactSecrets?'some "web-search-deepseek"':"none")+","+meta.term+")");
        const notices=w.notices.slice(start);
        last={notices};
        outputs.push(options?.redactSecrets?undefined:observed(undefined,notices));
        return rows;
      };
      const request=mode==="mutate"?[{op:"set",path:["apiKey"],value:key}]:{apiKey:key,model:"public-model"};
      const reply=await w.host[mode]("web-search-deepseek",request,0);
      for(const fields of [reply.value,reply.user,reply.base])assert.ok(!Object.hasOwn(fields,"apiKey"));
      assert.deepEqual(reply.secrets,[{path:["apiKey"],set:true}]);
      assert.equal(outputs.at(-1),undefined);
      outputs[outputs.length-1]=observed(reply,last.notices);
      assert.equal(terms.length,3);
      checks.observe("(writeReads none ["+terms.join(",")+"]).map wire |>.toArray",outputs);
      replies.push(JSON.stringify([reply,w.notices]));
    }
    assert.equal(replies[0],replies[1]);
  }
}
async function main() {
  await writeResponses();
  console.log("Stock settings response histories:",checks.write());
  await require("./settings-notice-compare.cjs")({compiler,root,out,world,sample});
}
main().catch(e=>{console.error(e);process.exitCode=1;});
