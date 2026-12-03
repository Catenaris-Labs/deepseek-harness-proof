// Reflection and subscription checks stay in process. Use native standard
// decorators and the actual provider methods; suspend only the storage reads.
const assert = require("node:assert/strict");
const {createRequire} = require("node:module");
const path = require("node:path");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {literal:L,oracle}=require("./oracle.cjs");
const lookup=createRequire(path.resolve(dsh,"packages/account/deepseek-account/package.json"));
const zod=process.env.DSH_ZOD_ROOT||"zod";
assert.equal(lookup(path.join(zod,"package.json")).version,"4.6.6");
const z=lookup(zod).z;
const src=file("account/deepseek-account/src/index.ts"),proto=file("typert/protocol/src/index.ts");
const rpc=file("api/gateway/src/index.ts"),protocol=file("account/deepseek-account/src/protocol.ts");
const decls=["TYPERT_REMOTE_SEGMENT_PATTERN","isTypertRemoteSegment","REMOTE_OPTION_KEYS","REMOTE_METHOD_DESCRIPTOR",
  "markerOptions","resourceReaders","remoteDecorator","remoteMethods","readRemoteMethodDescriptor",
  "addMarkerInitializer","mark","sameInvocation","validateName"];
const remote=only(proto,n=>ts.isFunctionDeclaration(n)&&n.name?.text==="Remote"&&!!n.body);
const {Remote,remoteMethods}=load(declarations(proto,decls)+"\n"+remote.getText(),"({Remote,remoteMethods})");
const {grant}=load(declarations(src,["grant"]),"({grant})",{z});
const platformError=protocol.statements.find(n=>n.name?.text==="PlatformAuthError");
const PlatformAuthError=load(platformError.getText(),"PlatformAuthError");
const cls=src.statements.find(n=>ts.isClassDeclaration(n)&&n.name?.text==="DeepSeekAccount");
// Keep every method, including undecorated ones. Bypass boot-time I/O and
// supply the account's fixed binding separately from the native marker list.
const body=cls.members.filter(ts.isMethodDeclaration).map(m=>m.getText()).join("\n");
const compiled=ts.transpileModule("class Account {"+body+"}",{compilerOptions:{
  target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.CommonJS,experimentalDecorators:false}}).outputText;
const Account=Function("Remote","Service","grant","KEY","PlatformAuthError",
  compiled+"\nreturn Account")(Remote,{init:Symbol("init")},grant,"account-key",PlatformAuthError);
const audit=oracle(out,"AccountWatchObservations","AccountWatch",["open AccountWatch AccountIdentity AccountRoute",
  'private def attemptRow (a : AccountWatch.Attempt) := #[a.id,a.phase,a.authorizeUrl.getD "",a.expiresAt.getD "",a.errorCode.getD ""]',
  'private def stateRow (s : StateView) := #[s.status,s.usage,s.topUp] ++ (s.attempt.map attemptRow).getD #[]',
  'private def traceRows (t : Trace) := t.updates.toArray.map (fun (k,v) => #[k] ++ stateRow v)']);
const platform="https://platform.deepseek.com";
function reflection(){
  const service=new Account();
  service.typertRemote={service,serviceKey:"deepseekAccount",namespace:"account"};
  const names=["endpointOf","isObject","originalOf","readBinding","methodParameterNames","invalidSignature"];
  const env=load(declarations(rpc,names),"({"+names.join(",")+"})",{symbols:{original:Symbol("original")},TypertGatewayError:Error});
  const Gateway=methods(rpc,["collectSrcClaims","resolveDescriptor","resolveSrcDescriptor","srcDescriptor"],
    {...env,remoteMethods,TypertGatewayError:Error});
  const g=new Gateway();
  g.ctx={reflect:{props:{deepseekAccount:{type:"service"}}},get:()=>service,
    typert:{local:{get:()=>undefined,hasSeen:()=>false},lookups:{definitions:()=>[]}}};
  const claims=[...g.collectSrcClaims()];
  assert.equal(claims.length,12);
  const artifacts=require("./account-typert-fixture.cjs")(compiler,dsh,z);
  assert.deepEqual(artifacts.map(m=>m.namespace+"/"+m.method).sort(),[...claims].sort());
  for(const d of artifacts){
    const ep=d.namespace+"/"+d.method;
    assert.equal(d.service,"deepseekAccount");
    audit.observe("awMember "+L(ep),d.implementation??d.method);
    audit.observe("awStream "+L(ep),d.mode==="stream");
    audit.observe("awArity "+L(ep),d.parameters.length);
    audit.observe("awSignal "+L(ep),!!d.cancellation);
    if(ep==="account/watch")assert.deepEqual(d.parameters,[]);
  }
  for(const ep of claims){
    const [ns,key]=ep.split("/");
    const d=g.resolveDescriptor(ns,key,ep);
    assert.equal(d.service,"deepseekAccount");assert.equal(d.namespace,ns);
    audit.observe("awMember "+L(ep),d.implementation??d.method);
    audit.observe("awStream "+L(ep),d.mode==="stream");
    audit.observe("awArity "+L(ep),d.parameters.length);
    audit.observe("awSignal "+L(ep),!!d.cancellation);
    if(key==="watch")assert.deepEqual(d.parameters,[]);
  }
  for(const m of ["getDeviceIdentity","getPlatformSession","resolveRequestCredential","watchState"]){
    assert.ok(!claims.includes("account/"+m));
    audit.observe("awMember "+L("account/"+m),"");
  }
  const registry=file("typert/registry/src/service.ts");
  const classText=name=>registry.statements.find(n=>ts.isClassDeclaration(n)&&n.name?.text===name).getText();
  const Store=load(declarations(registry,["typertEndpoint","validateInvocation","validateCodec","validateWireName","validateSegment","validateNonempty"])+
    classText("ChangeSource")+classText("DescriptorStore"),"DescriptorStore");
  const R=methods(registry.statements.find(n=>ts.isClassDeclaration(n)&&n.name?.text==="TypertRegistry"),["register"],{});
  const store=new Store("local",(_event,error)=>{throw error;});
  const registryInstance=Object.assign(new R(),{schemas:new Map(),packages:new Map(),localStore:store,
    ctx:{effect:generator=>generator().next().value},validatePackage:c=>({key:c.package}),validateSchemas:()=>[]});
  g.ctx.typert.local=store;
  const withdraw=registryInstance.register({package:"account",invocations:artifacts});
  for(const ep of claims){
    const d=g.resolveDescriptor(...ep.split("/"),ep);
    assert.equal(d,store.get(ep));
    audit.observe("awMember "+L(ep),d.implementation??d.method);
    audit.observe("awArity "+L(ep),d.parameters.length);
  }
  withdraw();
  for(const ep of claims){
    assert.ok(store.hasSeen(ep));
    assert.throws(()=>g.resolveDescriptor(...ep.split("/"),ep),e=>e.message==="gateway/definition-unavailable");
  }

}

const turn=()=>new Promise(r=>setImmediate(r));
const opts=v=>v==null?"none":"(some "+L(v)+")";
const pub={id:"attempt1",phase:"waiting-browser",authorizeUrl:platform+"/dsh/authorize?from=fixture",expiresAt:17.25};
const fields=["id","phase","authorizeUrl","expiresAt","errorCode"];
const attemptTerm=a=>a==null?"none":"(some ⟨"+[L(a.id),L(a.phase),opts(a.authorizeUrl),opts(a.expiresAt===undefined?undefined:String(a.expiresAt)),opts(a.errorCode)].join(",")+"⟩)";
function stateRow(s){
  assert.deepEqual(Object.keys(s).sort(),["attempt","links","status"]);
  assert.deepEqual(Object.keys(s.links).sort(),["topUpUrl","usageUrl"]);
  if(s.attempt)assert.ok(Object.keys(s.attempt).every(k=>fields.includes(k)));
  return [s.status,s.links.usageUrl,s.links.topUpUrl,...(s.attempt?fields.map(k=>String(s.attempt[k]??"")):[])];
}
function stored(kind,token){
  const raw=kind==="absent"?undefined:{kind:kind==="kind"?"secret":"grant",payload:{
    token:kind==="bad"?"":token,version:1,issuer:kind==="issuer"?"https://other.invalid":platform}};
  const slot=kind==="failed"?".failed":raw?"(.entry ⟨"+[L(raw.kind),"some 1",opts(raw.payload.token),opts(raw.payload.issuer)].join(",")+"⟩)":".absent";
  return {raw,slot};
}
const tags={identity:".identity",snapshot:".snapshot","credentials-changed":".credential"};
const list=xs=>"["+xs.join(",")+"]";
async function scenario(rounds,token){
  const p=new Account(), reads=[],slots=[],rows=[],calls=[];
  const ctl=new AbortController();
  Object.assign(p,{origin:platform,listeners:new Set(),closed:false,detailsLifetime:new AbortController(),
    ctx:{credentials:{readRecord(key){assert.equal(key,"account-key");return new Promise((resolve,reject)=>reads.push({resolve,reject}));}}}});
  const stream=p.watchState(ctl.signal);
  let waiting=false,ended=false,error;
  function pull(){
    waiting=true;
    calls.push(stream.next().then(item=>{
      waiting=false;ended=item.done;
      if(!item.done){assert.deepEqual(Object.keys(item.value).sort(),["state","type"]);rows.push([item.value.type,...stateRow(item.value.state)]);}
    },e=>{ended=true;waiting=false;error=e instanceof PlatformAuthError?e.code:e.message;}));
  }
  const terms=[];
  for(const r of rounds){
    const before=r.before??[],during=r.during??[],a=r.attempt??null;
    const emit=n=>p.changed(n);
    if(r.closed)p.closed=true;
    if(r.aborted)ctl.abort();
    before.forEach(emit);
    if(!waiting&&!ended)pull();
    await turn();
    terms.push("⟨"+[list(before.map(k=>tags[k])),list(during.map(k=>tags[k])),!!r.closed,!!r.aborted,
      !!r.changed,!!r.closedAfter,!!r.abortedAfter,attemptTerm(a)].join(",")+"⟩");
    if(!reads.length)continue;
    assert.equal(reads.length,1);
    const {raw,slot}=stored(r.kind??"ok",token);
    slots.push(slot);
    p.attempt=a?{view:a,initialProfile:{token},clientHeaders:{private:token}}:undefined;
    during.forEach(emit);
    if(r.changed)p.invalidateDetails();
    if(r.closedAfter)p.closed=true;
    if(r.abortedAfter)ctl.abort();
    const job=reads.shift();
    if(r.kind==="failed")job.reject(Error("read-error"));else job.resolve(raw);
    await turn();
  }
  assert.equal(reads.length,0,"fixture must settle all actual reads");
  ctl.abort();
  await Promise.all(calls);await stream.return();
  assert.equal(p.listeners.size,0);
  const term="watch (fun n => ("+list(slots)+" : List Slot)[n]?.getD .absent) "+list(terms);
  audit.observe("traceRows ("+term+")",rows);
  audit.observe("("+term+").reads",slots.length);
  audit.observe('('+term+').error.getD ""',error??"");
}
async function progressViews(){
  const p=new Account();
  const changes=[{phase:"waiting-browser",authorizeUrl:pub.authorizeUrl,expiresAt:17.25},
    {phase:"exchanging"},{phase:"committing"},{phase:"succeeded"},{phase:"failed",errorCode:"storage"}];
  const a={view:{id:"a",phase:"initializing"},clientHeaders:{credential:"private-fixture"},completionUrl:"private-redirect"};
  Object.assign(p,{attempt:a,origin:platform,listeners:new Set(),ctx:{credentials:{readRecord:async()=>undefined}}});
  const terms=[];
  async function inspect(){
    const expected='fromStatus "signed-out" (some (loginView "a" '+list(terms)+'))';
    const actual=await p.getState();
    audit.observe('match '+expected+' with | .ok state => stateRow state | .error e => #[e]',stateRow(actual));
    audit.observe('attemptRow (loginView "a" '+list(terms)+')',fields.map(k=>String(a.view[k]??"")));
  }
  await inspect();
  for(const change of changes){
    p.update(a,change);
    terms.push("⟨"+[L(change.phase),opts(change.authorizeUrl),opts(change.expiresAt===undefined?undefined:String(change.expiresAt)),opts(change.errorCode)].join(",")+"⟩");
    await inspect();
  }
}
(async()=>{
  reflection();
  await progressViews();
  for(const token of ["first-account-token","replacement-account-token"]){
    for(const kind of ["absent","kind","bad","ok","issuer","failed"])
      for(const attempt of [undefined,pub,{id:"done",phase:"succeeded"},{id:"err",phase:"failed",errorCode:"protocol"}])
        await scenario([{kind,attempt}],token);
    for(const r of [
      [{},{before:["identity"]},{before:["snapshot"],attempt:pub}],
      [{during:["snapshot","credentials-changed","identity"]},{}, {before:["identity"]}],
      [{changed:true,during:["credentials-changed"]},{kind:"absent",attempt:pub}],
      [{changed:true,during:["identity"]},{before:["credentials-changed"],attempt:pub}],
      [{aborted:true}],[{closed:true}],[{abortedAfter:true}],[{closedAfter:true}],
      [{abortedAfter:true,kind:"failed"}],[{closedAfter:true,kind:"kind"}],
      [{},{before:["credentials-changed","snapshot","credentials-changed"]},{before:["snapshot"],aborted:true}]
    ])await scenario(r,token);
  }
  console.log("Recorded "+audit.write()+" account RPC and watch observations.");
})().catch(e=>{console.error(e);process.exitCode=1;});
