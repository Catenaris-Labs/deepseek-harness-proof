// Offline Platform peer, credential store, and browser callback. Execute the
// original account methods, authorization service, schemas and Node stream.
const assert = require("node:assert/strict");
const path = require("node:path");
const {createRequire} = require("node:module");
const {Writable} = require("node:stream");
const streamPromises = require("node:stream/promises");
const fs = require("node:fs/promises");
const os = require("node:os");
const crypto = require("node:crypto");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {oracle,literal:L} = require("./oracle.cjs");
const req = createRequire(path.resolve(dsh,"packages/account/deepseek-account/package.json"));
const zod = process.env.DSH_ZOD_ROOT || "zod";
assert.equal(req(path.join(zod,"package.json")).version,"4.6.6");
const z = req(zod).z;
const account = file("account/deepseek-account/src/index.ts"), auth = file("credentials/authorization/src/index.ts");
function picked(tree,names,env={}) {return load(declarations(tree,names),"({"+names.join(",")+"})",env);}
const {credentialKey} = picked(file("credentials/credentials/src/index.ts"),["credentialKey","KEY_SEGMENT_PATTERN"],{brandString:x=>x});
const {KEY,DEVICE,device,grant} = picked(account,["KEY","DEVICE","device","grant"],{z,credentialKey});
const errors = picked(auth,["AuthorizationError","AuthorizationDeclinedError"],{HarnessError:Error});
const Authorization = methods(auth,["registerFlow","begin","attempt","settle","cancel","warnSettledListenerFailure"],errors);
const {Local,environment,yaml}=require("./credential-ref-file-compare.cjs").localProvider({root:dsh,file,methods,read:picked});
const notify=methods(file("credentials/credentials/src/index.ts"),["notifyRecordUpdated","fanOut","warnListenerFailure"],{});
const log = {error(...xs){effects.diag.push(xs);}};
const protocol = picked(file("account/deepseek-account/src/protocol.ts"),["PlatformAuthError","exchange","initialization","loginOrigin","browserUrl"],{z,console:log});
const transport = require("./signin-transport-compare.cjs")(out);
function platformPeer(fetch) {
  return picked(file("account/deepseek-account/src/protocol.ts"),["ACCOUNT_TOKEN_HEADER","PlatformAuthError","AccountUnauthorizedError",
    "envelope","callerCancelled","requestPlatform","platformRequest"],{z,fetch,console:log}).requestPlatform;
}
const requestPlatform=platformPeer((...args)=>effects.peer(...args));
const details = picked(file("account/deepseek-account/src/details.ts"),["user","profile","projectProfile"],{z,...protocol});
const meta = picked(file("account/deepseek-account/src/client-metadata.ts"),["platformClientHeaders","desktopClientHeaders","platformWireLocale"]);
const flowCall = only(account,n=>ts.isCallExpression(n) && n.expression.getText()==="ctx.authorization.registerFlow");
const ctor = flowCall.parent.parent;
const recordHook=only(ctor,n=>ts.isCallExpression(n) && n.expression.getText()==="ctx.on" && n.arguments[0]?.text==="credentials/record-updated");
const bindRecord=load("function bind(ctx){"+recordHook.getText()+"}","bind",{KEY});
const stockFlow = load("function flow(){return "+flowCall.arguments[0].getText()+"}","flow",{KEY,...protocol});
const uuid="025a079e-b3ed-4863-8ca3-d05d05266fb5", origin="https://platform.deepseek.com", openPage=origin+"/dsh/authorize";
const accountUse=require("./signin-account-use-compare.cjs")({compiler,dsh,out,z,KEY,Local,environment,yaml});
let effects;
const Account = methods(account,["startSignIn","run","getState","changed","update","rejectPayload","invalidateDetails","cancelSignIn","finishFailedCallback","cancelRequest","request"],{
  ...protocol,...details,...meta,requestPlatform,KEY,DEVICE,device,grant,Remote:()=>{},randomUUID:()=>uuid,
  randomBytes:n=>Buffer.alloc(n,++effects.draws),createHash:crypto.createHash,timingSafeEqual:crypto.timingSafeEqual,
  platform:()=>"fixture",arch:()=>"cpu",deviceOsVersion:()=>"version",Date:{now:()=>effects.now},streamPromises,console:log,
});
const proof=oracle(out,"SignInExchangeObservations","SignInExchange",[
  "open HarnessSecurity.SignInExchange",
  "private def host : SecretFile.Host := ⟨true,some ⟨[0,0,0,0,0,0],rfl⟩,true,false,fun _ => none,true⟩",
  'private def evidence (w : Option Write) := w.map (fun r => #[r.key,r.kind,toString r.version,r.token,r.issuer]) |>.getD #[]',
  'private def stored (t : String) : AccountIdentity.Slot := .entry ⟨"grant",some 1,some t,some "https://platform.deepseek.com"⟩',
]);
const list=xs=>"["+xs.join(",")+"]";
const term=s=>/[\u0000-\u001f]/u.test(s)?"(String.ofList "+list([...s].map(c=>"(Char.ofNat "+c.codePointAt(0)+")"))+")":L(s);
function pageTerm(raw,web) {
  try {
    const u=new URL(raw);
    const dest=new URL(u);
    dest.searchParams.set("login_source",web?"web":"desktop");
    return "(some ⟨"+[L(u.origin),L(u.protocol),L(u.pathname),!!u.username,!!u.password,!!u.hash,L(dest.href)].join(",")+"⟩)";
  } catch {return "none";}
}
async function scenario(token,mode,web,filename) {
  const events=new Map(), views=[], writes=[], notices=[], diag=[];
  const gate=Promise.withResolvers(), waiting=Promise.withResolvers(), entered=Promise.withResolvers(), inWrite=Promise.withResolvers();
  effects={diag,now:1000,draws:0};
  let state,record,exchangeBody,callback,lateCancel,priorKind;
  const observedKeys=[];
  const credentials={
    async readRecord(){return record;},
    async modifyRecord(key,fn){
      if(key===DEVICE) return {kind:"grant",payload:{id:uuid}};
      assert.equal(key,KEY);
      const next=await fn(record);
      writes.push([key,next.kind,String(next.payload.version),next.payload.token,next.payload.issuer]);
      if(mode==="write-fails") throw Error("controlled write rejection");
      if(mode==="cancel-during-write") {lateCancel=provider.cancelSignIn(uuid); await inWrite.promise;}
      record=next;
      if(mode!=="silent") {
        const changed=mode==="other-update"?DEVICE:KEY;
        observedKeys.push(changed);
        for(const listener of events.get("credentials/record-updated")??[]) listener(changed);
      }
      return record;
    },
    async describeRecord(key){
      assert.equal(key,KEY);
      if(mode==="typed-describe") throw new protocol.PlatformAuthError("expired");
      if(mode==="describe-fails") throw Error("controlled description failure");
      if(mode==="removed") record=undefined;
      return {configured:record!==undefined};
    },
  };
  const ctx={credentials,logger:{warn(...xs){diag.push(xs);},debug(){}},
    get:name=>name==="webServer"?{}:undefined,
    on(name,fn){const group=events.get(name)??new Set();events.set(name,group);group.add(fn);return ()=>group.delete(fn);},
    effect(fn){const it=fn();it.next();return ()=>it.return();},
    events:{dispatch(_mode,args){
      if(args[0]==="authorization/settled") return [(...xs)=>notices.push(xs)];
      assert.equal(args[0],"credentials/record-updated");
      if(args[1]===KEY) observedKeys.push(KEY);
      return [...events.get(args[0])??[]];
    }},
  };
  ctx.authorization=Object.assign(new Authorization(),{ctx,running:new Map(),flows:new Map()});
  const provider=Object.assign(new Account(),{ctx,origin,platform:null,listeners:new Set(),revocations:new Set(),
    detailsLifetime:new AbortController(),logoutLifetime:new AbortController(),attemptTimeout:100000,requestTimeout:100000,rewriteBrowserOrigin:false});
  let local;
  if(filename) {
    local=Object.assign(new Local(),{spec:{filename},text:undefined,values:new Map(),records:new Map(),
      operations:Promise.resolve(),closed:false,ctx:{...ctx,get:()=>environment},notifyUpdated:()=>assert.fail()});
    for(const name of ["notifyRecordUpdated","fanOut","warnListenerFailure"]) local[name]=notify.prototype[name];
    const modify=local.modifyRecord.bind(local);
    local.modifyRecord=(key,mutate)=>modify(key,async current=>{
      const next=await mutate(current);
      if(key===KEY) {priorKind=current?.kind;writes.push([key,next.kind,String(next.payload.version),next.payload.token,next.payload.issuer]);}
      return next;
    });
    ctx.credentials=local;
  }
  bindRecord.call(provider,ctx);
  ctx.authorization.registerFlow(stockFlow.call(provider));
  provider.listeners.add(kind=>{
    if(kind!=="snapshot") return;
    const view=provider.attempt.view;
    views.push({...view});
    if(view.phase==="waiting-browser") waiting.resolve();
  });
  const locale=["typed-describe","expired"].includes(mode)?"zh":"en";
  const wire=transport.fixture(meta.platformWireLocale(locale),web?"web":"desktop",uuid);
  effects.peer=async(url,init)=>{
    const method=new URL(url).pathname.split("/").at(-1);
    const body=JSON.parse(init.body);
    wire.sent(method,url,init);
    let result;
    if(method==="auth_init") {state=body.state;result={authorize_url:openPage,authorize_id:"init",expires_in:60};}
    else if(method==="auth_cancel") {result={};}
    else {assert.equal(method,"auth_exchange");exchangeBody=body;entered.resolve();result=await gate.promise;}
    return new Response(JSON.stringify({code:0,data:{biz_code:0,biz_data:result}}));
  };
  await provider.startSignIn({version:"1",locale,timezoneOffsetSeconds:0},"http://localhost:4321",web?"web":"desktop");
  await waiting.promise;
  const response=new Writable({write(part,_encoding,next){callback.body+=part.toString();next();}});
  response.writeHead=(status,headers)=>{callback={status,headers,body:""};return response;};
  const [handler]=events.get("webserver/request");
  const params=new URLSearchParams({state,code:"offline-code"});
  const valid="/oauth/callback?"+params;
  async function deliver(req,res,observed) {
    const occupied=provider.attempt.callback!==undefined,phase=provider.attempt.view.phase;
    const aborted=provider.attempt.controller.signal.aborted;
    let delegated=false;
    // The original handler executes its claim synchronously before its returned promise settles.
    const task=handler(req,res,()=>{delegated=true;});
    const tag=delegated?"next":provider.attempt.callback===res?"accept:"+new URL(req.url,"http://localhost:4321").searchParams.get("code"):String(observed());
    wire.received(req,phase,occupied,aborted,tag);
    await task;
  }
  async function probe(host,url,method="GET") {
    let result;
    const res={writeHead(status){result=status;return {end(){}};}};
    await deliver({method,headers:{host},url},res,()=>result);
  }
  if(mode==="ok" && web && token==="fixture-first") {
    await probe("localhost:4322",valid);
    await probe("[",valid);
    await probe("localhost:4321","http://[");
    await probe("localhost:4321","https://fixture.invalid"+valid);
    await probe("localhost:4321","/else?"+params);
    await probe("localhost:4321",valid,"POST");
    for(const p of [new URLSearchParams({code:"c"}),new URLSearchParams({state,code:""}),new URLSearchParams({state:"different",code:"c"}),
      new URLSearchParams([...params,["state",state]]),new URLSearchParams([...params,["code","later"]])])
      await probe("localhost:4321","/oauth/callback?"+p);
  }
  await deliver({method:"GET",headers:{host:"localhost:4321"},url:valid},response,()=>undefined);
  if(mode==="ok" && web && token==="fixture-first") await probe("localhost:4321",valid.replace("offline-code","later"));
  await Promise.race([entered.promise,provider.attempt.done.then(async()=>{await provider.attempt.running;throw Error("flow ended before exchange in "+mode);})]);
  assert.equal(exchangeBody.code,"offline-code");
  const raw=mode==="foreign-page"?"https://other.invalid/dsh/authorized":mode==="bad-page"?"missing URL":origin+"/dsh/authorized?keep=1";
  if(mode==="cancel-before") {lateCancel=provider.cancelSignIn(uuid);await Promise.resolve();}
  if(mode==="expired") effects.now=61000;
  gate.resolve({token,authorized_url:raw,user:mode==="invalid-profile"?{id:42}:{id:"public-user"}});
  inWrite.resolve();
  await provider.attempt.done;
  await lateCancel;
  const actual=await provider.getState();
  assert.equal(notices.length,1);
  if(local) {
    record=await local.readRecord(KEY);
    const cold=Object.assign(new Local(),{spec:{filename},text:undefined,values:new Map(),records:new Map(),
      operations:Promise.resolve(),closed:false,ctx:{get:()=>environment,logger:{warn:()=>assert.fail()}},
      notifyUpdated:()=>assert.fail(),notifyRecordUpdated(){}});
    await cold.refresh();
    assert.deepEqual(await cold.readRecord(KEY),{kind:"grant",payload:{version:1,token,issuer:origin}});
    assert.equal((await fs.stat(filename)).mode & 0o777,0o600);
    await accountUse.check(filename,token);
  }
  const x="(⟨"+L(origin)+",false,"+pageTerm(raw,web)+","+(mode==="cancel-before")+","+(mode==="expired")+
    ",⟨⟨false,some 1,1⟩,"+(mode!=="write-fails")+","+list(observedKeys.map(L))+","+
    (["describe-fails","typed-describe"].includes(mode)?"none":"some "+(mode!=="removed"))+","+L(mode==="typed-describe"?"expired":"protocol")+"⟩⟩ : Exchange)";
  const t=term(token), p="(⟨"+[L(uuid),L(openPage),L("61000"),web,L(meta.platformWireLocale(locale)),L(Buffer.alloc(16,effects.draws).toString("base64url"))].join(",")+"⟩ : Surface)";
  const s=record?"(stored "+term(record.payload.token)+")":"AccountIdentity.Slot.absent";
  if (local) {
    const bytes=await fs.readFile(filename,"utf8");
    // The local success theorem quantifies over every prior payload. Only
    // presence and kind of the overwritten record matter in these checks.
    assert.ok(priorKind===undefined || priorKind==="grant");
    const prior=priorKind===undefined?"none":"(some (.grant .null))";
    const plan="(withLocalStore "+x+" "+t+" "+prior+" "+L(path.dirname(filename))+" "+L(filename)+
      " ⟨true,some "+JSON.stringify(bytes)+",true,true⟩ host)";
    proof.observe("settlement (finish "+plan+" "+t+")",notices[0][1]);
  }
  const view="(publicView "+x+" "+t+" "+p+" "+s+")";
  proof.observe("evidence (writing "+x+" "+t+")",writes[0]??[]);
  assert.ok(writes.length<=1);
  proof.observe(view+".phases.toArray",views.map(v=>v.phase));
  proof.observe("#["+view+".settled.1,"+view+".settled.2]",notices[0]);
  proof.observe(view+".response.1",callback.status);
  proof.observe(view+'.response.2.getD ""',callback.headers.location??"");
  proof.observe(view+".headers",Object.entries(callback.headers).flat());
  proof.observe(view+".body",callback.body);
  proof.observe(view+'.stateText.getD ""',JSON.stringify(actual));
  return {views,notices,callback,diag,actual};
}
async function capabilityChecks() {
  const sessions=[],done=[],opened=[],watchers=new Set(),records=[];
  const service=Object.assign(new Authorization(),{flows:new Map(),running:new Map(),ctx:{
    logger:{debug(){}},on(_n,fn){watchers.add(fn);return ()=>watchers.delete(fn);},
    events:{dispatch:()=>[]},credentials:{
      async modifyRecord(key,fn){records.push(await fn());for(const h of watchers)h(key);},
      async describeRecord(){return {configured:records.length>0};},
    },
  }});
  service.flows.set(KEY,{key:KEY,methods:[{id:"browser"}],run(s){
    const index=sessions.push(s)-1;
    opened[index].resolve();
    return done[index].promise;
  }});
  async function open(){
    const ix=sessions.length;
    opened.push(Promise.withResolvers());done.push(Promise.withResolvers());
    const task=service.begin({key:KEY,interaction:{}});
    await opened[ix].promise;
    return {task,ix};
  }
  async function submit(ix){
    const session=sessions[ix];
    const current=sessions.findIndex(s=>s.signal===service.running.get(KEY)?.controller.signal);
    const gate="(⟨"+session.signal.aborted+","+(current<0?"none":"some "+current)+","+ix+"⟩ : Gate)";
    const before=records.length;
    try {await session.commit({kind:"grant",payload:{token:"offline-"+ix}});} catch {}
    proof.observe(gate+".canWrite",records.length===before+1);
  }
  const first=await open();
  await submit(0);done[0].resolve();assert.equal((await first.task).status,"authorized");
  await submit(0);
  const second=await open();
  await submit(0);service.cancel(KEY);assert.equal((await second.task).status,"cancelled");
  await submit(1);done[1].resolve();
  const third=await open();
  await submit(1);await submit(2);service.cancel(KEY);
  assert.equal(sessions[2].signal.aborted,false);
  done[2].resolve();assert.equal((await third.task).status,"authorized");
}
async function main() {
  effects={diag:[]};
  await transport.redirectChecks(platformPeer);
  await require("./signin-device-compare.cjs")({out,Account,DEVICE,uuid,origin,openPage,setEffects:value=>{effects=value;}});
  await capabilityChecks();
  for(const s of [""," ","!","~","\u007f","A\n","α","a b","a~A"])
    proof.observe("tokenOK "+term(s),protocol.exchange.safeParse({token:s,authorized_url:origin}).success);
  const modes=["ok","write-fails","silent","other-update","removed","describe-fails","typed-describe","cancel-before","cancel-during-write",
    "expired","foreign-page","bad-page","invalid-profile"];
  for(const web of [true,false]) {
    for(const mode of modes) {
      assert.deepEqual(await scenario("fixture-first",mode,web),await scenario("different~2",mode,web));
    }
    assert.deepEqual(await scenario("invalid first","ok",web),await scenario("invalid later","ok",web));
  }
  const dir=await fs.mkdtemp(path.join(os.tmpdir(),"signin-grant-"));
  try {
    const left=path.join(dir,"first.yaml"), right=path.join(dir,"second.yaml");
    for(const filename of [left,right]) await fs.writeFile(filename,"version: 1\n",{mode:0o600});
    for(const prefix of ["first-login","repeat-login"]) {
      const visibleASCII=Array.from({length:94},(_,i)=>String.fromCharCode(i+33)).join("");
      const a=await scenario("#"+prefix+"-private-A"+visibleASCII,"ok",true,left);
      const b=prefix==="first-login"?'"first-login-private-B':prefix+"-private-B";
      assert.deepEqual(a,await scenario(b,"ok",true,right));
    }
  } finally {await fs.rm(dir,{recursive:true,force:true});}
  console.log("Cold sign-in grant use:",accountUse.write(),"observations");
  console.log("Sign-in transport:",transport.write(),"observations including 15 offline Node Fetch redirect checks");
  console.log("Sign-in exchange:",4*(modes.length+1)+4,"runs,",proof.write(),"observations");
}
function stalled(){console.error("Sign-in exchange fixture stalled");process.exitCode=1;}
process.once("beforeExit",stalled);
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>process.off("beforeExit",stalled));
