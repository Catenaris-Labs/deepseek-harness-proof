// Exercise the pinned provider and credential store against a real temporary
// auth.json and proper-lockfile. No external service or account is used.
const fs = require("node:fs"), path = require("node:path"), os = require("node:os");
const {AsyncLocalStorage} = require("node:async_hooks");
const assert = require("node:assert/strict");
const [compiler,pi,out] = process.argv.slice(2);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,pi);
const {ts,only,parse} = require("../lemmascript-catalog/source.cjs")(compiler);
const {oracle,literal:L} = require("./oracle.cjs");
const checks=oracle(out,"PiRotationObservations","PiRotation",[
  "open PiRotation PiOAuth PiGrant",
  'def endClass : Ended → String | .failed => "failed" | .noOAuth => "none" | .short => "short" | .obtained _ => "obtained"',
  'def arr (o : Option String) := o.toList.toArray',
  'def formRow (o : Option Outbound) := (o.map (fun x => x.form)).getD #[]',
  'def row (g : Stored) := #[g.clientId.getD "",g.refresh,g.access,toString g.expires.toBits.toNat] ++ g.scopes.toArray',
]);
const session=new AsyncLocalStorage(), context=()=>session.getStore();
const classes=(t,n)=>only(t,v=>ts.isClassDeclaration(v)&&v.name?.text===n);
function selected(t, cls, names, env) {
  const type=classes(t,cls);
  const code=names.map(name=>only(type,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name&&n.body).getText()).join("\n");
  return load("class Actual {"+code+"}","Actual",env);
}
const functions=(t,names,env={})=>load(declarations(t,names),"({"+names.join(",")+"})",env);
const wrapClass=(t,n,env={})=>load(classes(t,n).getText(),n,env);
const aiAbort=functions(file("ai/src/utils/abort.ts"),["operationSignal","abortReason","raceWithAbortSignal"]);
const cliAbort=functions(file("coding-agent/src/utils/abort.ts"),["abortReason","raceWithAbortSignal"]);
const er=file("ai/src/utils/models-error.ts");
const errFormat=functions(file("ai/src/utils/diagnostics.ts"),["formatThrownValue"]);
const ModelsError=wrapClass(er,"ModelsError",functions(er,["withCauseDetail"],errFormat));
const lockRoot=require("./pi-lock-dependency.cjs")(pi);
const lock=require(lockRoot);
const observedLock={lock:async(f,opts)=>{
  const ctx=context();
  if(ctx.modifying)ctx.compromised=opts.onCompromised;
  try{return await lock.lock(f,opts);}
  catch(e){if(e.code==="ELOCKED" && ctx.modifying)ctx.contended?.resolve();throw e;}
}};
const auth=file("coding-agent/src/core/auth-storage.ts"), resolver=file("ai/src/auth/resolve.ts"), models=file("ai/src/models.ts");
const token=file("ai/src/auth/oauth/openai-chatgpt.ts");
const scope="chatgpt.tokens.use.direct";
const granted=sec=>({access_token:"rotated-access",refresh_token:"rotated-refresh",scope,expires_in:sec});
const clock=1700000000000;
const old={type:"oauth",clientId:"issued",access:"old-access",refresh:"old-refresh",scopes:[scope],expires:clock};
const initial=()=>({...old});
const deferred=()=>{let resolve;const promise=new Promise(r=>{resolve=r;});return {promise,resolve};};
const options=functions(auth,["AUTH_FILE_WRITE_OPTIONS","MAX_EPERM_RETRIES","getRetryableLockErrorCode"]);
const rev=functions(file("coding-agent/src/utils/paths.ts"),["getFileRevision"],{statSync:fs.statSync});
const text=functions(file("coding-agent/src/utils/text.ts"),["splitBom","stripBom"]);
const FileBackend=selected(auth,"FileAuthStorageBackend",["acquireLockAsync","withLockAsync","ensureParentDir","ensureFileExists"],{
  ...options,lockfile:observedLock,existsSync:fs.existsSync,dirname:path.dirname,mkdirSync:fs.mkdirSync,
  sleep:require("node:timers/promises").setTimeout,
  readFileSync:(...args)=>fs.readFileSync(...args),
  writeFileSync:(f,v,opts)=>{
    const ctx=context();
    const value=JSON.parse(v);
    assert.equal(opts.mode,0o600);assert.deepEqual(value.other,{type:"api_key",key:"stable"});
    ctx.writes.push(value.openai);
    if(ctx.writeFails)throw Error("fixture write failure");
    fs.writeFileSync(f,v,opts);
  },
});
const Store=selected(auth,"AuthStorage",["list","read","readLatestData","reloadFromStorageAsync","parseStorageData",
  "updateReadState","modify"],{...text,...rev,...cliAbort,resolveConfigValue:x=>x});
const RuntimeCred=wrapClass(file("coding-agent/src/core/runtime-credentials.ts"),"RuntimeCredentials");
const timeoutSignal={timeout(ms){context().timeout=ms;return AbortSignal.timeout(ms);}};
const resolution=functions(resolver,["DEFAULT_OAUTH_MINIMUM_VALIDITY_MS","DEFAULT_OAUTH_REFRESH_TIMEOUT_MS",
  "refreshStoredOAuthCredential","resolveStoredOAuth","resolveProviderAuth","resolveProviderAuthWithSignal",
  "readCredential","resolveApiKey","overlayEnvAuthContext"],{...aiAbort,ModelsError,AbortSignal:timeoutSignal,Date:{now:()=>clock}});
const tokenAPI=functions(token,["TOKEN_URL","RESOURCE","DIRECT_TOKEN_SCOPE","EXPIRY_MARGIN_MS","requestToken","requireTokenString",
  "credentialFromTokenResponse","refreshAccessToken"],{Date:{now:()=>clock},fetch:async(url,options)=>{
    const ctx=context();
    assert.equal(url,"https://auth.openai.com/api/accounts/oauth/token");
    assert.notEqual(options.signal,ctx.controller.signal);
    ctx.forms.push([...options.body.entries()].flat());
    if(ctx.pause){ctx.pause.entered.resolve();await ctx.pause.release.promise;}
    assert.equal(options.signal.aborted,false);
    if(ctx.beforeWriteFails)ctx.compromised(Error("fixture lock check"));
    return {ok:true,json:async()=>ctx.reply};
  }});
const oauth=load(declarations(token,["openaiChatGPTOAuth"]),"openaiChatGPTOAuth",
  {loginOpenAIChatGPT:()=>{},refreshAccessToken:tokenAPI.refreshAccessToken});
const Client=selected(models,"ModelsImpl",["getAuth","resolveRefreshCredential"],{
  ...aiAbort,...resolution,Date:{now:()=>clock},ModelsError});
const bits=x=>{const b=Buffer.alloc(8);b.writeDoubleLE(x);return b.readBigUInt64LE().toString();};
const fl=x=>"(Float.ofBits "+bits(x)+")";
const opt=s=>typeof s==="string"?"(some "+L(s)+")":"none";
function stored(g){return "⟨"+opt(g.clientId)+","+L(g.refresh)+","+L(g.access)+",["+
  g.scopes.map(L).join(",")+"],"+fl(Number(g.expires))+"⟩";}
const lockTerm=g=>g?.type==="oauth"?"(some ("+stored(g)+" : Stored))":"none";
function fields(g){return "(.object ⟨none,"+opt(g.access_token)+","+opt(g.refresh_token)+","+opt(g.scope)+","+
  (typeof g.expires_in==="number"?"some "+fl(g.expires_in):"none")+"⟩)";}
function newContext(changes={}){return Object.assign({controller:new AbortController(),reply:granted(3600),
  forms:[],writes:[],reads:[],locked:[],catalog:false,abortedBefore:false,writeFails:false},changes);}
function callTerm(ctx){
  const u=ctx.catalog?".catalog":"(.auth "+(ctx.minimum===undefined?"none":"(some "+fl(ctx.minimum)+")")+")";
  return "({use := "+u+",seen := "+stored(ctx.reads[0])+",sampled := "+fl(clock)+",lockedAt := "+fl(clock)+
    ",grantedAt := "+fl(clock)+",postAt := "+fl(clock)+",response := "+fields(ctx.reply)+
    ",readOK := true,callerLiveAtCallback := "+!ctx.abortedBefore+",beforeWriteOK := "+!ctx.beforeWriteFails+",writeOK := "+!ctx.writeFails+
    ",afterWriteOK := "+!ctx.afterWriteFails+",catalogLive := true} : Call)";
}
function instance(realPath) {
  const backend=Object.assign(new FileBackend(),{authPath:realPath});
  const store=Object.assign(new Store(),{authPath:realPath,storage:backend,readState:{data:{}}});
  const update=store.updateReadState.bind(store);
  store.updateReadState=(...args)=>{
    if(context().afterWriteFails && context().writes.length)throw Error("fixture cache update failed");
    return update(...args);
  };
  const credentials=new RuntimeCred(store);
  const priorRead=credentials.read.bind(credentials), priorModify=credentials.modify.bind(credentials);
  credentials.read=async(...args)=>{
    const ctx=context();const value=await priorRead(...args);ctx.reads.push(value);
    if(ctx.afterRead)await ctx.afterRead();
    return value;
  };
  credentials.modify=(key,fn,opts)=>{
    const ctx=context();ctx.modifying=true;if(ctx.abortedBefore)ctx.controller.abort(Error("fixture cancelled"));
    return priorModify(key,async current=>{
      ctx.locked.push(current);
      return fn(current);
    },opts);
  };
  const provider={id:"openai",auth:{oauth}};
  const client=Object.assign(new Client(),{providers:new Map([[provider.id,provider]]),credentials,authContext:{}});
  const run=ctx=>session.run(ctx,async()=>{
    const sig=ctx.controller.signal;
    try{
      if(ctx.catalog){
        const seen=await credentials.read("openai",{signal:sig});
        const g=await client.resolveRefreshCredential(provider,seen,sig);
        ctx.got=g?.access;
      }else{
        const v=await client.getAuth("openai",{signal:sig,minOAuthValidityMs:ctx.minimum});
        ctx.got=v?.auth.apiKey;
        if(v)assert.equal(v.source,"OAuth");
      }
    }catch(e){ctx.error=e;}
  });
  return {run,credentials,client};
}
function match(ctx,state) {
  if(!ctx.reads.length)throw ctx.error ?? Error("missing first read");
  const c=callTerm(ctx),held=ctx.locked.length?ctx.locked[0]:state;
  const key=lockTerm(held);
  checks.observe("formRow (form "+c+" "+key+")",ctx.forms.flat());
  assert.ok(ctx.forms.length<=1);
  if(ctx.timeout!==undefined)checks.observe("prTimeout",ctx.timeout);
  const aborted=ctx.controller.signal.aborted;
  checks.observe("arr (access "+aborted+" "+c+" "+key+")",ctx.got===undefined?[]:[ctx.got]);
  if(!aborted){
    const outcome=ctx.error ? (ctx.error.message.includes("expires too soon")?"short":"failed") :
      (ctx.got===undefined?"none":"obtained");
    checks.observe("endClass (result "+c+" "+key+")",outcome);
  }
  checks.observe("(writeArg "+c+" "+key+").isSome",ctx.writes.length>0);
  if(ctx.writes.length) {
    const g=ctx.writes[0];
    checks.observe("((writeArg "+c+" "+key+").map (fun g => row (persisted g))).getD #[]",
      [g.clientId,g.refresh,g.access,bits(Number(g.expires)),...g.scopes]);
  }
  return c;
}
async function temporary(work){
  const dir=fs.mkdtempSync(path.join(os.tmpdir(),"pi-rotation-"));
  try{return await work(path.join(dir,"auth.json"));}finally{fs.rmSync(dir,{recursive:true,force:true});}
}
function save(pathname,record){fs.writeFileSync(pathname,JSON.stringify({openai:record,other:{type:"api_key",key:"stable"}}),{mode:0o600});}
async function single(seen,locked,changes){
  await temporary(async f=>{
    save(f,seen);const i=instance(f);
    const ctx=newContext({...changes,afterRead:()=>save(f,locked)});
    await i.run(ctx);await i.credentials.settled();match(ctx,locked);
    const actual=JSON.parse(fs.readFileSync(f,"utf8")).openai;
    assert.deepEqual(actual,ctx.writes.length&&!ctx.writeFails?ctx.writes[0]:locked);
  });
}
async function concurrent({cancel=false,seconds=3600,minimum,alias=false}){
  await temporary(async f=>{
    save(f,old);
    const other=alias?path.join(path.dirname(f),"alias.json"):f;
    if(alias)fs.symlinkSync(f,other);
    const a=instance(f),b=instance(other), bothRead=deferred(), released=deferred(),entered=deferred(),contended=deferred();
    const first=newContext({reply:granted(seconds),afterRead:()=>bothRead.promise,pause:{entered,release:released}});
    const second=newContext({minimum,contended,afterRead:async()=>{bothRead.resolve();await entered.promise;}});
    const one=a.run(first),two=b.run(second);
    await contended.promise;
    if(cancel){first.controller.abort(Error("stopped waiting"));await one;assert.equal(first.writes.length,0);}
    released.resolve();
    await Promise.all([one,two]);await Promise.all([a.credentials.settled(),b.credentials.settled()]);
    assert.deepEqual(first.reads,[old]);assert.deepEqual(second.reads,[old]);
    const c=match(first,old);
    const d=match(second,first.writes[0]);assert.deepEqual(second.locked,[first.writes[0]]);
    checks.observe("((requests "+lockTerm(old)+" [⟨"+c+",none⟩,⟨"+d+",none⟩]).map Outbound.form).toArray",
      first.forms.concat(second.forms));
  });
}
function lockCases(){
  const tree=parse(fs.readFileSync(path.join(lockRoot,"lib","lockfile.js"),"utf8"));
  const mtimePrecision={probe:(p,io,cb)=>cb(io.probeOK?null:Error("fixture probe"),clock,"ms")};
  const {acquireLock}=functions(tree,["getLockFile","isLockStale","removeLock","acquireLock"],{
    mtimePrecision,Date:{now:()=>clock}
  });
  const err=code=>Object.assign(Error("fixture"),{code});
  const kinds=["created true","created false","existsAlready","failed"];
  for(const first of kinds)for(const again of kinds)for(const removed of [false,true]){
    for(const stat of ["disappeared","failed",clock-30001,clock-30000,clock]){
      const ops=[first,again];let count=0,result;
      const io={probeOK:false,
        mkdir(_p,cb){
          const kind=ops[count++];
          assert.ok(kind);
          this.probeOK=kind==="created true";
          cb(kind.startsWith("created")?null:err(kind==="failed"?"EIO":"EEXIST"));
        },
        rmdir:(_p,cb)=>cb(removed?null:err("EIO")),
        stat:(_p,cb)=>typeof stat==="number"?cb(null,{mtime:new Date(stat)}):
          cb(err(stat==="failed"?"EIO":"ENOENT"))
      };
      acquireLock("fixture",{fs:io,stale:30000},e=>{result=!e;});
      assert.equal(typeof result,"boolean");
      const st=typeof stat==="number"?"(.mtime "+stat+")":"."+stat;
      const kind=v=>"(."+v+")";
      const expr="claim "+clock+" "+kind(first)+" "+st+" "+removed+" "+kind(again);
      checks.observe("(let v := "+expr+"; #[v.1,v.2])",[count===2,result]);
    }
  }
}
async function withCredentialStore(record, response, action) {
  return temporary(async filename=>{
    save(filename,record);
    const i=instance(filename),ctx=newContext({reply:response});
    return session.run(ctx,async()=>{
      try { return await action(i.client,ctx,filename); }
      finally { await i.credentials.settled(); }
    });
  });
}
module.exports={withCredentialStore,initial,granted,clock,callTerm,lockTerm};
if(require.main === module){
const watchdog=setTimeout(()=>{console.error("Offline credential lock scenario did not settle");process.exit(1);},60000);
(async()=>{
  lockCases();
  for(const catalog of [false,true])for(const locked of [undefined,{type:"api_key",key:"replacement"},
    {...old,expires:clock+900000},{...old,refresh:"new-current"}, {...old,clientId:" "}])
    await single(initial(),locked,{catalog});
  for(const minimum of [undefined,0,300000,900000,NaN,Infinity])for(const secs of [3,480,3600,1e308])
    await single(initial(),old,{minimum,reply:granted(secs)});
  for(const delta of [-1,0,1,299999,300000,300001])for(const catalog of [false,true])
    await single({...old,expires:clock+delta},old,{catalog});
  await single(initial(),old,{reply:{...granted(3600),access_token:""}});
  await single(initial(),old,{writeFails:true});
  await single(initial(),old,{beforeWriteFails:true});
  await single(initial(),old,{afterWriteFails:true});
  await single(initial(),old,{abortedBefore:true});
  await single({...old,expires:null},{...old,expires:null},{});
  await concurrent({});await concurrent({cancel:true,alias:true});
  await concurrent({seconds:480});await concurrent({seconds:3600,minimum:4000000});
  console.log("Pi OAuth rotation and file-lock observations:",checks.write());
})().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>clearTimeout(watchdog));
}
