// Use the original Host methods, grant/device validators and credential key
// constructors. Supply a deterministic store, OS readings, and abort timings.
const assert = require("node:assert/strict");
const {createRequire} = require("node:module");
const path = require("node:path");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const {oracle,literal:L} = require("./oracle.cjs");
const fromDsh = createRequire(path.resolve(dsh,"packages/account/deepseek-account/package.json"));
const zod = process.env.DSH_ZOD_ROOT || "zod";
assert.equal(fromDsh(path.join(zod,"package.json")).version,"4.6.6");
const {z} = fromDsh(zod);
const source = file("account/deepseek-account/src/index.ts");
const protocol = file("account/deepseek-account/src/protocol.ts");
const error = protocol.statements.find(n => n.name?.text === "PlatformAuthError");
const PlatformAuthError = load(error.getText(),"PlatformAuthError");
const keySource = file("credentials/credentials/src/index.ts");
const {credentialKey} = load(declarations(keySource,["KEY_SEGMENT_PATTERN","credentialKey"]), "({credentialKey})",{brandString:s=>s});
const names = ["KEY","DEVICE","grant","device","deviceOsVersion"];
const bindings = load(declarations(source,names),"({"+names.join(",")+"})",
  {credentialKey,z,platform:()=>"fixture-os",release:()=>"1"});
const Provider = methods(source,["getPlatformSession","readCurrentGrant","getDeviceIdentity","cacheProfile","invalidateDetails"],
  {...bindings,PlatformAuthError});
const origin = "https://platform.deepseek.com", uuid = "9a860adc-13d1-472d-8ebc-ed28367b47b8";
const defs = ["open AccountIdentity AccountRoute",
  'private def sessionRow (s : Option Snapshot) := match s with | none => #[] | some v => #["origin="++v.origin,"token="++v.token,"userId="++v.userId.getD "<null>","requestHeaders="++toString v.requestHeaders.length]',
  'private def identityRow (v : Identity) := (v.deviceId.map (fun x => "deviceId="++x)).toList.toArray ++ (v.userId.map (fun x => "userId="++x)).toList.toArray ++ #["osVersion="++v.osVersion]'];
const audit = oracle(out,"AccountIdentityObservations","AccountIdentity",defs);
const opt = value => value == null ? "none" : "(some "+L(value)+")";
async function sample({token="alpha",record="ok",device="valid",cache="same",stage="open"}) {
  const account = {kind:record==="kind"?"secret":"grant",payload:{
    issuer:record==="issuer"?"https://issuer.invalid":record==="invalid-url"?"not a URL":origin,
    version:record==="version"?2:1,token:record==="empty"?"":record==="type"?4:token}};
  const reads = [];
  const p = new Provider();
  const cacheKey = cache==="other"?"previous-token":token;
  const cacheId = cache==="empty-id"?"":cache==="null-id"?null:"user-one";
  const deviceRecord = device==="absent"?undefined:{
    kind:device==="kind"?"secret":"grant",payload:{id:device==="malformed"?"bad":uuid,token:"extra-device-field"}};
  Object.assign(p,{detailsLifetime:new AbortController(),closed:stage==="closed",origin,accountRequestHeaders:{},embeddedPageDist:"",
    changed(){},ctx:{credentials:{async readRecord(key){
      reads.push(key);
      if(key===bindings.DEVICE){
        if(device==="delayedFailure")await new Promise(resolve=>setImmediate(resolve));
        if(device==="failure"||device==="delayedFailure")throw new Error("device-error");
        return deviceRecord;
      }
      assert.equal(key,bindings.KEY);
      if(stage==="during")p.detailsLifetime.abort();
      if(record==="failed")throw new Error("read-error");
      return record==="absent"?undefined:account;
    }}}});
  if(cache!=="absent")p.cacheProfile(cacheKey,{status:"ready",value:{id:cacheId}});
  if(stage==="after"){
    p.readCurrentGrant=async function(controller){
      const stored=await Provider.prototype.readCurrentGrant.call(this,controller);
      controller.abort();
      return stored;
    };
  }
  if(stage==="before")p.detailsLifetime.abort();
  const isAborted=["before","during"].includes(stage);
  const timing="(⟨"+[stage==="closed",isAborted,isAborted||stage==="after"].join(",")+"⟩ : Timing)";
  const f=account.payload;
  const issuer=z.url().safeParse(f.issuer);
  const fields="⟨"+[L(account.kind),opt(f.version),opt(typeof f.token==="string"?f.token:null),
    opt(issuer.success?issuer.data:null)].join(",")+"⟩";
  const slot=record==="failed"?".failed":record==="absent"?".absent":"(.entry "+fields+")";
  const cached=cache==="absent"?"none":"(some ("+L(cacheKey)+","+L(cacheId??"")+"))";
  const term="snapshot "+timing+" "+slot+" "+cached;
  let host,status;
  try {host=await p.getPlatformSession();status=host===null?"null":"grant";}
  catch(e){assert.ok(e instanceof PlatformAuthError||e.message==="read-error");status=e.code??e.message;}
  audit.observe("sessionStatus "+timing+" "+slot,status);
  const hostRows=Object.entries(host??{}).map(([k,v])=>{
    if(k==="requestHeaders"){assert.deepEqual(v,{});return k+"="+Object.keys(v).length;}
    return k+"="+(v??"<null>");
  });
  audit.observe("sessionRow ("+term+")",hostRows);
  reads.length=0;
  // Reset the boundary between calls so 'after' means after each grant read.
  p.detailsLifetime=new AbortController();
  if(stage==="before")p.detailsLifetime.abort();
  let identity,identityError;
  try {identity=await p.getDeviceIdentity();}
  catch(e){identityError=e.code??e.message;}
  audit.observe("(identityKeys "+timing+").toArray",reads);
  audit.observe("identityError (sessionStatus "+timing+" "+slot+") "+
    (device==="failure"||device==="delayedFailure")+" "+(device==="failure"),identityError??"");
  const decoded=bindings.device.safeParse(deviceRecord?.payload);
  const id=decoded.success?decoded.data.id:null;
  const failed=device==="failure"||device==="delayedFailure";
  const read=failed?".failed":"(.returned "+L(deviceRecord?.kind??"")+" "+opt(id)+")";
  const rows=identity===undefined?[]:Object.entries(identity).map(([k,v])=>k+"="+v);
  const result="getIdentity "+timing+" "+slot+" "+cached+" "+read+" "+(device==="failure")+' "fixture-os 1"';
  audit.observe('match '+result+' with | .error e => #["error",e] | .ok v => #["ok"] ++ identityRow v',
    identity===undefined?["error",identityError]:["ok",...rows]);
}
async function histories() {
  const ready=(key,id)=>["ready",key,id];
  const failed=(key)=>["failed",key,""];
  const clear="invalidate";
  const sets=[[],[ready("alpha","first"),failed("beta")],
    [ready("alpha","first"),clear,failed("alpha"),ready("beta","second")],
    [ready("beta","same"),ready("alpha","same"),ready("alpha",""),clear],
    [clear,ready("alpha","first"),ready("alpha","next"),ready("beta","last"),failed("alpha")]];
  for(const steps of sets){
    const p=Object.assign(new Provider(),{detailsLifetime:new AbortController(),origin,changed(){},
      accountRequestHeaders:{},embeddedPageDist:"",ctx:{credentials:{readRecord:async key=>
        key===bindings.DEVICE?undefined:{kind:"grant",payload:{issuer:origin,token:"alpha",version:1}}}}});
    const events=[];
    async function inspect(){
      const hist="(history ["+events.join(",")+"])";
      const term='snapshot ⟨false,false,false⟩ (.entry ⟨"grant",some 1,some "alpha",some '+L(origin)+'⟩) '+hist;
      const actual=await p.getDeviceIdentity();
      audit.observe("identityRow (identity none ("+term+') "fixture-os 1")',
        Object.entries(actual).map(([key,value])=>key+"="+value));
      const cache=p.lastProfile;
      audit.observe("("+hist+".map (fun (key,id) => #[key,id])).toList.toArray",
        cache?[[cache.token,cache.profile.value.id||""]]:[]);
    }
    await inspect();
    for(const step of steps){
      if(step===clear){
        const old=p.detailsLifetime;
        p.invalidateDetails();
        assert.ok(old.signal.aborted && old!==p.detailsLifetime && !p.detailsLifetime.signal.aborted);
        events.unshift(".invalidate");
      }else{
        const [status,key,id]=step;
        p.cacheProfile(key,status==="ready"?{status,value:{id}}:{status});
        events.unshift("(.profile "+[status,key,id].map(L).join(" ")+")");
      }
      await inspect();
    }
  }
}

function checkBundleGuards(){
  const fs=require("node:fs");
  const lookup=createRequire(path.resolve(dsh,"packages/boot/config-editor/package.json"));
  const yamlPath=process.env.DSH_YAML_ROOT||"yaml";
  assert.equal(lookup(path.join(yamlPath,"package.json")).version,"2.9.0");
  const yaml=lookup(yamlPath);
  const bundle=fs.readFileSync(path.join(dsh,"packages/bundle/web-app/cordis.patch.yml"),"utf8");
  const doc=yaml.parseDocument(bundle,{customTags:[{tag:"tag:yaml.org,2002:js",resolve:s=>s}]});
  assert.deepEqual(doc.errors,[]);
  const rows=doc.toJS().flatMap(item=>item.insert??[]);
  for(const [row,term] of [["product-analytics","aiSkipAnalytics"],["desktop-product-telemetry","aiSkipExporter"]]){
    const matches=rows.filter(item=>item.id===row);
    assert.equal(matches.length,1);
    const expr=matches[0].disabled;
    assert.equal(expr,"ctx.get('profileContext')?.name !== 'desktop'");
    const disabled=Function("ctx","return ("+expr+");");
    for(const profile of [undefined,"web","desktop","headless","Desktop",""]){
      const ctx={get:key=>{assert.equal(key,"profileContext");return profile===undefined?undefined:{name:profile};}};
      audit.observe(term+" "+L(profile??""),disabled(ctx));
    }
  }
}

(async()=>{
  checkBundleGuards();
  await histories();
  for(const record of ["ok","failed","absent","kind","version","issuer","invalid-url","empty","type"])
    for(const stage of ["open","closed","before","during","after"])await sample({record,stage});
  for(const device of ["failure","delayedFailure"])
    for(const record of ["ok","absent","failed","issuer","empty"])await sample({record,device});
  for(const token of ["alpha","beta"])
    for(const cache of ["same","other","absent","empty-id","null-id"])
      for(const device of ["valid","kind","absent","malformed"])await sample({token,cache,device});
  console.log("Recorded "+audit.write()+" Host account session and device identity observations.");
})().catch(e=>{console.error(e);process.exitCode=1;});
