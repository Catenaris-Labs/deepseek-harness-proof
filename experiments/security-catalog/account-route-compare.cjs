// Execute the pinned account provider and its Platform HTTP boundary. The fetch
// fixture captures requests and supplies offline Responses; no credentials or
// signals leave this process.
const assert=require("node:assert/strict");
const path=require("node:path");
const {createRequire}=require("node:module");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {oracle,literal:L}=require("./oracle.cjs");
const fromDsh=createRequire(path.resolve(dsh,"packages/account/deepseek-account/package.json"));
const zod=process.env.DSH_ZOD_ROOT||"zod";
assert.equal(fromDsh(path.join(zod,"package.json")).version,"4.6.6");
const z=fromDsh(zod).z;
const pkg="account/deepseek-account/src/";
const pick=(mod,ids,env)=>load(declarations(file(pkg+mod+".ts"),ids),"({"+ids.join(",")+"})",env);
const keys=["profile","balance","list","content","event","logout"];
const platform="https://platform.deepseek.com", fixtureId="卡 1/a?b", event="click";
const opts=x=>x==null?"none":"(some "+x+")";
const strings=xs=>"["+xs.map(L).join(",")+"]";
const defs=["open AccountRoute","set_option maxRecDepth 5000",
  'private def args : Arguments := ⟨'+[fixtureId,encodeURIComponent(fixtureId),event].map(L).join(",")+"⟩",
  'private def requestView (r : Request) := #[r.route.target,r.route.verb,r.credential.1,r.credential.2,r.route.redirect] ++ (r.route.body.map (fun p => #[p.1,p.2])).getD #[]',
  'private def resultView (v : Option Outcome) := match v with | none => #[] | some (.ok x) => #["ok",x] | some (.reject c _) => #["reject",c]',
  'private def logView (v : Option LogEntry) := match v with | none => #[] | some x => #[x.label,x.path,(x.status.map toString).getD "",x.errorCode,(x.aborted.map toString).getD "",x.stage.getD "",(x.code.map toString).getD "",(x.bizCode.map toString).getD ""] ++ ((x.issues.getD []).map (fun (p : List String × String) => (String.intercalate "/" p.1) ++ ":" ++ p.2)).toArray'
];
const audit=oracle(out,"AccountRouteObservations","AccountRoute",defs);
function compileFixture(fetch,logger,delay) {
  const classes=["PlatformAuthError","AccountUnauthorizedError"];
  const classText=classes.map(id=>file(pkg+"protocol.ts").statements.find(n=>n.name?.text===id).getText()).join("\n");
  const errors=load(classText,"({"+classes.join(",")+"})");

  const protocol=pick("protocol",["ACCOUNT_TOKEN_HEADER","envelope",
    "platformOrigin","platformHeaders","accountHeaders","requestAccount","requestNotifications","requestNotificationContent",
    "requestNotificationEvent","logoutAccount","callerCancelled","platformRequest"],{z,fetch,console:logger,...errors});
  Object.assign(protocol,errors);
  const details=pick("details",["queries","user","decimal","wallet","summary","projectProfile","accountPayload","readAccountDetail"],
    {z,...protocol,console:logger});
  const notices=pick("notifications",["action","notification","list","parse","project","readNotifications","readNotificationContent","sendNotificationEvent"],
    {z,...protocol,console:logger});
  const metadata=pick("client-metadata",["desktopClientHeaders","platformWireLocale","platformClientHeaders"]);
  const {revokeAccount}=pick("logout",["revokeAccount"],{...protocol,setTimeout:delay});
  const {grant}=pick("index",["grant"],{z});
  const cls=methods(file(pkg+"index.ts"),["readCurrentGrant","getProfile","getBalance","getDetail","detailHeaders","cacheProfile",
    "getNotifications","getNotificationContent","reportNotificationEvent","signOut","revoke"],
    {...protocol,...details,...notices,...metadata,revokeAccount,grant,KEY:"test-key",Remote:()=>{}});
  return {protocol,cls};
}
// Each scenario gets a new provider; the transpiled source uses the current offline effects.
let effects;
const implementation=compileFixture((...a)=>effects.fetch(...a),{error:(...a)=>effects.logger.error(...a)},(...a)=>effects.delay(...a));
function fixture(fetch,logger,delay){
  effects={fetch,logger,delay};
  return {protocol:implementation.protocol,provider:new implementation.cls()};
}
const notice={id:fixtureId,created_at:"2025-01-01T00:00:00Z",display_until:null,title:"fixture",body:"message",actions:[]};
const values=[{id:"u",email:"u@example.invalid"}, {normal_wallets:[],bonus_wallets:[]},
  {next_poll_after:10,notifications:[]},notice,{acked:true},{}];
const invoke={profile:"getProfile",balance:"getBalance",list:"getNotifications",content:"getNotificationContent",event:"reportNotificationEvent",logout:"signOut"};
const client={version:"1",locale:"en-US",timezoneOffsetSeconds:0};
const http=(body)=>new Response(JSON.stringify({code:0,data:{biz_code:0,biz_data:body}}));
function wire(url,init){
  const headers=new Headers(init.headers),body=init.body?JSON.parse(init.body):null;
  if(body)assert.deepEqual(Object.keys(body),["notification_id","type"]);
  const extra=body?[body.notification_id,body.type]:[];
  return [url,init.method,"x-dsh-auth-token",headers.get("x-dsh-auth-token"),init.redirect,...extra];
}
async function operation(op,bad,token) {
  const requests=[],actions=[],clocks=[],headerRows=[];
  const {provider:p,protocol}=fixture(async(url,init)=>{
    actions.push("send");requests.push(wire(url,init));headerRows.push(Object.entries(init.headers).map(([k,v])=>k+"="+v));
    if(bad==="delayCancelled" || (bad==="retry"&&requests.length<6))return new Response(null,{status:503});
    return http(values[keys.indexOf(op)]);
  },{error(){}},async duration=>{
    clocks.push(duration);
    if(bad==="delayCancelled")throw Error("offline delay cancelled");
    if(bad==="retry")backing={kind:"grant",payload:{version:1,issuer:platform,token:"new-login"}};
  });
  const stored={kind:bad==="kind"?"secret":"grant",payload:{issuer:bad==="issuer"?"https://issuer.invalid":platform,
    token:bad==="invalid"?"":token,version:bad==="version"?2:1}};
  let backing=stored;
  const life=new AbortController();
  if(bad==="aborted")life.abort();
  Object.assign(p,{origin:platform,harnessOrigin:"https://harness.deepseek.com",detailsLifetime:life,revocations:new Set(),
    logoutLifetime:new AbortController(),closed:bad==="closed",requestTimeout:30000,balanceTimeout:30000,
    accountRequestHeaders:{},requestHeaders:{},platform:null,logoutPolicy:{maxRetries:5,delayMs:1,requestTimeoutMs:30000},
    ctx:{credentials:{readRecord:async()=>bad==="absent"?undefined:backing,deleteRecord:async()=>{
      if(bad==="deleteFailed")throw new Error("offline deletion failed");
      actions.push("delete");backing=undefined;
      if(bad==="closedAfterDelete")p.closed=true;
    }}},
    publishSignedOut(){},changed(){},getState(){return {};}});
  if(bad==="initial")p.attempt={initialProfile:{token,value:{status:"ready",value:{id:"u"}}}};
  const args=op==="content"?[fixtureId,client]:op==="event"?[fixtureId,event,client]:[client];
  try{
    const first=p[invoke[op]](...args);
    if(bad==="join")await Promise.all([first,p.signOut(client)]);else await first;
  }catch(e){assert.ok(e instanceof protocol.PlatformAuthError || (bad==="deleteFailed"&&e.message==="offline deletion failed"),e.stack);}
  await Promise.all(p.revocations);
  const record=bad==="absent"?"none":"(some ⟨"+[L(stored.kind),bad!=="invalid"&&bad!=="version","⟨"+L(stored.payload.issuer)+","+L(stored.payload.token)+"⟩"].join(",")+"⟩)";
  const ready=!["closed","aborted","initial","deleteFailed","closedAfterDelete"].includes(bad);
  const expected="((send ."+op+" args "+record+" "+ready+").map requestView).toList.toArray";
  audit.observe(expected,requests.slice(0,1));
  const fields="(⟨"+[L(stored.kind),"some "+stored.payload.version,"some "+L(stored.payload.token),"some "+L(stored.payload.issuer)].join(",")+"⟩ : Fields)";
  if(bad!=="absent")audit.observe("((send ."+op+" args (stored "+fields+") "+ready+").map requestView).toList.toArray",requests.slice(0,1));
  audit.observe('((send .'+op+' args '+record+' '+ready+').map (fun r => ((headers ⟨"1","en_US","0"⟩ r).map (fun p => p.1 ++ "=" ++ p.2)).toArray)).toList.toArray',headerRows.slice(0,1));
  if(op==="logout"&&["deleteFailed","closedAfterDelete"].includes(bad))
    audit.observe("((logoutTrace "+record+" "+(bad!=="deleteFailed")+" "+!p.closed+" [⟨true,true⟩]).map requestView).toArray",requests);
  if(op==="logout"&&requests.length){
    assert.deepEqual(actions,["delete",...requests.map(()=>"send")]);
    const schedule=bad==="delayCancelled"?"⟨true,false⟩,⟨false,false⟩":Array.from({length:8},(_,i)=>"⟨true,"+(bad!=="retry"||i>=5)+"⟩").join(",");
    audit.observe('((revocations ⟨'+L(platform)+","+L(token)+"⟩ (Pure.acLimit.toNat+1) ["+schedule+"]).map requestView).toArray",requests);
    audit.observe("((logoutTrace "+record+" true true ["+schedule+"]).map requestView).toArray",requests);
    assert.deepEqual(clocks,bad==="retry"?[1,2,4,8,16]:bad==="delayCancelled"?[1]:[]);
  }
}
function logRow(entry){
  if(!entry)return [];
  const [label,x]=entry;
  return [label.replace("[deepseek-account] ",""),x.path,String(x.status??""),x.errorCode,
    String(x.aborted??""),x.stage??"",String(x.code??""),String(x.bizCode??""),
    ...(x.issues??[]).map(i=>i.path.join("/")+":"+i.code)];
}
async function protocolCase(kind,token,cancel) {
  const raw=kind==="malformed"?"{":kind==="expired"?'{"code":40003}':kind==="schema"?'{"code":1}':
    kind==="missingData"?'{"code":0,"data":{"biz_code":3}}':kind==="business"?'{"code":0,"data":{"biz_code":3,"biz_data":null}}':'{"code":0,"data":{"biz_code":0,"biz_data":"public"}}';
  let chunks=[raw];
  if(kind==="large")chunks=["x".repeat(65535),"xx"];
  if(kind==="boundary")chunks=[raw," ".repeat(65536-Buffer.byteLength(raw))];
  const status=kind==="unauthorized"?401:kind==="status"?503:200;
  const logs=[],control=new AbortController();
  if(cancel)control.abort(cancel==="timeout"?new DOMException("timeout","TimeoutError"):new Error("caller"));
  const f=fixture(async()=>{
    if(kind==="transport")throw Error("unavailable");
    if(kind==="readError")return new Response(new ReadableStream({start(c){c.error(Error("fixture stream"));}}));
    return new Response(kind==="empty"?null:new ReadableStream({start(c){for(const x of chunks)c.enqueue(Buffer.from(x));c.close();}}),{status});
  },{error(...entry){logs.push(entry);}},async()=>{});
  let actual;
  try{actual=["ok",await f.protocol.requestNotificationContent("https://harness.deepseek.com",token,fixtureId,control.signal,{})];}
  catch(e){actual=["reject",e.code];}
  const issues=z.object({code:z.literal(0),data:z.object({biz_code:z.number().int(),biz_data:z.unknown()})}).safeParse(kind==="missingData"?{code:0,data:{biz_code:3}}:{code:1}).error.issues;
  const payload=kind==="expired"?".accountExpired":kind==="business"?".businessError":(kind==="schema"||kind==="missingData")?".schema ["+
    issues.map(i=>"("+strings(i.path)+","+L(i.code)+")").join(",")+"]":kind==="malformed"?".malformedJson":'.success "public"';
  const reads=kind==="readError"?[".failed"]:[...chunks.map(c=>".chunk "+Buffer.byteLength(c)),".done ("+payload+")"];
  const numeric=kind==="schema"?[1,null]:kind==="expired"?[40003,null]:(kind==="business"||kind==="missingData")?[0,3]:[0,0];
  const reply="(⟨"+[opts(kind==="transport"?null:String(status)),kind!=="empty","["+reads.join(",")+"]",!!cancel,cancel==="timeout",
    ...numeric.map(n=>opts(n==null?null:String(n)))].join(",")+"⟩ : Reply)";
  audit.observe("resultView (outcome "+reply+")",actual);
  assert.ok(logs.length<=1);
  audit.observe("logView (fullLog .content "+reply+")",logRow(logs[0]));
  return logs;
}
(async()=>{
  for(const op of keys)for(const bad of ["ok","issuer","absent","kind","invalid","version","closed",
    ...(op==="logout"?["retry","deleteFailed","closedAfterDelete","delayCancelled","join"]:["aborted"]),...(op==="profile"?["initial"]:[])])
    for(const token of ["fixture-alpha","fixture-beta"])await operation(op,bad,token);
  for(const kind of ["success","transport","unauthorized","status","empty","readError","large","boundary","malformed","expired","schema","missingData","business"])
    for(const cancel of ["","caller","timeout"]){
      const a=await protocolCase(kind,"fixture-alpha",cancel),b=await protocolCase(kind,"fixture-beta",cancel);
      assert.deepEqual(a,b);
    }
  console.log("Recorded "+audit.write()+" account credential destination and diagnostic observations.");
})().catch(e=>{console.error(e);process.exitCode=1;});
