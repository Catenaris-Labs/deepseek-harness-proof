// In-process text carriers connect a real account subscription and the browser
// Remote handle. Capture the exact outbound JSON as well as its delivered value.
const assert=require("node:assert/strict");
const {EventEmitter}=require("node:events");
const path=require("node:path");
const {createRequire}=require("node:module");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {oracle,literal:L}=require("./oracle.cjs");
const tick=()=>new Promise(r=>setImmediate(r));
const zreq=createRequire(path.resolve(dsh,"packages/account/deepseek-account/package.json"));
const zod=process.env.DSH_ZOD_ROOT||"zod";
assert.equal(zreq(path.join(zod,"package.json")).version,"4.6.6");
const z=zreq(zod).z;
const src=file("account/deepseek-account/src/index.ts"),gw=file("api/gateway/src/index.ts"),
  ui=file("api/gateway/src/client/index.ts"),errSrc=file("typert/protocol/src/remote-error.ts");
const cls=(src,n)=>src.statements.find(x=>x.name?.text===n).getText();
const PlatformAuthError=load(cls(file("account/deepseek-account/src/protocol.ts"),"PlatformAuthError"),"PlatformAuthError");
const HarnessError=load(cls(file("util/error/src/index.ts"),"HarnessError"),"HarnessError");
const {RemoteError,remoteErrorOf}=load(cls(errSrc,"RemoteError")+"\n"+declarations(errSrc,["remoteErrorOf"]),
  "({RemoteError,remoteErrorOf})",{HarnessError});
const grant=load(declarations(src,["grant"]),"grant",{z});
const Account=methods(src,["getState","watchState","observeUpdates","changed","update","invalidateDetails"],
  {grant,KEY:"fixture-key",Remote:()=>{},PlatformAuthError});
const {Deque,peer}=require("./event-source-fixture.cjs")(compiler,dsh);
const helpers=["isObject","isPlainObject","remoteRequest","assertPeerLive","isIterable","cancellableStream",
  "streamAbortFailure","remoteCancelled","rpcFailure","rpcError"];
helpers.push("endpointOf","methodSignal","assertExactArguments","validateArguments","decode","originalOf",
  "validateBinding","readBinding","releaseUplink");
const TypertGatewayError=load(cls(gw,"TypertGatewayError"),"TypertGatewayError",{RemoteError});
const gatewayFns=load(declarations(gw,helpers)+"\n"+cls(gw,"GatewayInvocation"),
  "({"+helpers.join(",")+",GatewayInvocation})",{remoteErrorOf,RemoteError,TypertGatewayError,symbols:{original:Symbol()}});
const Gateway=methods(gw,["openWireStream","openStream","prepareInvocation","resolveReceiverContext","resolveDescriptor"],
  {...gatewayFns,REMOTE_EVENT_STREAM_ENDPOINT:"remoteEvents/watch",TypertGatewayError,SRC_JSON_CODEC:{mode:"src-json"}});
const browserHelpers=["endpointOf","mountActive","withdrawn","internalFailure"];
const utils=load(declarations(ui,browserHelpers),"({"+browserHelpers.join(",")+"})",{RemoteError});
const Handle=load(cls(ui,"ClientStreamHandle"),"ClientStreamHandle",utils);
const descriptors=require("./account-typert-fixture.cjs")(compiler,dsh,z);
const descriptor=descriptors.find(d=>d.namespace==="account"&&d.method==="watch");
assert.ok(descriptor && descriptor.implementation==="watchState" && descriptor.parameters.length===0);
const id="watch-1";
const origin="https://platform.deepseek.com";
const {Connection,Client,browserSocket,ClientUplinkQueue}=require("./mux-fixture.cjs")(compiler,dsh,Deque,{randomUUID:()=>id,RemoteError,remoteErrorOf});
const Browser=methods(ui,["invokeStream","openRemoteStream","prepareInvocation"],{...utils,ClientStreamHandle:Handle,ClientUplinkQueue});
const audit=oracle(out,"AccountWireObservations","AccountWire",["open AccountWire AccountWatch AccountIdentity AccountRoute Lean",
  'private def json (s : String) := (Json.parse s).toOption.getD .null',
  'private def sentText (os : List Output) := (Downlink.writes ⟨[],false⟩ (schedule os ((List.replicate os.length [.submit,.start true,.release]).flatten))).map Output.text',
  'private def raw (s : List Nat) := String.ofList (s.map Char.ofNat)',
  'private def received (id : String) (o : Output) (mounted disposed : Bool) := consumer ⟨some 1,fun k => if k == id then some 7 else none,fun _ => true,fun _ => false⟩ 1 7 disposed mounted o.value']);
const raw=s=>"(raw ["+Array.from(s,c=>c.codePointAt(0)).join(",")+"])";
const option=v=>v===undefined?"none":"(some "+raw(String(v))+")";
const list=xs=>"["+xs.join(",")+"]";
function progress(u){return "⟨"+[raw(u.phase),option(u.authorizeUrl),option(u.expiresAt),option(u.errorCode)].join(",")+"⟩";}
const sampleId='a\tب⛄"\\\n🪐';
const publicUrl=origin+'/dsh/authorize?name="quoted"&lang=中';
const variants=[
  {phase:"waiting-browser",authorizeUrl:publicUrl,expiresAt:17.25},
  {phase:"waiting-browser",authorizeUrl:publicUrl+"2",expiresAt:1e-7},
  {phase:"exchanging"},{phase:"failed",errorCode:"network"},{phase:"succeeded"}
];
function plan(token){
  return {kind:"grant",payload:{version:1,issuer:origin,token}};
}
async function scenario(token,kind,stop){
  const p=new Account(),logs=[],values=[],steps=[],orders=[],rounds=[],slots=[],exceptions=[];
  let record=plan(token),fault;
  Object.assign(p,{detailsLifetime:new AbortController(),listeners:new Set(),closed:false,origin,
    ctx:{credentials:{async readRecord(){if(fault)throw fault;return record;}}}});
  const attempt={view:{id:sampleId,phase:"initializing"},clientHeaders:{hidden:token}};
  p.attempt=attempt;
  const g=new Gateway(),owner=peer("owner");
  p.typertRemote={service:p,serviceKey:descriptor.service,namespace:descriptor.namespace};
  const service=k=>{assert.equal(k,descriptor.service);return p;};
  g.ctx={typert:{local:{get:endpoint=>endpoint==="account/watch"?descriptor:undefined}},get:service,
    extend({invocation}){
      assert.equal(invocation.peer,owner);assert.equal(invocation.request.method,"watch");
      assert.deepEqual(Object.keys(invocation.request.args),[]);
      return {get:service};
    }};
  const sock=Object.assign(new EventEmitter(),{readyState:1,bufferedAmount:0,close(){this.readyState=3;this.emit("close");}});
  const web=browserSocket(data=>sock.emit("message",Buffer.from(data),false));
  sock.send=(text,_options,cb)=>{logs.push(text);web.deliver(text);cb();};
  const conn=new Connection(sock,(ep,data,up,ctl,win)=>g.openWireStream(ep,data,up,owner,ctl.signal,ctl,win),
    gatewayFns.rpcError,16384,16384,false,()=>{});
  const connectionDone=conn.run();
  const client=new Client(()=>web);client.start();web.dispatchEvent(new Event("open"));
  const tokenRef={active:true,abort:new AbortController()},browser=new Browser();
  browser.streams=client;browser.ownerCtx={get:key=>{assert.equal(key,"connection");return {rpc:{}};}};
  const handle=browser.invokeStream(descriptor,undefined,tokenRef,{},[]);
  const iter=handle[Symbol.asyncIterator]();
  async function capture(j){
    const v=await iter.next();
    assert.equal(v.done,false);values.push(v.value);
    const data=JSON.stringify(v.value);
    audit.observe("received "+L(id)+" ("+j+") true false == some (json "+L(data)+")",true);
  }
  const layout=()=>"(loginOrder "+list(steps)+")";
  const entry=()=>record===undefined?".absent":'(.entry ⟨"grant",some 1,some '+L(token)+',some '+L(origin)+'⟩)';
  function addRead(tag,slot,start=false){
    slots.push(slot);
    const a="(loginView "+raw(sampleId)+" "+list(steps)+")";
    rounds.push('({before := '+(start?'[]':'['+(tag==="snapshot"?".snapshot":".credential")+']')+',attempt := some '+a+'} : Round)');
    orders.push(layout());
    return '(item '+L(id)+' (update '+layout()+' ('+L(tag)+',⟨'+L(record===undefined?"signed-out":"credential-stored")+
      ','+(record===undefined&&steps.length&&attempt.view.phase==="succeeded"?"none":"some "+a)+',"https://platform.deepseek.com/usage","https://platform.deepseek.com/top_up"⟩)))';
  }
  await capture(addRead("snapshot",entry(),true));
  for(const [i,change] of variants.entries()){
    if(stop!=="normal" && i>0)break;
    steps.push(progress(change));
    p.update(attempt,change);
    await capture(addRead("snapshot",entry()));
  }
  if(stop==="normal"){
    record=undefined;p.changed("credentials-changed");await capture(addRead("credentials-changed",entry()));
  }
  let ending=".ended",io=".pending";
  if(kind==="malformed"||kind==="io"||kind==="remote"){
    if(kind==="malformed")record={kind:"grant",payload:{}};
    else if(kind==="io"){fault=new Error('store: file "offline"');io='(.ordinaryError '+raw(fault.message)+')';}
    else {fault=new RemoteError("account/offline","store said no",{reason:"offline"});io='(.remoteError "account/offline" "store said no" (object [("reason",str "offline")]))';}
    p.changed("snapshot");
    const a="(loginView "+raw(sampleId)+" "+list(steps)+")";
    slots.push(kind==="malformed"?'(.entry ⟨"grant",none,none,none⟩)':".failed");
    rounds.push('({before := [.snapshot],attempt := some '+a+'} : Round)');
    try{await iter.next();assert.fail("expected stream failure");}catch(e){assert.ok(e instanceof RemoteError,e.stack);exceptions.push(e);}
  }else if(stop==="dispose"||stop==="withdraw"){
    if(stop==="dispose")handle.dispose();else tokenRef.active=false;
    if(stop==="withdraw")p.changed("snapshot");
    if(stop==="withdraw"){
      addRead("snapshot",entry());
      await assert.rejects(iter.next(),/no longer mounted/);
    }else assert.equal((await iter.next()).done,true);
    ending=".cancelled";
  }else{
    p.closed=true;p.changed("snapshot");rounds.push('({closed := true} : Round)');
    assert.equal((await iter.next()).done,true);
  }
  await tick();
  const terms="(wire (fun n => ("+list(slots)+" : List Slot)[n]?.getD .absent) "+list(rounds)+" "+L(id)+
    " (fun n => ("+list(orders)+" : List (List String))[n]?.getD []) "+ending+" "+io+")";
  audit.observe("("+terms+".map Output.text).toArray",logs);
  audit.observe("(sentText "+terms+").toArray",logs);
  audit.observe("("+terms+".map (fun o => o.value)).toArray == (json "+L(JSON.stringify(logs.map(x=>JSON.parse(x))))+").getArr?.toOption.getD #[]",true);
  if(exceptions.length){
    const e=exceptions[0],last=JSON.parse(logs.at(-1));
    assert.deepEqual(last.error,{code:e.code,message:e.message,details:e.details});
  }
  await client.close();sock.close();await connectionDone;return {logs,values,exceptions:exceptions.map(e=>[e.code,e.message,e.details])};
}
async function main(){
  for(const [kind,stop] of [["ok","normal"],["malformed","error"],["io","error"],["remote","error"],["ok","dispose"],["ok","withdraw"]]){
    const first=await scenario("account-token-a",kind,stop),second=await scenario("account-token-b",kind,stop);
    assert.deepEqual(first,second);
  }
  for(const c of [...Array.from({length:128},(_,i)=>String.fromCodePoint(i)),"é","中","𝄞","𝟠","\u2028","\u2029","\uffff"]){
    audit.observe("quoted "+raw(c),JSON.stringify(c));
  }
  console.log("Recorded "+audit.write()+" account WebSocket text and browser handle observations.");
}
const watchdog=setTimeout(()=>{throw Error("account wire fixture did not finish");},30000);
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>clearTimeout(watchdog));
