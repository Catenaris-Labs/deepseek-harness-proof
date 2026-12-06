// Schedule cancellation around the source method's await of the device record.
// The account's POST goes through built-in Fetch and an offline dispatcher.
const assert = require("node:assert/strict");
const {oracle,literal:L} = require("./oracle.cjs");

module.exports = async function deviceChecks({out,Account,DEVICE,uuid,origin,openPage,setEffects}) {
  const u=require(require("./pi-transport-dependency.cjs")(process.env.PI_ROOT,"undici"));
  const proof=oracle(out,"SignInDeviceObservations","SignInTransport",[
    "open HarnessSecurity.SignInTransport",
    'private def packet (r : Request) := #[r.url,r.verb,r.redirect] ++ r.fields',
    'private def persisted (w : SignInExchange.Write) := #[w.kind,toString w.version,w.token,w.issuer]',
    'private def facts (withdrawn : Bool) : SignInExchange.Exchange := ⟨AccountRoute.platform,false,some ⟨AccountRoute.platform,"https:","/dsh/authorized",false,false,false,""⟩,withdrawn,false,⟨⟨false,some 1,1⟩,true,[],some true,"protocol"⟩⟩',
  ]);
  const deviceId="66d9bfe6-5bc2-495b-859a-93e44716e875";
  const records=[
    ["missing",undefined,".missing"],["failed",undefined,".missing"],
    ["wrong-kind",{kind:"key",payload:{id:deviceId}},'(.record "key" (some '+L(deviceId)+'))'],
    ["malformed",{kind:"grant",payload:{id:"invalid"}},'(.record "grant" none)'],
    ["stored",{kind:"grant",payload:{id:deviceId}},'(.record "grant" (some '+L(deviceId)+'))'],
    ["created",undefined,'(.record "grant" (some '+L(uuid)+'))'],
  ];
  let runs=0;
  for(const timing of ["before-check","during-read","live","after-response"]) {
    for(const [name,record,deviceTerm] of records) {
      if(timing==="after-response" && !["stored","created"].includes(name)) continue;
      const controller=new AbortController(),mock=new u.MockAgent();
      mock.disableNetConnect();
      const waiting=Promise.withResolvers(), reading=Promise.withResolvers(), release=Promise.withResolvers();
      const local="http://localhost:4321", token="offline-session";
      const code="accepted-code", verifier=Buffer.alloc(32,1).toString("base64url");
      const calls=[], dispatched=[], writes=[];
      let state,handler,reads=0;
      const effects={draws:0,now:1000,diag:[],async peer(url,init){
        const method=url.split("/").at(-1);
        const body=JSON.parse(init.body);
        calls.push({method,aborted:init.signal.aborted,wire:[url,init.method,init.redirect,...Object.entries(body).flat()]});
        if(method==="auth_init") state=body.state;
        const res=await fetch(url,{...init,dispatcher:mock});
        if(method==="auth_exchange" && timing==="after-response") controller.abort();
        return res;
      }};
      setEffects(effects);
      mock.get(origin).intercept({path:/.*/,method:"POST"}).reply(opts=>{
        const method=opts.path.split("/").at(-1);
        dispatched.push({method,body:JSON.parse(opts.body)});
        const payload=method==="auth_init"?{authorize_url:openPage,authorize_id:"init",expires_in:60}:
          method==="auth_exchange"?{token,authorized_url:origin+"/dsh/authorized"}:{};
        return {statusCode:200,data:JSON.stringify({code:0,data:{biz_code:0,biz_data:payload}})};
      }).persist();
      const attempt={origin:local,loginSource:"web",locale:"en_US",clientHeaders:{},view:{phase:"initializing"}};
      const ctx={get:()=>({}),on(event,fn){assert.equal(event,"webserver/request");handler=fn;return ()=>{};},
        credentials:{async modifyRecord(key,mutate){
          assert.equal(key,DEVICE);reads++;reading.resolve();await release.promise;
          if(name==="failed") throw Error("controlled device read failure");
          const next=await mutate(record);
          return name==="created"?next:record;
        }}};
      const provider=Object.assign(new Account(),{ctx,origin,attempt,requestHeaders:{},attemptTimeout:60000,requestTimeout:60000,
        listeners:new Set([()=>{if(attempt.view.phase==="waiting-browser") waiting.resolve();}]),
        logoutLifetime:new AbortController(),revocations:new Set(),closed:false});
      const session={signal:controller.signal,async commit(record){writes.push(record);}};
      const run=provider.run(session,attempt).then(()=>true,()=>false);
      try {
        await Promise.race([waiting.promise,run.then(()=>{throw Error("initialization ended before callback");})]);
        const response={};
        const called=handler({method:"GET",headers:{host:"localhost:4321"},url:"/oauth/callback?"+new URLSearchParams({code,state})},
          response,()=>assert.fail("valid callback delegated"));
        assert.equal(attempt.callback,response);
        if(timing==="before-check") controller.abort();
        if(timing==="during-read") {
          await Promise.race([reading.promise,run.then(()=>{throw Error("device was never read");})]);
          controller.abort();
        }
        release.resolve();
        await called;
        const succeeded=await run;
        await Promise.all(provider.revocations);
        const l="⟨"+[local+"/",local,state].map(L).join(",")+"⟩";
        const a="(⟨"+l+','+["",verifier,"en_US","web","unused-device","fixture-cpu","version"].map(L).join(",")+"⟩ : Attempt)";
        const rs="[⟨some "+L(local+"/")+",some ("+L(local)+',"/oauth/callback"),"GET",['+L(state)+"],["+L(code)+'],false,"waiting-browser"⟩]';
        const args=a+" "+rs+" ⟨"+(timing==="before-check")+","+(timing==="during-read")+",false⟩ "+deviceTerm;
        const actual=calls.filter(e=>e.method==="auth_exchange");
        const network=dispatched.filter(e=>e.method==="auth_exchange");
        proof.observe("((fetchCall "+args+").map (fun p => packet p.1)).getD #[]",actual[0]?.wire??[]);
        proof.observe("((fetchCall "+args+").map (fun p => #[p.2])).getD #[]",actual.map(e=>e.aborted));
        proof.observe("(eligible "+args+").isSome",network.length===1);
        if(network.length) assert.deepEqual(Object.entries(network[0].body).flat(),actual[0].wire.slice(3));
        const reply="(fun _ => some (facts "+(timing==="after-response")+","+L(token)+"))";
        const grant=writes[0];
        proof.observe("((writeAfterReply "+args+" "+reply+").map persisted).getD #[]",grant?
          [grant.kind,String(grant.payload.version),grant.payload.token,grant.payload.issuer]:[]);
        const cancel=calls.filter(e=>e.method==="auth_cancel");
        proof.observe('((cancel '+a+' '+controller.signal.aborted+' false (some "init")).map packet).getD #[]',cancel[0]?.wire??[]);
        assert.ok(actual.length<=1 && network.length<=1 && writes.length<=1);
        assert.deepEqual(cancel.map(c=>c.aborted),controller.signal.aborted?[false]:[]);
        assert.equal(dispatched.filter(e=>e.method==="auth_cancel").length,cancel.length);
        assert.equal(reads,timing==="before-check"?0:1);
        assert.equal(succeeded,writes.length===1);
        runs++;
      } finally {
        controller.abort();release.resolve();await run;await Promise.all(provider.revocations);await mock.close();
      }
    }
  }
  console.log("Sign-in device and Fetch checkpoints:",runs,"runs,",proof.write(),"observations");
};
