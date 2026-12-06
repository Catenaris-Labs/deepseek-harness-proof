// Exercise the original credential reader, notification and transport code
// using native AbortController, Fetch and an offline dispatcher.
const fs = require("node:fs/promises");
const assert = require("node:assert/strict");
const {oracle} = require("./oracle.cjs");
module.exports = function flightChecks({compiler,dsh,out,open,account,authorizer,client,u,platform,connect}) {
  const {file,methods,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const read = (tree,names,env) => load(declarations(tree,names),"({"+names.join(",")+"})",env);
  const llm = file("llm/llm-deepseek/src/adapter.ts");
  const web = file("web/web-deepseek-api/src/transport.ts");
  const search = file("web/web-search-deepseek/src/provider.ts");
  class WebError extends Error {constructor(message,code){super(message); this.code=code;}}
  const base = "https://api.deepseek.com";
  const defs = ["open AccountFlight Authorization","set_option maxRecDepth 20000",
    "private def disk : SecretFile.Host := ⟨true,some ⟨[1,2,3,4,5,6],rfl⟩,true,false,fun _ => none,true⟩",
    'private def stores : Stores := ⟨fun _ => .grant "independent-key",⟨true,false,false,"https://api.deepseek.com",AccountRoute.platform,.absent⟩,fun _ => false⟩',
    'private def url : Url := ⟨"https://api.deepseek.com","","","api.deepseek.com"⟩',
    'private def held (text kind endpoint : String) (route : Route) (p n l : Signals) (cp cn cl : Bool) :=',
    '  authorizedBoundary {} text stores (fun _ => some url) (fun _ => some ⟨url.origin,"MODEL_KEY"⟩)',
    '    ⟨.absolute endpoint,kind,(if route = .messages then "" else "account"),#[kind],(if route = .messages && kind == "api-key" then ["x-api-key"] else ["authorization"])⟩ route p n l cp cn cl',
    'private def epoch (done_ : Bool) : Signals := run {} (if done_ then [.beginNotice,.finishNotice] else [])'];
  const proof=oracle(out,"AccountFlightObservations","AccountFlight",defs);
  let count=0;
  function histories(p) {
    for (const fail of [false,true]) for (let depth=1;depth<=5;depth++) {
      const signals=[p.signedOut.signal], events=[];
      const state=()=>"(run {} ["+events.join(",")+"])";
      function observe() {
        proof.observe(state()+".current",signals.indexOf(p.signedOut.signal));
        proof.observe("((List.range "+signals.length+").map (fun id => withdrawn "+state()+" (some id))).toArray",
          signals.map(s=>s.aborted));
      }
      let level=0;
      p.ctx.emit=()=>{
        level++; events.push(".beginNotice"); signals.push(p.signedOut.signal); observe();
        try {
          if(level<depth)p.publishSignedOut();
          if(fail && level===depth)throw Error("fixture listener");
        } finally {level--;}
      };
      // Observe after each native abort, including exceptional stack unwinding.
      function register(signal) {signal.addEventListener("abort",()=>{events.push(".finishNotice");observe();},{once:true});}
      const emit=p.ctx.emit;
      p.ctx.emit=()=>{register(p.signedOut.signal);emit();};
      register(p.signedOut.signal);
      try {p.publishSignedOut();assert.equal(fail,false);} catch(e){assert.equal(e.message,"fixture listener");}
      assert.equal(events.length,2*depth); observe();
      // The callback registered on the newest controller has not fired. Use a
      // fresh service for each history so observers never cross experiments.
      p=account(p.ctx.credentials);
    }
  }
  async function scenario(path,bytes,route,kind,mode) {
    const fileName=path+".flight";
    await fs.writeFile(fileName,bytes,{mode:0o600});
    const local=open(fileName); await local.refresh();
    const svc=account(local), auth=authorizer(local,svc), original=svc.signedOut.signal;
    const caller=new AbortController(), mock=new u.MockAgent();
    mock.disableNetConnect(); connect(mock);
    const token=(await local.readRecord("deepseek-account-platform/default")).payload.token;
    const name=kind==="account"?"x-dsh-auth-token":route==="messages"?"x-api-key":"authorization";
    const key=kind==="account"?token:name==="authorization"?"Bearer independent-key":"independent-key";
    let calls=0,dispatched=0,lease,live,requestSignal,endpoint;
    const trace="flight"+count++;
    const expiredRead = mode.startsWith("read") && kind==="account";
    if(expiredRead) {
      const get=local.readRecord.bind(local);
      local.readRecord=async k=>{
        local.readRecord=get;
        const record=await get(k);
        if(mode==="read-listener"){
          svc.ctx.emit=()=>{throw Error("listener stopped");};
          await assert.rejects(svc.signOut(client),/listener stopped/);
        } else await svc.signOut(client);
        return record;
      };
    }
    mock.get(platform).intercept({path:/.*/,method:"POST"}).reply(200,{code:0,data:{biz_code:0,biz_data:{}}});
    mock.get(base).intercept({path:/.*/,method:"POST"}).reply(opts=>{
      dispatched++;
      assert.equal(new Headers(opts.headers).get(name),key);
      if(mode==="post")queueMicrotask(()=>svc.publishSignedOut());
      return {statusCode:200,data:"{}"};
    });
    const atGate=()=>{
      if(mode==="pre")svc.publishSignedOut();
      if(mode==="caller-pre")caller.abort();
    };
    const native=(url,init)=>{
      calls++;
      if(mode==="native")svc.publishSignedOut();
      if(mode==="caller-native")caller.abort();
      live=init.signal;
      requestSignal=new Request(url,init).signal;
      assert.equal(new Headers(init.headers).get(name),key);
      return fetch(url,{...init,dispatcher:mock});
    };
    const authorize=async request=>{
      endpoint=request.destination.url;
      lease=await auth.authorize(request);
      assert.ok(lease);
      if(kind==="account")assert.equal(lease.revoked,original);
      return lease;
    };
    const release=url=>authorize({consumer:"fixture",billing:kind,route:"account",accepts:[kind],destination:{url}});
    const helpers=["requestSignal","resolveCredential","abortable","throwIfSearchAborted","isAbortError","searchAborted","searchEndpointError","USER_AGENT"];
    let failed=false;
    try {
      if(route==="web") {
        const code=read(web,[...helpers,"credentialWithdrawnError","authorize","dispatchDeepSeekWeb"],{WebError,fetch:native});
        await code.dispatchDeepSeekWeb({sources:[{kind,resolve:()=>release(base+"/web")} ]},
          {body:{},decode:x=>x,recordRequest:atGate},caller.signal);
      } else if(route==="search") {
        const env=read(search,[...helpers,"accountSignedOutError"],{WebError});
        const Search=methods(search,["search","authHeaders"],{...env,WebError,fetch:native,mapAnthropicResponse:x=>x});
        await Object.assign(new Search(),{resolveOptions:()=>({baseURL:base,authorize:release,recordRequest:atGate})}).search({query:"fixture"},caller.signal);
      } else {
        const Adapter=methods(llm,["request"],{
          prepareImages:async messages=>({messages,versions:new Map()}),
          RequestFiles:class {beginAttempt(){}},prepareFileIds:async()=>new Map(),serialize:()=>({messages:[]}),
          prepareRequestExtensions:async()=>{atGate();return {payload:"{}",accept(){}};},
          messagesApiRoot:()=>base,attributionHeaders:()=>({}),fetch:native,parseSse:()=>[],translate:async function*(){},
        });
        const plugin=file("llm/llm-deepseek-"+kind+"/src/index.ts");
        const names=kind==="account"?["signedOutMidRequest","requestCredential","resolveAuth"]:["resolveAuth"];
        const {resolveAuth}=read(plugin,names,{ctx:{deepseekAuth:{authorize}},name:"flight",settingsNs:"flight",
          PROVIDER:"flight",DeepSeekAuthError:WebError,LlmError:WebError,cancelAccountTasks(){}});
        const a=Object.assign(new Adapter(),{dependencies:{resolveAuth,resolveUserId:()=>"local"}});
        for await(const _ of a.request({messages:[]},{baseURL:base,apiKeyEnv:"MODEL_KEY"},caller.signal,()=>{})){}
      }
    } catch(e) {
      if(!(e instanceof WebError || e.name==="AbortError"))throw e;
      failed=true;
    } finally {await Promise.all(svc.revocations);await mock.close();}
    assert.ok(lease && endpoint);
    const retiredPre = expiredRead || mode==="pre";
    const retiredNative = retiredPre || mode==="native";
    const retiredLater = retiredNative || mode==="post";
    assert.equal(original.aborted,retiredLater);
    if(!dispatched)assert.equal(failed,true);
    if(mode==="none")assert.equal(failed,false);
    const args=[JSON.stringify(kind),JSON.stringify(endpoint),"."+route,
      ...[retiredPre,retiredNative,retiredLater].map(v=>"(epoch "+v+")"),
      mode==="caller-pre",mode.startsWith("caller-"),mode.startsWith("caller-")];
    defs.push("private def "+trace+" := held inputText "+args.join(" "));
    proof.observe("("+trace+".map (fun x => #[x.2.calledFetch,dispatched x.2 true])).toList.toArray",[[Boolean(calls),Boolean(dispatched)]]);
    if(requestSignal)proof.observe("("+trace+".map (fun x => x.2.signalAbortedLater)).toList.toArray",[requestSignal.aborted]);
    if(live)proof.observe("("+trace+".map (fun x => x.2.signalAbortedLater)).toList.toArray",[live.aborted]);
    proof.observe("("+trace+".map (fun x => x.1.headers.map Prod.snd |>.toArray)).toList.toArray",[[lease.headers[name]]]);
  }
  return {
    notice({captured,locked,ready,after,notified}) {
      proof.observe("reachesNotice "+JSON.stringify(captured)+" "+JSON.stringify(locked)+
        ' "parent" "file" true '+ready+" true "+after+" true true disk",notified);
    },
    async check(path,bytes){
      histories(account(open(path)));
      defs.push("private def inputText := "+JSON.stringify(bytes));
      for(const route of ["web","search","messages"])for(const kind of ["account","api-key"])
        for(const mode of ["none","pre","native","post",...(kind==="account"?["read","read-listener"]:[]),"caller-pre","caller-native"])
          await scenario(path,bytes,route,kind,mode);
    },
    write(){console.log("In-flight credential:",count,"transport runs,",proof.write(),"observations");},
  };
};
