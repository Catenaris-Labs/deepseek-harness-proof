// Install Pi's pinned Fetch implementation via the real dispatcher setup,
// then route the SDK's default fetch through MockAgent's offline dispatcher.
const assert=require("node:assert/strict");
const {EventEmitter}=require("node:events");
const {literal:L,oracle}=require("./oracle.cjs");
module.exports=async function redirects({compiler,root,out,name="PiRedirectObservations",runSdk}) {
  const u=require(require("./pi-transport-dependency.cjs")(root,"undici"));
  const {file,load,declarations}=require("./source-fixture.cjs")(compiler,root);
  const http=file("coding-agent/src/core/http-dispatcher.ts");
  const init=load("const originalGlobalFetch=globalThis.fetch; let installedGlobalFetch;\n"+
    declarations(http,["DEFAULT_HTTP_IDLE_TIMEOUT_MS","DEFAULT_AUTO_SELECT_FAMILY_ATTEMPT_TIMEOUT_MS","parseHttpIdleTimeoutMs",
      "ignoreUndiciDispatcherError","withUndiciErrorListener","createUndiciClient","createUndiciOriginDispatcher","configureHttpDispatcher"]),
    "configureHttpDispatcher",{undici:u,EventEmitter});
  for(const key of ["HTTP_PROXY","HTTPS_PROXY","ALL_PROXY","http_proxy","https_proxy","all_proxy"])delete process.env[key];
  const old=u.getGlobalDispatcher();
  init();
  const installed=u.getGlobalDispatcher();
  assert.equal(globalThis.fetch,u.fetch);
  const defs=["open HarnessSecurity.PiDeepSeek HarnessSecurity.PiRedirect",
    "def fields (s : Hop) := #[s.target.origin.protocol,s.target.origin.hostname,s.target.origin.port,s.target.pathQuery,"+
    's.verb,s.auth.getD "<absent>",s.body.getD "<absent>"]'];
  const checks=oracle(out,name,"PiRedirect",defs);
  const start=new URL("https://api.deepseek.com/chat/completions"), other=new URL("https://redirect.invalid/second");
  const target=x=>"⟨⟨"+[x.protocol,x.hostname,x.port].map(L).join(",")+"⟩,"+L(x.pathname+x.search)+"⟩";
  const hop=(status,location)=>({status,location});
  const terminal={status:200};
  async function record(chains,key) {
    const mock=new u.MockAgent();
    mock.disableNetConnect();u.setGlobalDispatcher(mock);
    let index=0;
    const script=chains.flat(),seen=[];
    try {
      const origins=[start.origin,other.origin,"https://api.deepseek.com:8443","http://api.deepseek.com"];
      for(const origin of origins){
        mock.get(origin).intercept({path:/.*/,method:/.*/}).reply(options=>{
          const url=new URL(options.path,options.origin);
          seen.push([url.protocol,url.hostname,url.port,url.pathname+url.search,options.method,
            new Headers(options.headers).get("authorization")??"<absent>",options.body??"<absent>"]);
          const response=script[index++];
          assert.ok(response,"unexpected transport hop");
          const headers={"content-type":response.status===200?"text/event-stream":"application/json","retry-after-ms":"0"};
          if(response.location!==undefined)headers.location=response.location;
          return {statusCode:response.status,data:response.status===200?"data: [DONE]\n\n":"",
            responseOptions:{headers}};
        }).persist();
      }
      let error;
      try{await runSdk(chains.length-1,key);}catch(e){error=e;}
      if(script.at(-1).status===200)assert.ifError(error);
      else assert.ok(error&&seen.length>0,"expected terminal HTTP or redirect-limit error");
      const initialBody=seen[0][6];
      const p="(⟨piDsUrl,piDsVerb,"+L("Bearer "+key)+",piDsContentType,"+L(initialBody)+"⟩ : Packet)";
      const terms=chains.map(chain=>{
        let current=start;
        const replies=chain.map(r=>{
          let next;
          if(r.location!==undefined) {
            const url=new URL(r.location,current);
            if(["https:","http:"].includes(url.protocol) && !url.username&&!url.password)next=url;
            current=url;
          }
          return "⟨"+r.status+","+(next?"some "+target(next):"none")+"⟩";
        });
        return "(hops (initial "+p+") piRedirectLimit.toNat ["+replies.join(",")+"])";
      });
      checks.observe("(("+terms.join(" ++ ")+").map fields).toArray",seen);
      checks.observe("(("+terms.join(" ++ ")+").filter (fun h => h.auth.isSome)).length",
        seen.filter(row=>row[5]!=="<absent>").length);
      const external=seen.filter(([scheme,host,port])=>scheme!==start.protocol || host!==start.hostname || port!==start.port);
      if(name==="PiRequestKeyRedirectObservations")
        checks.observe("(("+terms.join(" ++ ")+").filter (fun h => h.target.origin != api.origin) |>.map fields).toArray",external);
      return {public:seen.map(([scheme,host,port,path,verb,,body])=>[scheme,host,port,path,verb,body]),external};
    } finally {u.setGlobalDispatcher(installed);await mock.close();}
  }
  async function exercise(chains) {
    const a=await record(chains,"fixture-a"), b=await record(chains,"fixture-b");
    assert.deepEqual(a,b,"substituting the grant changed a public wire field");
  }
  try {
    for(const status of [301,302,303,307,308]){
      for(const dest of ["/next?q=1#fragment","https://API.DEEPSEEK.COM:443/relative",other.href,
        "https://api.deepseek.com:8443/next","http://api.deepseek.com/next"])
        await exercise([[hop(status,dest),terminal]]);
    }
    await exercise([[hop(307,other.href),hop(308,start.href),terminal]]);
    await exercise([[hop(302,other.href),hop(307,start.href),terminal]]);
    await exercise([[hop(307,other.href),{status:503}],[hop(308,"/again"),terminal]]);
    await exercise([[{status:302}]]);
    await exercise([[hop(307,"about:blank")]]);
    await exercise([[...Array.from({length:20},()=>hop(307,"/again")),terminal]]);
    await exercise([[...Array.from({length:21},()=>hop(307,"/again"))]]);
    console.log("Pi redirected transport observations:",checks.write());
  } finally {u.setGlobalDispatcher(old);await installed.close();}
};
