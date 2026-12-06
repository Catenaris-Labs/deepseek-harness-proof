// Credentials are fixture strings. Fetch captures the request before any network I/O.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = async function compare({pi,file,functions,klass,store,filename,server,key,out,stateTerm}) {
  const flow=file("mcp/src/oauth/flow.ts");
  const parser=functions(file("mcp/src/oauth/types.ts"),["object","compact","absent","requiredString","optionalString","parseOAuthTokens"],
    functions(file("mcp/src/protocol/jsonrpc.ts"),["isObject"]));
  const errors=functions(file("mcp/src/oauth/errors.ts"),["OAuthError","OAuthInsecureEndpointError"]);
  const {isObject}=functions(file("mcp/src/protocol/jsonrpc.ts"),["isObject"]);
  const {selectResource}=functions(file("mcp/src/oauth/discovery.ts"),["selectResource","resourceUrlFromServerUrl"]);
  const {authorizeMcp,refreshAuthorization,selectClientAuthMethod}=functions(flow,["loopback","secureEndpoint",
    "selectClientAuthMethod","applyClientAuthentication","tokenRequest","refreshAuthorization","withScope","runFlow","authorizeMcp"],
    {...parser,...errors,isObject,selectResource});
  const Provider=klass(file("mcp/src/oauth/provider.ts"),"McpOAuthProvider",{});
  const basic="client_secret_basic",post="client_secret_post",none="none";
  const issuer="https://auth.invalid",endpoint=issuer+"/token",href=new URL(server[1]).href;
  const grant="local grant +", audience=href, str=JSON.stringify;
  const opt=s=>s===undefined?"none":"(some "+str(s)+")";
  const list=xs=>"["+xs.map(str).join(",")+"]";
  const url=s=>{const u=new URL(s);return "(⟨"+[u.href,u.origin,u.protocol,u.hostname,u.port,u.pathname,u.search].map(str).join(",")+"⟩ : Url)";};
  const target='⟨⟨"https:","auth.invalid",""⟩,"/token"⟩';
  const lines=["import PiMcpClientAuth","open HarnessSecurity.PiMcpClientAuth HarnessSecurity.PiMcpDiscovery HarnessSecurity.PiMcpOAuthStore",
    "private def req : HarnessSecurity.PiMcpDiscovery.Request := ⟨"+url(endpoint)+",some "+str(audience)+","+str(grant)+"⟩",
    "private def parse : Parse := fun s => if s = "+str(href)+" then some "+url(href)+
      " else if s = "+str(endpoint)+" then some "+url(endpoint)+" else none"];
  let matrix=0,files=0,rejections=0,comparisons=0;
  const guard=s=>{lines.push("#guard "+s);comparisons++;};
  function capture(seen) {
    return async (address,init)=>{
      assert.equal(address.href,endpoint);assert.equal(init.method,"POST");
      seen.push([init.headers.get("authorization"),init.body.toString()]);
      return Response.json({access_token:"local-issued",token_type:"Bearer"});
    };
  }
  const hops=seen=>"["+seen.map(([header,body])=>"⟨"+target+',"POST",'+(header===null?"none":"some "+str(header))+",some "+str(body)+"⟩").join(",")+"]";
  const hints=[undefined,none,basic,post,"vendor",""];
  const offers=[[],[basic],[post],[none],[post,basic],[none,basic],[none,post],["vendor"],[none,post,basic],["vendor",post,post]];
  const secrets=[undefined,"","A+ :","雪🔑"];
  for(const hint of hints) for(const offered of offers) for(const secret of secrets) {
    const c={client_id:"client:雪",client_secret:secret,token_endpoint_auth_method:hint};
    const metadata={token_endpoint:endpoint,token_endpoint_auth_methods_supported:offered};
    const seen=[];
    try {
      await refreshAuthorization(issuer,{clientInformation:c,metadata,resource:audience,refreshToken:grant,fetch:capture(seen)});
    } catch(error) {
      assert.equal(error.message,"client_secret_basic requires a client secret");
      assert.equal(seen.length,0);rejections++;
    }
    const id="c"+matrix++;
    lines.push("private def "+id+" : Client := ⟨"+str(c.client_id)+","+opt(secret)+","+opt(hint)+"⟩");
    guard("chooseMethod "+id+" "+list(offered)+" == "+str(selectClientAuthMethod(c,offered)));
    guard("selectedWire req "+id+" "+list(offered)+" [] == "+hops(seen));
  }

  const configurations=[{}, {clientId:"config",clientSecret:"config secret"}, {clientId:"config"}, {clientId:"",clientSecret:"unused"}];
  const modes=["disk-basic","disk-post","disk-public","document","missing","change-before-token-read"];
  for(const configuration of configurations) for(const mode of modes) {
    const info={client_id:"disk",client_secret:"disk 😀",token_endpoint_auth_method:
      mode==="disk-post"?post:mode==="disk-public"?none:basic};
    const doc=mode==="document"?"https://client.invalid/id":undefined;
    const cached={authorizationServerUrl:issuer,authorizationServerMetadata:{issuer,token_endpoint:endpoint,
      token_endpoint_auth_methods_supported:[basic,post,none]},resourceMetadata:{resource:audience}};
    const record={serverUrl:href,discovery:cached,tokens:{token_type:"Bearer",refresh_token:grant},
      ...(mode==="missing"||doc?{}:{clientInformation:info})};
    fs.writeFileSync(filename,JSON.stringify({[key]:record}));
    const handle=store.forServer(...server);
    const provider=new Provider({...configuration,serverUrl:href,redirectUrl:"http://localhost/cb",clientMetadata:{},store:handle,
      clientMetadataDocument:doc?()=>({url:doc,redirectUrl:"http://localhost/cb"}):undefined});
    let first,last;
    const read=()=>JSON.parse(fs.readFileSync(filename));
    const getClient=provider.clientInformation.bind(provider),getTokens=provider.tokens.bind(provider);
    provider.clientInformation=async()=>{first=read();return getClient();};
    provider.tokens=async()=>{
      if(mode==="change-before-token-read") handle.save({...record,tokens:{refresh_token:"replacement grant"},
        clientInformation:{client_id:"later",client_secret:"later secret"}});
      last=read();return getTokens();
    };
    const seen=[];
    const result=await authorizeMcp(provider,{serverUrl:href,refreshOnly:true,fetch:capture(seen)});
    assert.equal(seen.length,result==="AUTHORIZED"?1:0);
    assert.ok(first);
    const i="fileInfo"+files++;
    lines.push("private def "+i+" : Info := ⟨"+str(issuer)+",some ⟨"+str(issuer)+","+str(endpoint)+","+
      list([basic,post,none])+"⟩,some ⟨"+str(audience)+",[]⟩⟩");
    guard("stockRefresh parse "+url(href)+" "+i+" "+str(server[0])+" "+
      opt(configuration.clientId)+" "+opt(configuration.clientSecret)+" "+opt(doc)+" "+stateTerm(first)+" "+stateTerm(last??{})+" [] == "+hops(seen));
  }
  // Compare complete public hop observations while replacing just the client secret.
  // All three cases have a public observation after the form is removed by a 303.
  const u=require(require("./pi-transport-dependency.cjs")(pi,"undici"));
  const mock=new u.MockAgent();mock.disableNetConnect();
  const publicOrigin="https://public.invalid";
  const hopTarget=url=>{const v=new URL(url);return "⟨⟨"+[v.protocol,v.hostname,v.port].map(str).join(",")+"⟩,"+str(v.pathname+v.search)+"⟩";};
  const wire=rows=>"["+rows.map(([url,verb,header,body])=>"⟨"+hopTarget(url)+","+str(verb)+","+opt(header??undefined)+","+opt(body??undefined)+"⟩").join(",")+"]";
  let active,redirectCases=0;
  try {
    for(const origin of [issuer,publicOrigin]) {
      mock.get(origin).intercept({path:/.*/,method:/.*/}).reply(opts=>{
        const dst=new URL(opts.path,opts.origin).href;
        active.hops.push([dst,opts.method,new u.Headers(opts.headers).get("authorization"),opts.body==null?null:String(opts.body)]);
        if(active.hops.length===1) return {statusCode:303,data:"",responseOptions:{headers:{location:active.to}}};
        return {statusCode:200,data:JSON.stringify({access_token:"fixture",token_type:"Bearer"})};
      }).persist();
    }
    for(const chosen of [basic,post,none]) {
      const to=(chosen===basic?publicOrigin:issuer)+"/done";
      const observations=[];
      for(const secret of ["A+ :","雪🔑"]) {
        active={to,hops:[]};
        await refreshAuthorization(issuer,{clientInformation:{client_id:"client:雪",client_secret:secret,token_endpoint_auth_method:chosen},
          metadata:{token_endpoint:endpoint,token_endpoint_auth_methods_supported:[chosen]},
          resource:audience,refreshToken:grant,fetch:(url,init)=>u.fetch(url,{...init,dispatcher:mock})});
        assert.equal(active.hops.length,2);
        assert.equal(active.hops[1][1],"GET");
        const trusted=chosen===basic?x=>new URL(x).origin===issuer:chosen===post?x=>x===endpoint:()=>false;
        const view=active.hops.filter(([url])=>!trusted(url));
        assert.ok(view.length>0);
        const policy=chosen===basic?'(fun d => d.origin == req.url.target.origin)':
          chosen===post?'(fun d => d == req.url.target)':'(fun _ => false)';
        const tag="redirect"+redirectCases++;
        lines.push("private def "+tag+' := selectedWire req ⟨"client:雪",some '+str(secret)+",some "+str(chosen)+"⟩ "+
          list([chosen])+" [⟨303,some "+hopTarget(to)+"⟩]");
        guard(tag+" == "+wire(active.hops));
        if(chosen===basic) guard("basicTargets req [⟨303,some "+hopTarget(to)+"⟩] == ["+
          active.hops.filter(([, ,header])=>header!==null).map(([dst])=>hopTarget(dst)).join(",")+"]");
        guard("outside "+policy+" "+tag+" == "+wire(view));
        observations.push(view);
      }
      assert.deepEqual(observations[0],observations[1]);
    }
  } finally {await mock.close();}
  fs.writeFileSync(path.join(out,"PiMcpClientAuthObservations.lean"),lines.join("\n")+"\n");
  console.log(matrix+" method selections; "+rejections+" pre-fetch rejections; "+files+" file-backed runs; "+redirectCases+" redirect histories; "+comparisons+" Lean comparisons");
};
