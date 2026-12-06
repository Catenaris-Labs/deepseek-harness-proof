// No external sockets. The actual discovery functions, tokenRequest and pinned
// Undici Fetch talk to a MockAgent, which records the dispatched GETs and POST.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler,pi,out] = process.argv.slice(2);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,pi);
function actual(tree,names,bindings={}) {
  return load(declarations(tree,names),"{"+names.join(",")+"}",bindings);
}
const source = name => file("mcp/src/"+name+".ts");
const {isObject} = actual(source("protocol/jsonrpc"),["isObject"]);
const parser = actual(source("oauth/types"),["object","compact","absent","requiredString","optionalString",
  "optionalStrings","isHttpUrl","safeUrl","optionalUrl","parseAuthorizationServerMetadata","parseProtectedResourceMetadata","parseOAuthTokens"],{isObject});
const errors = actual(source("oauth/errors"),["OAuthIssuerMismatchError","OAuthInsecureEndpointError","OAuthError"]);
const discovery = actual(source("oauth/discovery"),["discard","isDiscoveryMiss","pathSuffix","fetchMetadata",
  "discoverProtectedResourceMetadata","buildAuthorizationServerDiscoveryUrls","discoverAuthorizationServerMetadata",
  "discoverOAuthServerInfo","resourceUrlFromServerUrl","selectResource"],{...parser,...errors,
  ...actual(source("protocol/types"),["LATEST_PROTOCOL_VERSION"])});
let resolved;
const {authorizeMcp} = actual(source("oauth/flow"),["loopback","secureEndpoint","selectClientAuthMethod",
  "applyClientAuthentication","tokenRequest","refreshAuthorization","withScope","runFlow","authorizeMcp"],
  {...discovery,...parser,...errors,isObject,discoverOAuthServerInfo:async (...args)=>{
    resolved=await discovery.discoverOAuthServerInfo(...args);return resolved;
  }});
const {McpOAuthProvider} = actual(source("oauth/provider"),["MemoryOAuthStateStore","McpOAuthProvider"]);
const u = require(require("./pi-transport-dependency.cjs")(pi,"undici"));
const str=JSON.stringify, opt=(value,f)=>value==null?"none":"(some "+f(value)+")";
const arr=(items,f)=>"["+items.map(f).join(",")+"]";
function urlTerm(raw) {
  const u=new URL(raw);
  return "(⟨"+[u.href,u.origin,u.protocol,u.hostname,u.port,u.pathname,u.search].map(str).join(",")+"⟩ : Url)";
}
const resTerm=r=>"(⟨"+str(r.resource)+","+arr(r.authorization_servers??[],str)+"⟩ : Resource)";
const metaTerm=m=>"(⟨"+str(m.issuer)+","+str(m.token_endpoint)+","+arr(m.token_endpoint_auth_methods_supported??[],str)+"⟩ : Metadata)";
const infoTerm=c=>"(⟨"+str(c.authorizationServerUrl)+","+opt(c.authorizationServerMetadata,metaTerm)+","+
  opt(c.resourceMetadata,resTerm)+"⟩ : Info)";
const serverOrigin="https://mcp.invalid",issuerOrigin="https://identity.invalid",tokenOrigin="https://token.invalid";
const issuer=issuerOrigin+"/tenant", custom=issuerOrigin+"/metadata",hint=serverOrigin+"/document";
const server=serverOrigin+"/group/agent?view=1",authorization_endpoint=issuerOrigin+"/authorize";
const resource=(raw,issuers)=>({resource:raw,authorization_servers:issuers});
const meta=(iss)=>({issuer:iss,authorization_endpoint,token_endpoint:tokenOrigin+"/grant?service=mcp",response_types_supported:["code"]});
const baseResource=resource(serverOrigin+"/group",[issuer,issuerOrigin+"/unused"]);
const catalog=[
  {},{redirect:303},{redirect:307},{endpoint:"local"},{endpoint:"insecure"},{configured:"http://settings.invalid/meta"},{auth:"basic"},{auth:"post"},{auth:"post",redirect:307},{server:serverOrigin+"/"},{hint},{cache:"full"},{cache:"partial"},{configured:custom,cache:"full"},
  {configured:custom},{resource:"no-issuer"},{resource:"invalid"},{resource:"invalid-json"},
  {resource:"wrong-path"},{resource:"other-origin"},{resource:"query"},{resource:"absent"},
  {issuerSlash:true},{issuerMismatch:true},{cachedMismatch:true,cache:"full"},
  {resource:"type-error"},{malformedMeta:true},{cache:"empty"},{configured:custom,configuredStatus:503},
];
for(const status of [200,399,400,401,404,499,500,502,503]) {
  catalog.push({resourceStatus:status},{status},{status,second:404,third:404},{status,hint,resourceStatus:status});
}
function setup(test) {
  const start=new URL(test.server??server), resourcePath=start.pathname.replace(/\/$/,"");
  const usedIssuer=test.resource==="no-issuer"||["invalid","invalid-json","absent"].includes(test.resource) ? serverOrigin+"/" : issuer;
  let document=baseResource;
  if (test.server) document=resource(start.origin+"/",[issuer]);
  if (test.resource==="no-issuer") document=resource(serverOrigin+"/group",[]);
  if (test.resource==="wrong-path") document=resource(serverOrigin+"/group/agent-next",[issuer]);
  if (test.resource==="other-origin") document=resource(issuerOrigin+"/group",[issuer]);
  if (test.resource==="query") document=resource(serverOrigin+"/group?tag=1#note",[issuer]);
  const resourceMap=new Map(), metadataMap=new Map();
  const answer=(status,doc,body=doc)=>({status,doc,body});
  const head=test.hint??start.origin+"/.well-known/oauth-protected-resource"+resourcePath;
  resourceMap.set(head,answer(test.resourceStatus??200,document));
  const root=start.origin+"/.well-known/oauth-protected-resource";
  if (head!==root) resourceMap.set(root,answer(200,document));
  if (test.resource==="invalid") resourceMap.set(head,answer(200,null,{resource:12}));
  if (test.resource==="invalid-json") resourceMap.set(head,answer(200,null,"{"));
  if (test.resource==="absent") {resourceMap.set(head,answer(404)); resourceMap.set(root,answer(404));}
  if (test.resource==="type-error") resourceMap.set(head,{typeError:true});
  const declared=test.issuerMismatch?issuerOrigin+"/different":test.issuerSlash?usedIssuer+"/":usedIssuer;
  const m=meta(declared);
  if(test.endpoint==="local") m.token_endpoint="http://localhost/token";
  if(test.endpoint==="insecure") m.token_endpoint="http://token.invalid/token";
  if(test.auth==="post") m.token_endpoint_auth_methods_supported=["client_secret_post"];
  for (const who of new Set([issuer,serverOrigin+"/",usedIssuer])) {
    const issuerUrl=new URL(who),s=issuerUrl.pathname.replace(/\/$/,"");
    const paths=["/.well-known/oauth-authorization-server"+s,"/.well-known/openid-configuration"+s];
    if (s) paths.push(s+"/.well-known/openid-configuration");
    for(const [i,p] of paths.entries()) metadataMap.set(issuerUrl.origin+p,answer([test.status,test.second,test.third][i]??200,
      test.malformedMeta?null:m,test.malformedMeta?{issuer:declared}:m));
  }
  metadataMap.set(custom,answer(test.configuredStatus??200,meta(issuerOrigin+"/configured")));
  const cache=test.cache&&{authorizationServerUrl:test.cache==="empty"?"":issuer,
    authorizationServerMetadata:test.cache==="full"?meta(test.cachedMismatch?issuerOrigin+"/prior":issuer):undefined,
    resourceMetadata:document};
  return {start,resourceMap,metadataMap,cache};
}
function replies(map,format) {
  let code=".http 404 none";
  for (const [url,r] of map) {
    const term=r.typeError?".typeError":".http "+r.status+" "+opt(r.doc,format);
    code="if s = "+str(url)+" then "+term+" else "+code;
  }
  return "(fun s => "+code+")";
}
async function main() {
  const mock=new u.MockAgent();mock.disableNetConnect();
  const lines=["import PiMcpClientAuth","open HarnessSecurity.PiMcpDiscovery HarnessSecurity.PiMcpClientAuth"];
  let active;
  const target=href=>{const u=new URL(href);return "⟨⟨"+[u.protocol,u.hostname,u.port].map(str).join(",")+"⟩,"+str(u.pathname+u.search)+"⟩";};
  for(const origin of [serverOrigin,issuerOrigin,tokenOrigin,"http://localhost"]) {
    mock.get(origin).intercept({path:/.*/,method:/.*/}).reply(async opts=>{
      try {
        const dst=new URL(opts.path,opts.origin).href;
        if(opts.method==="GET" && active.wire.length===0) {
          active.gets.push(dst);
          const headers=new u.Headers(opts.headers);
          assert.equal(headers.get("authorization"),null);assert.equal(opts.body,null);
          assert.equal(headers.get("accept"),"application/json");
          assert.equal(headers.get("mcp-protocol-version"),"2025-11-25");
          const r=active.resourceMap.get(dst)??active.metadataMap.get(dst);
          assert.ok(r,"unexpected metadata URL "+dst);
          if(r.typeError) throw new TypeError("synthetic discovery read failure");
          return {statusCode:r.status,data:typeof r.body==="string"?r.body:JSON.stringify(r.body??{})};
        }
        const body=opts.body==null?null:String(opts.body);
        active.wire.push([dst,opts.method,new u.Headers(opts.headers).get("authorization"),body]);
        if(active.wire.length===1) {
          assert.equal(opts.method,"POST");
          const form=new URLSearchParams(body);
          assert.equal(form.get("grant_type"),"refresh_token");
          active.posts.push([dst,form.get("resource"),form.get("refresh_token")]);
          if(active.redirect) return {statusCode:active.redirect,data:"",responseOptions:{headers:{location:"/continued"}}};
        }
        return {statusCode:200,data:JSON.stringify({access_token:"issued",token_type:"Bearer"})};
      } catch (error) {
        if (error instanceof assert.AssertionError) active.fixtureError=error;
        throw error;
      }
    }).persist();
  }
  let comparisons=0,gets=0,posts=0,hops=0;
  try {
    for(const [i,test] of catalog.entries()) {
      const {start,resourceMap,metadataMap,cache}=setup(test);
      const raw=new Set([serverOrigin+"/",serverOrigin+"/token",issuer,issuerOrigin+"/token",start.href,custom,hint]);
      for(const r of resourceMap.values()) if(r.doc) raw.add(r.doc.resource);
      for(const r of metadataMap.values()) if(r.doc) {raw.add(r.doc.issuer);raw.add(r.doc.token_endpoint);}
      raw.add(baseResource.resource);
      const prefix="d"+i;
      let parse="none";
      for(const s of raw) parse="if s = "+str(s)+" then some "+urlTerm(s)+" else "+parse;
      lines.push("private def "+prefix+"parse : Parse := fun s => "+parse);
      lines.push("private def "+prefix+" := discover "+prefix+"parse "+urlTerm(start.href)+" "+
        opt(test.hint,urlTerm)+" "+opt(test.configured,urlTerm)+" "+opt(cache,infoTerm)+" "+
        replies(resourceMap,resTerm)+" "+replies(metadataMap,metaTerm));
      const pair=[];
      for(const [sample,grant] of ["fixture-a","fixture + b"].entries()) {
        active={gets:[],posts:[],wire:[],redirect:test.redirect,resourceMap,metadataMap};
        resolved=undefined;
        const provider=new McpOAuthProvider({serverUrl:start.href,clientMetadata:{},clientId:"fixture",clientSecret:test.auth?"test secret":undefined,redirectUrl:"http://localhost/cb"});
        await provider.saveTokens({access_token:"fixture",refresh_token:grant,token_type:"Bearer"});
        if(cache) await provider.saveDiscoveryState(cache);
        const saveDiscovery=provider.saveDiscoveryState.bind(provider);
        provider.saveDiscoveryState=async state=>{resolved=state;await saveDiscovery(state);};
        let failure;
        try {
          await authorizeMcp(provider,{serverUrl:start.href,refreshOnly:true,resourceMetadataUrl:test.hint&&new URL(test.hint),
            authorizationServerMetadataUrl:test.configured&&new URL(test.configured),
            fetch:(url,init)=>u.fetch(url,{...init,dispatcher:mock})});
        } catch(e) {failure=e;}
        if(active.fixtureError) throw active.fixtureError;
        if(failure) {
          assert.ok(failure instanceof errors.OAuthInsecureEndpointError || failure instanceof errors.OAuthIssuerMismatchError || failure instanceof TypeError ||
            /HTTP |Protected resource |Invalid response_types_supported/.test(failure.message),String(failure));
        }
        assert.equal(active.posts.length,failure?0:1);
        const [entry]=active.posts;
        const expected=entry?"(some ⟨"+urlTerm(entry[0])+","+opt(entry[1],str)+","+str(entry[2])+"⟩)":"none";
        const request=prefix+"req"+sample;
        lines.push("private def "+request+" := post "+prefix+"parse "+urlTerm(start.href)+" "+prefix+".value (some "+str(grant)+")");
        lines.push("#guard "+prefix+".value == "+opt(resolved,infoTerm));
        lines.push("#guard "+prefix+".gets == "+arr(active.gets,str),
          "#guard "+request+" == "+expected);
        const client='(⟨"fixture",'+(test.auth?'some "test secret"':'none')+',none⟩ : Client)';
        const chain=test.redirect?"[⟨"+test.redirect+",some "+target(tokenOrigin+"/continued")+"⟩]":"[]";
        const wire=arr(active.wire,([dst,method,header,body])=>"⟨"+target(dst)+","+str(method)+","+opt(header,str)+","+opt(body,str)+"⟩");
        lines.push("#guard ("+request+".toList.flatMap (fun q => selectedWire q "+client+" (("+prefix+".value.map methods).getD []) "+chain+")) == "+wire);
        hops+=active.wire.length;
        comparisons+=4;gets+=active.gets.length;posts+=active.posts.length;
        pair.push([active.gets,entry?.slice(0,2),active.wire.map(([dst,method])=>[dst,method])]);
      }
      assert.deepEqual(pair[0],pair[1]);
    }
  } finally {await mock.close();}
  fs.writeFileSync(path.join(out,"PiMcpDiscoveryObservations.lean"),lines.join("\n")+"\n");
  console.log(catalog.length+" paired discovery scenarios; "+gets+" metadata dispatches; "+posts+" initial refresh POSTs; "+hops+" token-transport dispatches; "+
    comparisons+" Lean comparisons");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
