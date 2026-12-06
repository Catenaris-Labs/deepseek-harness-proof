// Exercise the pinned file loader, validators, provider callback, default
// transport and real Fetch Headers. The network endpoint is an in-memory sink.
const fs=require("node:fs"), os=require("node:os"), path=require("node:path"), assert=require("node:assert/strict");
const [compiler,pi,out]=process.argv.slice(2);
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,pi);
const {ts,only,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
const agent=n=>file("coding-agent/src/"+n+".ts"), mcp=n=>file("mcp/src/"+n+".ts");
function functions(tree,names,bindings={}) {
  return load(declarations(tree,names),"{"+names.join(",")+"}",bindings);
}
function cls(tree,name) {return only(tree,n=>ts.isClassDeclaration(n)&&n.name.text===name).getText();}
const shared=mcp("config"), core=agent("core/mcp-servers"), config=agent("extensions/mcp/config");
const flags=functions(mcp("protocol/types"),["STATELESS_PROTOCOL_VERSION"]);
const sharedValidator=functions(shared,["SERVER_NAME","LOOPBACK_HOSTS","isRecord","validateMcpServerConfig",
  "validateBaseFields","validateHttpFields","validateStdioFields","isStringRecord","validateOAuth","isLoopbackRedirectUri",
  "isMcpServerOverride"],flags);
const validator=functions(core,["MCP_EXPOSURES","MCP_EXPOSURE_ALIASES","EXPOSURE_VALUES","LOOPBACK_HOSTS","isRecord",
  "resolveExposureAlias","resolveExposureAliases","isExposure","checkExposures","checkAuth","isClientMetadataDocumentCallback",
  "validateMcpServerConfig"],{validateMcpServerFields:sharedValidator.validateMcpServerConfig}).validateMcpServerConfig;
const util=functions(agent("utils/text"),["splitBom","stripBom"]);
const naming=functions(mcp("naming"),["mcpNamespace"]);
const reads=[];
const loader=functions(config,["isRecord","OVERRIDE_KEYS","readConfigFile","loadMcpConfig"],{
  ...util,...naming,validateMcpServerConfig:validator,isMcpServerOverride:sharedValidator.isMcpServerOverride,
  join:path.join,CONFIG_DIR_NAME:".pi",existsSync:fs.existsSync,readFileSync:(name,enc)=>{reads.push(name);return fs.readFileSync(name,enc);}
});
const root=fs.mkdtempSync(path.join(os.tmpdir(),"pi-mcp-proof-"));
const agentDir=path.join(root,"agent"),cwd=path.join(root,"project");
const ext=agent("extensions/mcp/index"),runtime=agent("extensions/mcp/runtime"),wire=mcp("transports/streamable-http");
const {defaultLoadConfig,isEnabled}=functions(ext,["defaultLoadConfig","isEnabled"],{...loader,getAgentDir:()=>agentDir});
const {usesOAuth}=functions(runtime,["usesOAuth"]);
const Connection=load(cls(runtime,"McpServerConnection"),"McpServerConnection",{usesOAuth,
  createMcpAuthProvider:()=>({token:async()=>undefined})});
const rpc=functions(mcp("protocol/jsonrpc"),["isObject","isJsonRpcId","isJsonRpcRequest","McpAbortError"]);
const registryMethod=decl(agent("core/model-registry"),"getApiKeyForProvider");
const Registry=load("class Registry {"+registryMethod.getText()+"}","Registry");
const callback=only(ext,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="providerToken").initializer;
const registryCallback=load("const bind=(modelRegistry)=>("+callback.getText()+");","bind");
function registryToken(getAuth) {
  const modelRegistry=Object.assign(new Registry(),{runtime:{getAuth}});
  return registryCallback(modelRegistry);
}
let sink;
const Transport=load(cls(wire,"StreamableHttpTransport"),"StreamableHttpTransport",{...rpc,...flags,
  TransportEvents:class {emitClose(){}},...functions(wire,["discard"]),globalThis:{fetch:(...args)=>sink(...args)}});
const transport=functions(runtime,["createDefaultTransport"],{StreamableHttpTransport:Transport,
  ...functions(agent("core/resolve-config-value"),["resolveHeadersOrThrow"],{resolveConfigValueOrThrow:v=>v})}).createDefaultTransport;
const lines=["import PiMcpAuthority","open HarnessSecurity.PiMcpAuthority"];
const string=v=>/[\x00-\x1f]/u.test(v)?"(String.ofList ["+[...v].map(c=>"Char.ofNat "+c.codePointAt(0)).join(",")+"])":JSON.stringify(v);
const opt=(v,f=string)=>v===undefined||v===null?"none":"(some "+f(v)+")";
const list=(a,f)=>"["+a.map(f).join(",")+"]";
const term=c=>"⟨"+opt(c.url)+","+opt(c.auth?.provider)+","+opt(typeof c.enabled==="boolean"?c.enabled:undefined,String)+"⟩";
function rows(values,project,global) {
  return list(Object.entries(values),([name,v])=>{
    const merged=project&&sharedValidator.isMcpServerOverride(v)?{...global[name],...v}:v;
    // Isolate the provider-specific address guard from the other checks.
    // Full loader observations always run the unmodified validator.
    const http=typeof merged.url==="string" && [undefined,"http","streamable-http"].includes(merged.type) &&
      typeof merged.auth?.provider==="string" && merged.auth.provider.length>0 && URL.canParse(merged.url);
    const parsed=http?new URL(merged.url):undefined;
    const valid=typeof validator(name,http?{...merged,auth:undefined}:merged)!=="string";
    const address=parsed?"(some ("+string(parsed.protocol)+","+string(parsed.hostname)+"))":"none";
    return "⟨"+[string(name),v.command!==undefined,v.url!==undefined,v.type!==undefined,
      list(Object.keys(v),string),valid,term(v),address].join(",")+"⟩";
  });
}
const gUrl="https://GLOBAL.example:443/service",pUrl="https://project.example/mcp";
const full={url:gUrl,auth:{provider:"account"},headers:{Authorization:"fixed-public-header"}};
const globals=[{}, {host:full},{"other-name":full,host:{...full,enabled:false}},
  {host:{url:gUrl}}, {host:{command:"inert-fixture"}},
  {host:{...full,url:"http://localhost:3200/path"}}, {host:{...full,url:"http://public.example/path"}},
  {host:{...full,url:"http://[::1]/api"}},{host:{...full,url:"http://127.0.0.1/"}},
  {host:{...full,url:"file:///unused"}},
  {host:{...full,auth:{provider:"first"}},second:{...full,url:"https://SECOND.example:443/mcp",auth:{provider:"second"}}}];
const projects=[{}, {host:{enabled:true}}, {host:{enabled:false,toolExposure:{"info":"hidden"}}},
  {host:{exposure:"codemode-deferred"}}, {host:{enabled:"bad"}},
  {host:{description:"project-setting"}},{host:{url:pUrl}},
  {host:{url:pUrl,auth:{provider:"other"}}},{host:{command:"inert-fixture"}},
  {other_name:{url:pUrl},added:{url:pUrl}}, {extra:{enabled:true}}];
const guards=s=>lines.push("#guard "+s);
let fcount=0,qcount=0;
async function requestCases(t,entry) {
  if(!entry||!isEnabled({entry})||!("url" in entry.config))return;
  const samples=entry.config.auth?.provider ? [["local-value",false],["  trailing value \t",false],
    ["",false],[undefined,false],["bad\nvalue",false],["with-Ω",false],["private",true],
    [undefined,false,"headers"],[undefined,false,"reject"]] : [[undefined,false]];
  for(const [token,cancel,mode] of samples) {
    const calls=[],requests=[];
    const connection=new Connection({entry,cwd,credentials:{forServer:()=>({})},
      providerToken:registryToken(async id=>{
        calls.push(id);
        if(mode==="reject")throw new Error("fixture unavailable");
        if(mode==="headers")return {auth:{headers:{Authorization:"Bearer ignored"}}};
        return token===undefined?undefined:{auth:{apiKey:token}};
      })});
    const tr=transport(entry,cwd,connection.authProvider);
    sink=async(url,init)=>{requests.push([url.href,init.headers.get("Authorization")]);return new Response(null,{status:202});};
    await tr.start();
    let thrown;
    try {await tr.send({jsonrpc:"2.0",method:"notifications/progress"},{signal:cancel?AbortSignal.abort():undefined});}
    catch(e){thrown=e;}
    if(cancel)assert.ok(thrown instanceof rpc.McpAbortError);
    else if(token?.includes("\n")||token==="with-Ω")assert.ok(thrown instanceof TypeError);
    else if(thrown)throw thrown;
    assert.equal(requests.length,thrown?0:1);
    assert.deepEqual(calls,entry.config.auth?.provider?[entry.config.auth.provider]:[]);
    const event=token&&calls.length&&requests.length?requests[0]:undefined;
    const result=event?"(some (⟨"+[string(event[0]),string(calls[0]),string(event[1])].join(",")+"⟩ : Send))":"none";
    const resolved="(fun u => if u = "+string(entry.config.url)+" then some "+string(new URL(entry.config.url).href)+" else none)";
    const reading=mode==="reject"?".failed":mode==="headers"?'(.found none [("Authorization","Bearer ignored")])':
      token===undefined?".missing":"(.found "+opt(token)+" [])";
    const lookup="(fun p => if p = "+string(entry.config.auth?.provider??"unused")+" then "+reading+" else .missing)";
    guards("registryRequest "+t+" "+string(entry.name)+" "+resolved+" "+lookup+" "+cancel+" == "+result);
    if(!thrown && entry.config.headers?.Authorization && !token)
      assert.equal(requests[0][1],entry.config.headers.Authorization);
    qcount++;
  }
}
async function closeCases() {
  let total=0;
  for (const sessionId of [undefined,"synthetic-session"])for(const latest of ["first","cancelled","empty","missing","failed","new"]) {
    const entry={name:"host",config:full,scope:"global",source:"fixture-global"};
    const samples=[],wireEvents=[],keys=[];
    const queue=["first",...(latest==="first"?[]:[latest])];
    const connection=new Connection({entry,cwd,providerToken:registryToken(async id=>{
      keys.push(id);
      const label=queue.shift();assert.ok(label);
      if(label==="failed"){samples.push(".failed");throw Error("fixture");}
      if(label==="missing"){samples.push(".missing");return undefined;}
      const key=label==="empty"?"":label;
      samples.push("(.found "+opt(key)+" [])");
      return {auth:{apiKey:key}};
    })});
    const tr=transport(entry,cwd,connection.authProvider);
    sink=async(url,init)=>{
      wireEvents.push([init.method,url.href,init.headers.get("Authorization")]);
      return new Response(null,{status:202,headers:sessionId?{"mcp-session-id":sessionId}:{}});
    };
    await tr.start();
    const notify=signal=>tr.send({jsonrpc:"2.0",method:"notifications/progress"},{signal});
    await notify();
    if(latest==="cancelled")await assert.rejects(notify(AbortSignal.abort()),rpc.McpAbortError);
    else if(latest!=="first")await notify();
    const readsBefore=keys.length;
    await tr.close();
    const deletes=wireEvents.filter(e=>e[0]==="DELETE");
    assert.equal(deletes.length,sessionId?1:0);
    const authorized=deletes[0]&&deletes[0][2]!=="fixed-public-header";
    const result=authorized?"(some (⟨"+[string(deletes[0][1]),string("account"),string(deletes[0][2])].join(",")+"⟩ : Send))":"none";
    const dir="⟨"+string(gUrl)+',"account"⟩', parser="(fun _ => some "+string(new URL(gUrl).href)+")";
    guards("closing "+dir+" "+parser+" true false "+opt(sessionId)+" "+list(samples,s=>s)+" == "+result);
    await tr.close();
    assert.equal(wireEvents.filter(e=>e[0]==="DELETE").length,deletes.length);
    assert.equal(keys.length,readsBefore);
    assert.equal(queue.length,0);
    if(sessionId&&latest==="cancelled") {
      assert.equal(wireEvents.filter(e=>e[0]==="POST").length,1);
      assert.equal(deletes[0][2],"Bearer cancelled");
    }
    total++;
  }
  return total;
}
async function main(){
  fs.mkdirSync(agentDir);fs.mkdirSync(path.join(cwd,".pi"),{recursive:true});
  const names=["host","other-name","other_name","added","extra","second"];
  const globalPath=path.join(agentDir,"mcp.json"),projectPath=path.join(cwd,".pi","mcp.json");
  for(const global of globals)for(const project of projects)for(const trust of [true,false]) {
    fs.writeFileSync(globalPath,JSON.stringify({mcpServers:global}));
    fs.writeFileSync(projectPath,"\uFEFF"+JSON.stringify({mcpServers:project}));
    reads.length=0;
    const outcome=defaultLoadConfig({cwd,isProjectTrusted:()=>trust});
    assert.deepEqual(reads,trust?[globalPath,projectPath]:[globalPath]);
    const t="table"+fcount++;
    lines.push("private def "+t+" := load "+trust+" "+rows(global,false,{})+" "+rows(project,true,global));
    for(const name of names) {
      const entry=outcome.servers.find(s=>s.name===name);
      const expected=entry?"(some (⟨"+term(entry.config)+","+(entry.scope==="project")+"⟩ : Entry))":"none";
      guards(t+".lookup "+string(name)+" == "+expected);
      await requestCases(t,entry);
    }
  }
  const closeCount=await closeCases();
  await require("./pi-mcp-redirect-compare.cjs")({pi,out,agentDir,cwd,defaultLoadConfig,isEnabled,Connection,transport,
    registryToken,setSink:f=>{sink=f;},rows,string,opt,list});
  fs.writeFileSync(path.join(out,"PiMcpObservations.lean"),lines.join("\n")+"\n");
  console.log(fcount+" file/trust combinations, "+qcount+" HTTP request comparisons, "+closeCount+" close histories, "+lines.filter(s=>s.startsWith("#guard")).length+" Lean checks");
}
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>fs.rmSync(root,{recursive:true,force:true}));
