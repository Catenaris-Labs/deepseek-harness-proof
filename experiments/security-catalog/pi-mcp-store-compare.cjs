// Real synchronous file backend and proper-lockfile, always in a fresh temporary agent directory.
const fs=require("node:fs"),os=require("node:os"),path=require("node:path"),assert=require("node:assert/strict");
const [compiler,pi,out]=process.argv.slice(2);
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,pi);
const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const core=file("coding-agent/src/core/auth-storage.ts"),mod=file("coding-agent/src/extensions/mcp/oauth.ts");
const rawAuth=file("mcp/src/oauth/auth-provider.ts"),naming=file("mcp/src/naming.ts");
const functions=(tree,names,bindings={})=>load(declarations(tree,names),"{"+names.join(",")+"}",bindings);
const klass=(tree,n,bindings)=>load(only(tree,x=>ts.isClassDeclaration(x)&&x.name.text===n).getText(),n,bindings);
const lockfile=require(require("./pi-lock-dependency.cjs")(pi));
const agentDir=fs.mkdtempSync(path.join(os.tmpdir(),"pi-mcp-store-")),filename=path.join(agentDir,"mcp-auth.json");
const getAgentDir=()=>agentDir,ns=functions(naming,["mcpNamespace"]);
const {parseStates,serializeStates,storeKeys}=functions(mod,["parseStates","serializeStates","storeKeys"],ns);
let writes=0;
const Backend=klass(core,"FileAuthStorageBackend",{...fs,dirname:path.dirname,join:path.join,normalizePath:path.normalize,
  lockfile,getAgentDir,...functions(core,["AUTH_FILE_WRITE_OPTIONS","MAX_EPERM_RETRIES","getRetryableLockErrorCode"]),
  writeFileSync:(...args)=>{writes++;return fs.writeFileSync(...args);}});
const Store=klass(mod,"McpOAuthCredentialStore",{storeKeys,parseStates,serializeStates,FileAuthStorageBackend:Backend,
  join:path.join,getAgentDir,mkdirSync:fs.mkdirSync,createHash:require("node:crypto").createHash,lockfile,
  ...functions(mod,["REFRESH_LOCK_STALE_MS","REFRESH_LOCK_WAIT_MS","REFRESH_LOCK_RETRY_MS"])});
const store=new Store(), str=JSON.stringify, list=(vs,f)=>"["+vs.map(f).join(",")+"]";
function val(v){
  if(v===undefined)return ".undef";if(v===null)return ".null";
  if(typeof v==="string")return "(.str "+str(v)+")";
  if(typeof v==="boolean")return "(.bool "+v+")";
  if(typeof v==="number")return "(.num ("+v+"))";
  if(Array.isArray(v))return "(.arr "+list(v,val)+")";
  return "(.obj "+list(Object.entries(v),([k,x])=>"("+str(k)+","+val(x)+")")+")";
}
const stateTerm=rows=>Object.entries(rows).reduce((d,[k,v])=>"(set "+d+" "+str(k)+" "+val(v)+")","empty");
const a=["alpha","https://STORE.invalid:443/mcp"],b=["beta",a[1]],c=["alpha","https://store.invalid/another?q=2"];
const k=([n,u])=>"(keys "+str(n)+" "+str(new URL(u).href)+")";
const {key:ka,legacyKey:old}=storeKeys(...a),{key:kb}=storeKeys(...b),{key:kc,legacyKey:other}=storeKeys(...c);
const fields=[ka,kb,kc,old,other,"unrelated"];
const record=id=>({tokens:{access_token:"sample-"+id,refresh_token:"refresh-"+id},clientInformation:{client_id:id}});
const lines=["import PiMcpOAuthStore","open HarnessSecurity.PiMcpOAuthStore HarnessSecurity.PiBody",
  "private def obs (v : Value) := (present v,v.json)"];
const guard=term=>lines.push("#guard "+term);
let steps=0,cases=0;
const fixtures=[
  {initial:{[old]:record("legacy")},seq:[[a,"tokens"],[b,"tokens"],[b,"load"],[a,"load"],[b,"remove"],[a,"tokens"]]},
  {initial:{[ka]:record("named"),[old]:record("prior")},seq:[[a,"load"],[a,"remove"],[b,"load"],[a,"remove"],[b,"tokens"]]},
  {initial:{},seq:[[a,"save",record("a")],[b,"save",record("b")],[c,"save",record("path")],[a,"remove"],[c,"load"],[b,"load"]]},
  {initial:{[old]:record("prior")},seq:[[b,"remove"],[a,"load"],[a,"remove"]]},
];
for(const own of [undefined,null,false,"",0,{},[],record("named")])for(const prior of [null,false,record("legacy")]){
  for(const action of ["tokens","load","remove"])fixtures.push({initial:{[ka]:own,[old]:prior},seq:[[a,action],[a,"tokens"],[b,"load"]]});
}
function histories(){
  for(const {initial,seq} of fixtures){
    const state={unrelated:{retained:"stable"},...initial};
    fs.writeFileSync(filename,JSON.stringify(state),{mode:0o600});
    const prefix="f"+cases++,d=prefix+"d";let disk=d,claimed=0;
    lines.push("private def "+disk+" : Disk := "+stateTerm(JSON.parse(JSON.stringify(state))));
    const hist=[];
    for(const [target,op,arg] of seq){
      const handle=store.forServer(...target),before=JSON.parse(fs.readFileSync(filename)),last=writes;
      const observed=op==="tokens"?store.tokens(...target):op==="remove"?store.remove(...target):handle[op](arg);
      const after=JSON.parse(fs.readFileSync(filename)),key=storeKeys(...target);
      if(op==="load" && key.legacyKey===old && before[old] && !Object.hasOwn(after,old))claimed++;
      const tag="t"+steps++,tx="⟨"+k(target)+","+(op==="save"?".save "+val(arg):"."+op)+"⟩";
      lines.push("private def "+tag+" : Tx := "+tx);
      guard("obs (plan "+tag+" "+disk+").1 == obs "+val(observed));
      guard("(plan "+tag+" "+disk+").2.writes == "+(writes>last));
      assert.equal(writes-last,writes>last?1:0);
      const nextDisk=tag+"d";
      lines.push("private def "+nextDisk+" := next "+tag+" "+disk);
      guard("("+list(fields,str)+").map (fun s => obs ("+nextDisk+" s)) == "+list(fields,x=>"obs "+val(after[x])));
      assert.ok(Object.keys(after).every(x=>fields.includes(x)));hist.push(tag);disk=nextDisk;
    }
    guard("claims "+str(old)+" "+d+" "+list(hist,x=>x)+" == "+claimed);
  }
}
function isolatedAccounts(){
  const leftDisk={[ka]:record("mine"),[kb]:record("left")};
  const rightDisk={[ka]:record("mine"),[kb]:record("right"),[other]:record("different-url")};
  const choices=[["load"],["tokens"],["save",record("new")],["remove"]];
  const actTerm=([op,v])=>op==="save"?".save "+val(v):"."+op;
  const txTerm=([who,...op])=>"(⟨"+k(who)+","+actTerm(op)+"⟩ : Tx)";
  function invoke([who,op,v]){
    const h=store.forServer(...who);
    return op==="remove"||op==="tokens"?store[op](...who):h[op](v);
  }
  for(let j=0;j<choices.length;j++){
    const rounds=choices.map((_,i)=>({
      left:[[b,"save",record("background-"+i)],[b,...choices[i]]],
      right:[[c,...choices[(i+j)%4]],[b,"remove"],[c,"tokens"]],
      local:choices[(j+i)%4]
    }));
    const r="rounds"+j;
    lines.push("private def "+r+" : List Round := "+list(rounds,x=>
      "⟨(fun side => if side then "+list(x.right,txTerm)+" else "+list(x.left,txTerm)+"),"+actTerm(x.local)+"⟩"));
    const results=[];
    for(const side of [false,true]){
      const initial=side?rightDisk:leftDisk;
      fs.writeFileSync(filename,JSON.stringify(initial));
      const observed=[];
      for(const x of rounds){
        for(const call of side?x.right:x.left)invoke(call);
        const before=writes,result=invoke([a,...x.local]);
        observed.push([result,writes>before]);
      }
      guard("(observeRounds "+side+" "+k(a)+" "+stateTerm(initial)+" "+r+
        ").map (fun p => (obs p.1,p.2)) == "+list(observed,([x,w])=>"(obs "+val(x)+","+w+")"));
      results.push(observed);
    }
    assert.deepEqual(...results);
  }
}
// Only the authorization-server exchange is substituted. The connection,
// token reader, refresh lock, named file store and HTTP header builder are stock.
async function connections(){
  const clock=100000, runtime=file("coding-agent/src/extensions/mcp/runtime.ts"),wire=file("mcp/src/transports/streamable-http.ts");
  const rpc=functions(file("mcp/src/protocol/jsonrpc.ts"),["isObject","isJsonRpcId","isJsonRpcRequest","McpAbortError"]);
  const rt=functions(runtime,["usesOAuth"]);
  let context;
  const Transport=klass(wire,"StreamableHttpTransport",{...rpc,...functions(wire,["discard","needsAuthorization"]),
    TransportEvents:class {emitClose(){}},globalThis:{fetch:async(url,init)=>{
      context.sent.push([url.href,init.headers.get("Authorization")]);
      return new Response(null,{status:202});
    }}});
  const {createDefaultTransport}=functions(runtime,["createDefaultTransport"],{StreamableHttpTransport:Transport,
    resolveHeadersOrThrow:v=>v});
  const {createMcpAuthProvider:createAuthProvider}=functions(rawAuth,["REFRESH_SKEW_MS","createMcpAuthProvider"],{
    Date:{now:()=>clock},McpOAuthAuthorizationRequiredError:Error,
    refreshStoredTokens:async client=>{
      context.exchanges++;
      if(context.test.result==="failure")throw Error("synthetic exchange unavailable");
      if(context.test.result==="redirect")return "REDIRECT";
      client.store.save(record("renewed"));
      return "AUTHORIZED";
    }});
  const {createMcpAuthProvider}=functions(mod,["PI_CLIENT_METADATA_DOCUMENTS","PI_CLIENT","piSettings","createMcpAuthProvider"],
    {APP_NAME:"pi",isClientMetadataDocumentCallback:()=>true,createAuthProvider});
  const Conn=klass(runtime,"McpServerConnection",{...rt,createMcpAuthProvider:opts=>{
    const provider=createMcpAuthProvider(opts);
    return {...provider,token:async()=>{const token=await provider.token();context.tokens.push(token);return token;}};
  }});
  const scenarios=[
    {},{delta:30001},{delta:30000},{delta:29999},{delta:-100,noRefresh:true},{delta:0,result:"failure"},
    {delta:0,result:"redirect"},{delta:0,concurrent:"renew"},{delta:0,concurrent:"remove"},{delta:0,concurrent:"no-refresh"},
    {delta:-1,result:"failure",final:"external"},{delta:0,final:"removed"},
    {empty:true},{missing:true},{delta:30000,result:"success",legacy:true},
    {delta:30001,legacy:true},{delta:0,noRefresh:true,legacy:true},
  ];
  for(const [index,test] of scenarios.entries()){
    const value=record("initial");
    if(test.delta!==undefined)value.tokensExpireAt=clock+test.delta;
    if(test.noRefresh)delete value.tokens.refresh_token;
    if(test.empty)value.tokens.access_token="";
    const states=test.missing?{}:{[test.legacy?old:ka]:value};
    fs.writeFileSync(filename,JSON.stringify(states));
    context={test,reads:[],tokens:[],sent:[],exchanges:0,locks:0};
    const credentials={forServer(name,url){
      assert.equal(name,a[0]);assert.equal(url,a[1]);
      const handle=store.forServer(name,url);
      return {...handle,load:()=>{
        if(context.reads.length===2&&test.final==="external")handle.save(record("external"));
        if(context.reads.length===2&&test.final==="removed")store.remove(name,url);
        context.reads.push(JSON.parse(fs.readFileSync(filename)));
        return handle.load();
      },withRefreshLock:fn=>handle.withRefreshLock(async()=>{
        context.locks++;
        if(test.concurrent==="renew")handle.save(record("elsewhere"));
        if(test.concurrent==="remove")store.remove(name,url);
        if(test.concurrent==="no-refresh")handle.save({tokens:{access_token:"sample-initial"}});
        return fn();
      })};
    }};
    const entry={name:a[0],config:{url:a[1]},scope:"global",source:"fixture"};
    const connection=new Conn({entry,credentials,cwd:agentDir});
    const tr=createDefaultTransport(entry,agentDir,connection.authProvider);
    await tr.start();
    const msg={jsonrpc:"2.0",method:"notifications/progress"};
    await tr.send(msg);
    assert.equal(context.tokens.length,1);assert.equal(context.sent.length,1);
    const slow=!test.missing&&!test.noRefresh&&test.delta!==undefined&&test.delta<=30000;
    assert.equal(context.reads.length,slow?3:1);
    assert.equal(context.locks,slow?1:0);assert.equal(context.exchanges,slow&&!test.concurrent?1:0);
    const [dest,auth]=context.sent[0],href=new URL(a[1]).href;
    assert.equal(dest,href);
    const first="(some "+stateTerm(context.reads[0])+")",last=slow?"(some "+stateTerm(context.reads.at(-1))+")":"none";
    const middle=slow?"(some "+stateTerm(context.reads[1])+")":"none";
    guard("proactiveExchange "+k(a)+" (fun _ => 0) (Float.ofInt "+clock+") "+stateTerm(context.reads[0])+" "+middle+" == "+(context.exchanges>0));
    const call=[k(a),"(fun _ => 0)","(Float.ofInt "+clock+")",first,last].join(" ");
    const material=context.tokens[0];
    guard("obs (access "+call+") == obs "+val(material));
    const prefix="wire"+index;
    lines.push("private def "+prefix+" : List HarnessSecurity.PiRedirect.Hop := oauthHops "+
      str(a[0])+" "+str(href)+' (fun s => if s = '+str(href)+' then some ⟨⟨"https:","store.invalid",""⟩,"/mcp"⟩ else none) '+
      ["(fun _ => 0)","(Float.ofInt "+clock+")",first,last,"(some "+str(JSON.stringify(msg))+")","[]"].join(" "));
    const expected=auth?'[(⟨⟨"https:","store.invalid",""⟩,"/mcp"⟩,'+str(auth)+')]':"[]";
    guard("HarnessSecurity.PiMcpRedirect.disclosed "+prefix+" == "+expected);
  }
  return scenarios.length;
}
async function main(){
  histories();
  isolatedAccounts();
  const connectionCount=await connections();
  await require("./pi-mcp-refresh-compare.cjs")({file,functions,klass,store,filename,server:a,key:ka,legacy:old,out,val,stateTerm});
  await require("./pi-mcp-client-auth-compare.cjs")({pi,file,functions,klass,store,filename,server:a,key:ka,out,stateTerm});
  for(const [name,url] of [a,b,c,["sales-team",a[1]],["sales_team",a[1]],["alpha","https://store.invalid/mcp?x=1#memo"]]){
    const r=storeKeys(name,url);
    guard(k([name,url])+" == (⟨"+str(r.key)+","+str(r.legacyKey)+"⟩ : Keys)");
  }
  fs.writeFileSync(path.join(out,"PiMcpStoreObservations.lean"),lines.join("\n")+"\n");
  console.log(cases+" file histories; "+steps+" store calls; 4 paired schedules; "+connectionCount+" OAuth connections; "+lines.filter(l=>l.startsWith("#guard")).length+" Lean comparisons");
}
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>fs.rmSync(agentDir,{recursive:true,force:true}));
