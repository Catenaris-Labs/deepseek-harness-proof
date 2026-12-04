// Exercise the login dialog through Models, the token provider and the default
// file backend. External OAuth replies, filesystem primitives and locks are local
// substitutes; provider validation, JSON serialization and error handling run.
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const {file, declarations, load, methods} = require("./source-fixture.cjs")(compiler,pi);
const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {oracle} = require("./oracle.cjs");
const checks = oracle(out,"PiGrantObservations","PiGrant",[
  "open PiGrant",
  'def errorText : Except String Grant → String | .error e => e | .ok _ => ""',
  'def viewRow : View → Array String | .back => #["back"] | .finish => #["finish"] | .show s => #["error",s]',
  'def diskRow (g : StoredGrant) := #[g.kind,g.access,g.refresh,g.client,(g.expiryBits.map toString).getD "null"] ++ g.scopes.toArray',
  'def oldDoc : String → Option (Array String) := fun k => if k = "other" then some #["untouched"] else none',
]);
const token=file("ai/src/auth/oauth/openai-chatgpt.ts"), auth=file("coding-agent/src/core/auth-storage.ts");
const ui=file("coding-agent/src/modes/interactive/interactive-mode.ts"), rt=file("coding-agent/src/core/model-runtime.ts");
const models=file("ai/src/models.ts");
const cls=(tree,name)=>only(tree,n=>ts.isClassDeclaration(n)&&n.name?.text===name);
const ctor=(tree,name,bindings={})=>load(cls(tree,name).getText(),name,bindings);
const pieces=(tree,names,bindings={})=>load(declarations(tree,names),"({"+names.join(",")+"})",bindings);
const abort=pieces(file("ai/src/utils/abort.ts"),["operationSignal","abortReason","raceWithAbortSignal"]);
const diagnostic=pieces(file("ai/src/utils/diagnostics.ts"),["formatThrownValue"]);
const errors=file("ai/src/utils/models-error.ts");
const ModelsError=ctor(errors,"ModelsError",pieces(errors,["withCauseDetail"],diagnostic));
const CredentialSynchronizationError=ctor(rt,"CredentialSynchronizationError");
const Credentials=ctor(file("coding-agent/src/core/runtime-credentials.ts"),"RuntimeCredentials");
const Store=methods(cls(auth,"AuthStorage"),["modify","parseStorageData","updateReadState"],{stripBom:s=>s});
const Models=methods(cls(models,"ModelsImpl"),["login"],{...abort,ModelsError});
const Runtime=methods(cls(rt,"ModelRuntime"),["login","enqueueCredentialOperation","synchronizeCredentialState"],
  {...abort,CredentialSynchronizationError});
const info={provider:"openai",name:"OpenAI",client:"issued client",now:1700000000000};
const good={access_token:"dummy-access",refresh_token:"dummy-refresh",id_token:"dummy-id",scope:"chatgpt.tokens.use.direct",expires_in:3600};
const term=s=>"(String.ofList ["+Array.from(s,c=>"Char.ofNat "+c.codePointAt(0)).join(",")+"])";
const opt=s=>typeof s==="string"?"(some "+term(s)+")":"none";
const bits=x=>{const b=Buffer.alloc(8);b.writeDoubleLE(x);return b.readBigUInt64LE().toString();};
const float=x=>"(Float.ofBits "+bits(x)+")";
const fields=v=>"⟨"+[v.id_token,v.access_token,v.refresh_token,v.scope].map(opt).join(",")+","+
  (typeof v.expires_in==="number"?"some "+float(v.expires_in):"none")+"⟩";
const now=float(info.now);
async function run(reply, stage="completed", detail=" fixture detail ", callerAbort=false) {
  let line, view, attempted, returned=false,releaseCount=0,compromise;
  const controller=new AbortController();
  const prior={other:{note:"untouched"},openai:{type:"api_key",key:"replaced"}};
  const options=load(declarations(auth,["AUTH_FILE_WRITE_OPTIONS"]),"AUTH_FILE_WRITE_OPTIONS");
  const backend=new (methods(cls(auth,"FileAuthStorageBackend"),
    ["ensureParentDir","ensureFileExists","acquireLockAsync","withLockAsync"],{
      dirname:()=>"fixture",existsSync:()=>true,AUTH_FILE_WRITE_OPTIONS:options,
      lockfile:{lock:async (_,opts)=>{
        compromise=opts.onCompromised;
        if(stage==="earlyLock")compromise(Error(detail));
        return async()=>{releaseCount++;};
      }},
      readFileSync(){
        if(stage==="beforeWrite")throw Error(detail);
        if(stage==="compromised" || stage==="compromisedAbort")compromise(Error(detail));
        if(stage==="aborted" || stage==="compromisedAbort")controller.abort(Error("fixture stopped"));
        return JSON.stringify(prior);
      },
      writeFileSync(path,content,opts){
        assert.equal(path,"fixture/auth.json");assert.equal(opts.mode,0o600);assert.equal(opts.encoding,"utf-8");
        assert.equal(attempted,undefined);attempted=JSON.parse(content);
        if(stage==="writingFailed")throw Error(detail);
        returned=true;
        if(stage==="afterWriteFailed")compromise(Error(detail));
      },
    }))();
  backend.authPath="fixture/auth.json";
  const store=Object.assign(new Store(),{storage:backend,readState:{data:{}}});
  if(stage==="cacheFailed")store.updateReadState=()=>{throw Error(detail);};
  const signal=controller.signal;
  const handler=async()=>{
    if(callerAbort)controller.abort(Error("fixture closed"));
    if(reply.kind==="thrown")throw Error(reply.message);
    if(reply.kind==="http")return {ok:false,status:reply.status,statusText:reply.label,
      text:async()=>{if(reply.text===undefined)throw Error("read interrupted");return reply.text;}};
    return {ok:true,json:async()=>{if(reply.kind==="parse")throw SyntaxError(reply.message);return reply.value;}};
  };
  const tokenNames=["UUID_PATTERN","AUTHORIZE_URL","DYNAMIC_CLIENT_ID","AGENT_NAME_HINT","RESOURCE","CALLBACK_PORT","CALLBACK_PATH",
    "REDIRECT_URI","TOKEN_URL","DIRECT_TOKEN_SCOPE","SCOPE","EXPIRY_MARGIN_MS","requestToken","requireTokenString","credentialFromTokenResponse",
    "exchangeAuthorizationCode","refreshAccessToken","agentHostId","loginOpenAIChatGPT"];
  const api=pieces(token,tokenNames,{
    fetch:handler,Date:{now:()=>info.now},randomValue:()=>"dummy",generatePKCE:async()=>({verifier:"dummy",challenge:"dummy"}),
    startCallbackServer:async()=>({result:Promise.resolve({code:"dummy",clientId:info.client}),
      server:{close(){},closeAllConnections(){}}}),
  });
  const lazy=pieces(file("ai/src/auth/helpers.ts"),["lazyOAuth"]);
  const provider=pieces(file("ai/src/providers/openai.ts"),["openaiProvider"],{
    createProvider: x=>x, envApiKeyAuth:()=>({}), ...lazy, loadOpenAIChatGPTOAuth:async()=>({login:api.loginOpenAIChatGPT}),
    OPENAI_MODELS:{},OPENAI_CLASSIFIER_MODELS:{},openAIResponsesApi:()=>({}),openAIDecisionsApi:()=>({}),
  }).openaiProvider();
  assert.equal(provider.id,info.provider);assert.equal(provider.name,info.name);
  const runtime=Object.assign(new Runtime(),{credentialOperations:new Map(),compositionErrors:new Map(),
    recomposeProvider(){if(stage==="syncingFailed")throw Error(detail);},updateModelSnapshot(){},refreshProviderAvailability:async()=>{},
    models:Object.assign(new Models(),{providers:new Map([[provider.id,provider]]),
      credentials:new Credentials(store),refresh:async()=>({aborted:false,errors:new Map()})})});
  class Dialog {constructor(){this.signal=signal;}}
  const Mode=methods(cls(ui,"InteractiveMode"),["loginProvider","showLoginDialog","showError"],{
    Spacer:class {}, ThemedText:class {constructor(render){line=render();}}, theme:{fg:(role,t)=>{assert.equal(role,"error");return t;}},
    LoginDialogComponent:Dialog,CredentialSynchronizationError,RADIUS_PROVIDER_ID:"radius"});
  const mode=Object.assign(new Mode(),{session:{modelRuntime:runtime},editorContainer:{clear(){},addChild(){}},
    ui:{setFocus(){},requestRender(){}},programStatus:{setBlocked(){}},showAuthPrompt:()=>new Promise(()=>{}),
    notifyAuthDialog(){},settingsManager:{getOrCreateDeviceId:()=>"00000000-0000-0000-0000-000000000000"},
    chatContainer:{addChild(){}},completeProviderAuthentication:async()=>{view=["finish"];}});
  await mode.showLoginDialog(info.provider,info.name,()=>{view=["back"];});
  if(line!==undefined){assert.ok(line.startsWith("Error: "));view=["error",line.slice("Error: ".length)];}
  assert.ok(view);
  let response;
  if(reply.kind==="http")response="(.http "+reply.status+" "+term(reply.label)+" "+opt(reply.text)+")";
  else if(["thrown","parse"].includes(reply.kind))response="(.thrown "+term(reply.message)+")";
  else if(!reply.value||typeof reply.value!=="object"||Array.isArray(reply.value))response=".nonObject";
  else response="(.object "+fields(reply.value)+")";
  const why="some "+term(detail||"Error");
  const cond={
    earlyLock:"afterLock := {compromised := "+why+"}",
    beforeWrite:"prepareError := "+why,
    compromised:"beforeWrite := {compromised := "+why+"}",
    aborted:'beforeWrite := {aborted := some "fixture stopped"}, abortAtCatch := some "fixture stopped"',
    compromisedAbort:'beforeWrite := {compromised := '+why+', aborted := some "fixture stopped"}, abortAtCatch := some "fixture stopped"',
    writingFailed:"writeError := "+why,
    afterWriteFailed:"afterWriteCompromised := "+why,
    cacheFailed:"cacheError := "+why,
    syncingFailed:"syncFailed := true", completed:"",
  };
  assert.ok(Object.hasOwn(cond,stage));
  const s="(stageOf ({"+cond[stage]+"} : IORead))";
  const winner=callerAbort?'(.caller "fixture closed")':"(.provider false)";
  const runTerm='(login "openai" "OpenAI" '+term(info.client)+" "+now+" "+response+" "+s+" "+winner+")";
  checks.observe("viewRow "+runTerm+".view",view);
  checks.observe("(line "+runTerm+".view).toList.toArray",line===undefined?[]:[line]);
  checks.observe(runTerm+".writeReturned",returned);
  checks.observe(runTerm+".writeArg.isSome",attempted!==undefined);
  if(attempted){
    assert.equal(releaseCount,1);assert.deepEqual(attempted.other,prior.other);
    const g=attempted.openai;
    assert.deepEqual(Object.keys(g),["type","access","refresh","expires","clientId","scopes"]);
    const doc='(document oldDoc diskRow "openai" '+runTerm+')';
    checks.observe('('+doc+'.bind (fun f => f "openai")).getD #[]',
      [g.type,g.access,g.refresh,g.clientId,g.expires===null?"null":bits(g.expires),...g.scopes]);
    checks.observe('('+doc+'.bind (fun f => f "other")).getD #[]',[attempted.other.note]);
  }
  if(reply.kind==="json" && !callerAbort && stage==="completed"){
    let value;
    try{value=await api.refreshAccessToken({clientId:info.client,refresh:"old"},signal);}
    catch(e){value=e;}
    const dec='(decode false '+term(info.client)+" "+now+" "+response+")";
    if(value instanceof Error)checks.observe('errorText '+dec,value.message);
    else checks.observe('('+dec+'.toOption.map (fun g => diskRow (disk g))).getD #[]',
      [value.type,value.access,value.refresh,value.clientId,Number.isFinite(value.expires)?bits(value.expires):"null",...value.scopes]);
  }
}
(async()=>{
  for(const edit of [{},{id_token:""},{id_token:null},{access_token:false},{refresh_token:"\u00a0"},
    {scope:""},{scope:"ordinary"},{scope:"\tother\ufeffchatgpt.tokens.use.direct other "},
    {expires_in:null},{expires_in:0},{expires_in:-1},{expires_in:1.25},{expires_in:1e308},
    {access_token:" a ",refresh_token:" r ",id_token:"another",profile:"ignored"}])await run({kind:"json",value:{...good,...edit}});
  for(const value of [null,[],17,"text",{}])await run({kind:"json",value});
  for(const stage of ["earlyLock","beforeWrite","compromised","aborted","compromisedAbort","writingFailed","afterWriteFailed","cacheFailed","syncingFailed"]) {
    for(const detail of [" fixture detail ","", "openai"])await run({kind:"json",value:good},stage,detail);
  }
  for(const text of [undefined,"","service unavailable"," "])await run({kind:"http",status:400,label:"Bad Request",text});
  for(const message of ["Login cancelled","network unavailable"])await run({kind:"thrown",message});
  await run({kind:"parse",message:"unreadable JSON"});
  await run({kind:"json",value:good},"completed","",true);
  console.log("Pi grant validation, credential writes and login dialog observations:",checks.write());
})().catch(e=>{console.error(e);process.exitCode=1;});
