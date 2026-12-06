// Execute stock Pi commands with synthetic provider data and isolated stdout/stderr.
const fs = require("node:fs"), path = require("node:path"), assert = require("node:assert/strict");
const {Console} = require("node:console");
const {Writable} = require("node:stream");
const [compiler,pi,out] = process.argv.slice(2);
const {file,load,declarations} = require("./source-fixture.cjs")(compiler,pi);
const src = n => file("coding-agent/src/"+n+".ts");
const get = (n,names,bindings={}) => load(declarations(src(n),names),"{"+names.join(",")+"}",bindings);
const cli = get("cli/auth-command",["AUTH_COMMAND_USAGE","AuthCommandError","getAuthCommandUsage","getAuthCommandName","parseAuthCommand",
  "isAuthCommandHelp","validateAuthCommandArgs","getAuthCredential"],{APP_NAME:"pi"});
const argv = get("cli/args",["RESUME_FLAGS","parseArgs","VALID_THINKING_LEVELS","isValidThinkingLevel"]);
const resolver = get("core/model-resolver",["defaultModelPerProvider","splitThinkingSuffix","splitProviderPrefix",
  "resolveModelReference","resolveText","selectReference","fuzzyMatches","selectFuzzy","bestFuzzyMatch","isAlias",
  "buildFallbackModel","resolveCliModel"],argv);
const printing = get("cli/credential-print",["DEFAULT_BEARER_TOKEN_MIN_EXPIRY_MS","resolveCredentialForPrint"],{...cli,...resolver});
const text = s => /[\x00-\x1f]/u.test(s) ? "(String.ofList [" +
  [...s].map(c=>"Char.ofNat "+c.codePointAt(0)).join(",")+"])" : JSON.stringify(s);
const list = xs => "["+xs.join(",")+"]";
const opt = s => s == null ? "none" : "(some "+text(s)+")";
const pairs = xs => list(xs.map(([k,v])=>"("+text(k)+","+text(v)+")"));
const lines = ["import PiAuthDiagnostic","open HarnessSecurity.PiPrint HarnessSecurity.PiAuthDiagnostic"];
const guard = s => lines.push("#guard "+s);
const func = (arg,entries,last) => "(fun "+arg+" => "+entries.map(([key,v])=>"if "+arg+" = "+text(key)+" then "+v+" else ").join("")+last+")";
let diagnosticCount=0;
function observeDiagnostic(term,got,optional=false) {
  const bytes="ByteArray.mk #["+[...got.stderr].join(",")+"]";
  const expected="("+bytes+","+got.exit+")";
  if(optional)guard("("+term+").map Diagnostic.observable == some "+expected);
  else guard("("+term+").observable == "+expected);
  diagnosticCount++;
}
async function run(args,runtime,setupFailed=false,overrides={},writeFailure) {
  const writes=[],chunks=[],proc={stdout:{write(s){
    if(writeFailure)throw writeFailure;
    writes.push(s);
  }}};
  const sink=new Writable({write(chunk,_,done){chunks.push(Buffer.from(chunk));done();}});
  const terminal=new Console({stdout:sink,stderr:sink,colorMode:false});
  const runAuth = get("main",["runAuthCommand"],{...cli,...argv,...printing,APP_NAME:"pi",
    process:proc,console:terminal,chalk:{red:s=>s,dim:s=>s},
    ModelRuntime:{create:async opts=>{assert.equal(opts.allowModelNetwork,false);if(setupFailed)throw Error("setup failed");return runtime;}},...overrides}).runAuthCommand;
  assert.equal(await runAuth(args),true);
  assert.ok(writes.length<=1);
  const stderr=Buffer.concat(chunks);
  return {line:writes[0],error:stderr.toString("utf8"),stderr,exit:proc.exitCode??0};
}
const providers=["alpha","beta","gamma"];
const models=[
  ["alpha","shared","common"],["alpha","thing-20260101","family"],["alpha","thing-latest","family"],
  ["beta","shared","common"],["beta","other","beta model"],["gamma","alpha/shared","gateway"],
].map(([provider,id,name])=>({id,name,provider}));
const history=[
  {rows:[["alpha","api_key"],["beta","api_key"]],auth:{alpha:"a",beta:"b",gamma:"g"}},
  {rows:[["alpha","api_key"],["beta","api_key"]],auth:{alpha:"same",beta:"same"}},
  {rows:[["alpha","oauth"],["beta","api_key"]],auth:{alpha:"oauth-read",beta:"a\nkey"}},
  {rows:[["alpha","api_key"],["alpha","oauth"],["beta","oauth"]],auth:{alpha:"access",beta:null}},
  {rows:[],auth:{alpha:"ambient",beta:"ambient2"}},
  {rows:[["alpha","oauth"],["beta","oauth"]],auth:{alpha:"early",beta:false}},
  {rows:[["alpha","oauth"],["beta","oauth"]],auth:{alpha:false,beta:"later"}},
  {rows:[["alpha","api_key"],["beta","api_key"]],auth:{alpha:{Authorization:"Bearer header value"},beta:null}},
  {rows:[["alpha","oauth"],["beta","oauth"]],auth:{alpha:{"AUTHORIZATION":"Basic synthetic",authorization:"Bearer later"},beta:""}},
];
const selectors=[
  {provider:"alpha"},{provider:"alpha",model:"unlisted:high"},{provider:"alpha",model:"family"},
  {provider:"absent"}, {model:"shared"},{model:"alpha/shared"},{model:"family:high"},{model:"no-match"},
];
function reply(s) {
  if(s===false)return ".rejected";
  const key=typeof s==="string"?s:"";
  const hdr=Object.entries(typeof s==="object" && s!==null?s:{}).map(([k,v])=>"("+text(k)+","+opt(v)+")");
  return "(.result ⟨"+text(key)+","+list(hdr)+"⟩)";
}
function modelData(s) {
  const modelList=list(models.map(m=>"⟨"+[text(m.provider),text(m.id),text(m.name),resolver.isAlias(m.id)].join(",")+"⟩"));
  const ordered=models.map(m=>m.id).sort((a,b)=>b.localeCompare(a));
  const rank=func("s",ordered.map((id,i)=>[id,String(i)]),"999");
  const ops="(⟨String.toLower, fun a b => decide ("+rank+" a ≤ "+rank+" b)⟩ : TextOps)";
  const levels=[],fallback=[];
  for (const id of providers) {
    const pool=models.filter(m=>m.provider===id);
    let q=s.model, seq=[];
    while(q) {
      const named=resolver.splitProviderPrefix(q,pool)?.modelText;
      seq.push("⟨"+text(q)+","+opt(named)+"⟩");
      q=resolver.splitThinkingSuffix(q)?.base;
    }
    levels.push([id,list(seq)]);
    const base=resolver.splitProviderPrefix(s.model??"",pool)?.modelText??s.model;
    fallback.push([id,opt(base ? (resolver.splitThinkingSuffix(base)?.base??base):undefined)]);
  }
  const selector = !s.provider ? ".byModel" : "(."+ (s.model?"byBoth":"byProvider") + " "+text(s.provider)+")";
  return [ops,modelList,func("p",levels,"[]"),func("p",fallback,"none"),selector];
}
async function check(kind,s,state,index) {
  const calls=[],ms=kind==="bearer" && index%2 ? 420000 : undefined;
  const runtime={
    listCredentials:async()=>state.rows.map(([providerId,type])=>({providerId,type})),
    getProvider:id=>providers.includes(id)?{id}:undefined,getProviders:()=>providers.map(id=>({id})),
    getModels:()=>models,hasConfiguredAuth:id=>state.rows.some(([p])=>p===id),
    getAuth:async (target,opts)=>{
      assert.ok(opts.signal instanceof AbortSignal);
      assert.equal(opts.minOAuthValidityMs,kind==="bearer"?ms??1800000:undefined);
      const id=typeof target==="string"?target:target.provider;
      calls.push([id,typeof target==="string"?undefined:target.id]);
      const v=state.auth[id];
      if(v===false)throw Error("private backend detail");
      if(v==null)return undefined;
      return {auth: typeof v==="string"?{apiKey:v}:{headers:v}};
    },
  };
  const label=kind==="api"?"print-api-key":"print-bearer-token";
  const args=["auth",label,...(s.provider?["--provider",s.provider]:[]),...(s.model?["--model",s.model]:[]),
    ...(ms===undefined?[]:["--min-expiry","7m"])];
  const got=await run(args,runtime);
  assert.equal(got.exit,got.line===undefined?1:0);
  if(got.line!==undefined)assert.equal(got.error,"");
  assert.ok(!got.error.includes("private backend detail"));
  const pre="f"+index;
  const [ops,modelList,ls,fb,sel]=modelData(s);
  lines.push("private def "+pre+"Rows : Listing := "+pairs(state.rows),
    "private def "+pre+"Targets := plan "+ops+" "+pre+"Rows "+list(providers.map(text))+" "+modelList+" "+ls+" "+fb+" "+sel,
    "private def "+pre+"Replies (_ : Nat) (t : Target) : Reply := "+
    func("id",providers.map(id=>[id,reply(state.auth[id])]),".rejected")+" t.authProvider");
  const k="."+kind+" "+pre+"Rows";
  const argTerm = "({provider := "+opt(s.provider)+", model := "+opt(s.model)+"} : Arguments)";
  guard("cliSink "+text(label)+" "+argTerm+" true (some "+pre+"Rows) "+ops+" "+list(providers.map(text))+
    " "+modelList+" "+ls+" "+fb+" "+pre+"Replies == "+opt(got.line));
  const hist="("+pre+"Targets.mapIdx (fun i t => (⟨t,"+pre+"Replies i t⟩ : Attempt)))";
  const diagnosticHist="("+pre+"Targets.map (fun t => (⟨t,match "+pre+"Replies 0 t with "+
    '| .result a => Event.returned a | .rejected => Event.failed (.ordinary "private backend detail")⟩ : TryRead)))';
  observeDiagnostic("selectedPrint plain ."+kind+" "+pre+"Rows "+opt(s.provider)+" "+text(s.model??"")+
    " "+providers.includes(s.provider)+" none "+diagnosticHist+" none",got);
  const actual=list(calls.map(([id,m])=>"("+text(id)+","+opt(m)+")"));
  guard("(queried "+k+" "+hist+").map (fun t => (t.authProvider, t.model.map Prod.snd)) == "+actual);
  if(got.error.includes("Multiple configured providers matched")) {
    const names=/matched \((.+)\)\. Specify --provider\./u.exec(got.error)[1].split(", ");
    guard("finish "+k+" "+hist+" == some "+list(names.map(text)));
  }
}
async function earlyStops() {
  const samples=[
    {args:[],fields:"provider := none, model := none"},
    {args:["--provider","alpha","--api-key","inline-fixture"],fields:'provider := some "alpha", model := none, inlineKey := true'},
    {args:["--provider","alpha","extra"],fields:'provider := some "alpha", model := none, messages := 1'},
    {args:["--provider","alpha","@file"],fields:'provider := some "alpha", model := none, files := 1'},
    {args:["--provider","alpha","--unknown","x"],fields:'provider := some "alpha", model := none, unknownFlags := 1'},
    {args:["--provider","alpha","--json"],ready:false},
    {args:["--provider","alpha","--min-expiry","bad"],ready:false},
    {args:["--provider","alpha"],listFailed:true},
    {args:["--provider","alpha"],setupFailed:true,ready:false},
  ];
  for(const label of ["print-api-key","print-bearer-token"])for(const t of samples) {
    let lists=0;
    const runtime={async listCredentials(){lists++;throw Error("private store failure");}};
    const got=await run(["auth",label,...t.args],runtime,t.setupFailed);
    assert.equal(got.line,undefined);assert.equal(got.exit,1);assert.ok(got.error.length);
    assert.equal(lists,t.listFailed?1:0);assert.ok(!got.error.includes("private store failure"));
    const args="({"+(t.fields??'provider := some "alpha", model := none')+"} : Arguments)";
    guard("cliSink "+text(label)+" "+args+" "+(t.ready!==false)+" "+(t.listFailed?"none":"(some [])")+
      ' ⟨id,fun _ _ => true⟩ ["alpha"] [] (fun _ => []) (fun _ => none) (fun _ _ => .result ⟨"synthetic",[]⟩) == none');
  }
  return samples.length*2;
}
async function stock() {
  const rotation=require("./pi-rotation-compare.cjs");
  const cases=[
    {delta:1800001},{delta:1800000},{delta:300000,ms:"0ms"},{delta:300001,ms:"0ms"},
    {delta:0,seconds:1200},{delta:0,seconds:3600},{delta:0,ms:"2h",seconds:3600},
    {delta:0,ms:"10m",seconds:1200},{delta:0,wrongType:true},{delta:0,writeFails:true},{delta:0,removed:true},
  ];
  for (const test of cases) {
    const record=test.wrongType ? {type:"api_key",key:"fixture-only"} :
      {...rotation.initial(),expires:rotation.clock+test.delta};
    await rotation.withCredentialStore(record,rotation.granted(test.seconds??3600),async(client,ctx,filename)=>{
      ctx.writeFails=!!test.writeFails;
      if(test.removed)ctx.afterRead=()=>fs.writeFileSync(filename,"{}");
      const args=["auth","print-bearer-token","--provider","openai",...(test.ms?["--min-expiry",test.ms]:[])];
      const runtime={
        listCredentials:opts=>client.credentials.list(opts),getProvider:id=>client.providers.get(id),
        getAuth:async(id,opts)=>{
          ctx.minimum=opts.minOAuthValidityMs;
          return client.getAuth(id,opts);
        },
      };
      const got=await run(args,runtime);
      assert.equal(got.exit,got.line===undefined?1:0);
      if(test.wrongType){assert.equal(got.line,undefined);assert.equal(ctx.reads.length,0);return;}
      const c=rotation.callTerm(ctx), locked=ctx.locked.length?ctx.locked[0]:record;
      const ms=test.ms?"(some (Float.ofInt "+ctx.minimum+"))":"none";
      lines.push("open HarnessSecurity.PiRotation HarnessSecurity.PiOAuth in");
      guard("stockPrint "+ms+" "+c+" "+rotation.lockTerm(locked)+" false == "+opt(got.line));
      lines.push("open HarnessSecurity.PiRotation HarnessSecurity.PiOAuth in");
      observeDiagnostic("stockDiagnostic "+ms+" "+c+" "+rotation.lockTerm(locked)+' false "private failure detail"',got);
      if(test.seconds===1200 && !test.ms) {
        const saved=JSON.parse(fs.readFileSync(filename,"utf8")).openai;
        assert.equal(saved.access,"rotated-access");
        assert.equal(saved.refresh,"rotated-refresh");
        assert.equal(got.exit,1);
        assert.equal(got.stderr.toString("utf8"),"Error: Failed to resolve credential\n");
      }
      if(test.removed){
        assert.equal(got.error,"Error: No usable OAuth bearer token is configured\n");
        assert.equal(ctx.locked[0],undefined);
      }
      if(test.delta===1800001)assert.equal(got.line,"old-access\n");
      if(test.delta===1800000)assert.equal(got.line,"rotated-access\n");
      if(test.seconds===1200 && !test.ms)assert.equal(got.line,undefined);
    });
  }
  return cases.length;
}
async function apiKeys() {
  const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const ai = n=>file("ai/src/"+n+".ts");
  const decls = (t,names,env={})=>load(declarations(t,names),"{"+names.join(",")+"}",env);
  const signals=decls(ai("utils/abort"),["operationSignal","raceWithAbortSignal","abortReason"]);
  const resolve=decls(ai("auth/resolve"),["resolveProviderAuth","resolveProviderAuthWithSignal","resolveApiKey","readCredential"],
    {...signals,ModelsError:Error});
  const modelsClass=only(ai("models"),n=>ts.isClassDeclaration(n)&&n.name?.text==="ModelsImpl");
  const getAuth=only(modelsClass,n=>ts.isMethodDeclaration(n)&&n.body&&n.name.getText()==="getAuth");
  const Registry=load("class Registry {"+getAuth.getText()+"}","Registry",{...signals,...resolve});
  const operations=decls(ai("utils/model-operations"),["getModelType","isModelType"]);
  const {createProvider}=decls(ai("models"),["createProvider"],operations);
  const provider=decls(ai("providers/deepseek"),["deepseekProvider"],{createProvider,
    ...decls(ai("auth/helpers"),["envApiKeyAuth"]),DEEPSEEK_MODELS:[],openAICompletionsApi:()=>({stream(){},streamSimple(){}})}).deepseekProvider();
  const tests=[
    {type:"api_key",key:"stored",env:"ambient"}, {type:"api_key",key:"",env:"fallback"},
    {env:"ambient"}, {}, {type:"oauth",key:"stored"}, {type:"api_key",other:true,env:"unused"},
    {type:"api_key",error:true}, {type:"api_key",key:"key\nwith newline"},
  ];
  for(const t of tests) {
    const reads=[],envReads=[];
    const record=t.error?".readError":t.other?".other":t.key===undefined?".absent":"(.key "+text(t.key)+")";
    const store={async read(id){
      reads.push(id);if(t.error)throw Error("test read failed");
      if(t.other)return {type:"oauth"};
      return t.key===undefined?undefined:{type:"api_key",key:t.key};
    }};
    const registry=Object.assign(new Registry(),{providers:new Map([[provider.id,provider]]),credentials:store,
      authContext:{env:async name=>{envReads.push(name);return t.env;}}});
    const listing=t.type?[["deepseek",t.type]]:[];
    const runtime={listCredentials:async()=>listing.map(([providerId,type])=>({providerId,type})),
      getProvider:id=>registry.providers.get(id),getAuth:registry.getAuth.bind(registry)};
    const got=await run(["auth","print-api-key","--provider","deepseek"],runtime);
    assert.deepEqual(reads,t.type==="oauth"?[]:["deepseek"]);
    assert.ok(envReads.every(name=>name==="DEEPSEEK_API_KEY"));
    guard("deepseekPrint "+pairs(listing)+" "+func("s",[["deepseek",record]],'.key "other-provider"')+" "+
      func("s",[["DEEPSEEK_API_KEY",opt(t.env)]],'some "other-env"')+" == "+opt(got.line));
  }
  return tests.length;
}

async function diagnosticBoundaries() {
  for(const [label,kind] of [["check","check"],["print-api-key","api_key"],["print-bearer-token","bearer_token"]]) {
    const prefix="preflight plain \"pi\" "+text(kind)+" ";
    for (const [flags,entry,setupFailed] of [
      [[], "{hasSelector := false}",false],
      [["--unknown","x","--another","y"],'{unknownFlag := some "unknown"}',false],
      [["extra"],"{extra := true, hasSelector := false}",false],
      [["--provider","alpha","--api-key","synthetic"],"{extra := true}",false],
      ...(label==="check"?[]:[[["extra"],'{extra := true, printSetup := some (.ordinary "setup failed")}',true]]),
    ]) {
      const got=await run(["auth",label,...flags],{},setupFailed);
      observeDiagnostic(prefix+entry,got,true);
    }
    for(const command of [false,true]) {
      const detail=command?"public CLI reason Ω":"synthetic private detail Ω";
      const err=command?new cli.AuthCommandError(detail):Object.assign(Error(detail),{name:"AuthCommandError"});
      const variant=command?".commandError":".ordinary";
      const argv=["auth",label,"--provider","alpha"];
      const parse=await run(argv,{},false,{parseAuthCommand(){throw err;}});
      observeDiagnostic("caught plain "+text(kind)+" true ("+variant+" "+text(detail)+")",parse);
      if(label==="check") {
        const inside=await run(argv,{},false,{AuthStorage:{create(){throw err;}}});
        assert.equal(inside.line,"invalid\n");
        const write=await run(argv,{},false,{AuthStorage:{create(){throw err;}}},err);
        observeDiagnostic('checked ⟨false,false,true⟩ ⟨"alpha",none,false,false,.absent,.absent⟩ '+
          '(fun _ => ⟨.other,.error⟩) (some ('+variant+" "+text(detail)+")) plain",write);
        observeDiagnostic('checked ⟨false,false,true⟩ ⟨"alpha",none,false,false,.absent,.absent⟩ '+
          '(fun _ => ⟨.other,.error⟩) none plain',inside);
      } else {
        const runtime={listCredentials:async()=>[{providerId:"alpha",type:kind==="api_key"?"api_key":"oauth"}],
          getProvider:()=>({id:"alpha"}),getAuth:async()=>{throw err;}};
        const got=await run(argv,runtime);
        const k=kind==="api_key"?".api":".bearer";
        const success={...runtime,getAuth:async()=>({auth:{apiKey:"fixture-key"}})};
        const write=await run(argv,success,false,{},err);
        observeDiagnostic("evaluated plain "+k+' [("alpha",'+text(kind==="api_key"?"api_key":"oauth")+
          ')] true [⟨⟨"alpha",none⟩,.returned ⟨"fixture-key",[]⟩⟩] (some ('+variant+" "+text(detail)+"))",write);
        observeDiagnostic("evaluated plain "+k+' [("alpha",'+text(kind==="api_key"?"api_key":"oauth")+
          ')] true [⟨⟨"alpha",none⟩,.failed ('+variant+" "+text(detail)+")⟩] none",got);
      }
    }
  }
}

async function main() {
  let count=0;
  for(const k of ["api","bearer"])for(const s of selectors)for(const h of history)await check(k,s,h,count++);
  const early=await earlyStops(),rotations=await stock(),api=await apiKeys();
  await diagnosticBoundaries();
  console.log(diagnosticCount+" stderr UTF-8/exit-code comparisons");
  fs.writeFileSync(path.join(out,"PiPrintObservations.lean"),lines.join("\n")+"\n");
  console.log(count+" CLI selection cases, "+early+" early stops, "+rotations+" OAuth file cases, "+api+" API-key cases, "+lines.filter(l=>l.startsWith("#guard")).length+" Lean comparisons");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
