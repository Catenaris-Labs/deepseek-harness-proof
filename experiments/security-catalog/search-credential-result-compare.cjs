// Exercise the same registered web_search, authorization and result observers in one call.
// Storage, account tokens, network replies and observer callbacks are fixture inputs.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");

module.exports = async function compare({compiler,dsh,out,Runtime,Slot,provider,deps,WebError,harness,
  resolveOptions,applyWebSearchTool,block,ACCOUNT_TOKEN_HEADER}) {
  const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,dsh);
  const get=(tree,names,env={})=>load(declarations(tree,names),"({"+names.join(",")+"})",env);
  const auth=file("account/deepseek-auth/src/index.ts"), local=file("credentials/credentials-local/src/index.ts");
  const launch=get(file("util/launch-environment/src/index.ts"),
    ["DSH_LAUNCH_ENVIRONMENT_KEY","SOURCE_ORDER","lookupKey","createLaunchEnvironmentSnapshot","launchEnvironmentOf"],
    {process:{platform:"linux",env:{}}});
  const helpers={...get(file("credentials/credentials/src/index.ts"),["resolveCredentialRef","credentialRefConfigured"],launch),
    ...get(auth,["OFFICIAL_BASE_URL","DEEPSEEK_API_KEY","unusableKey"],{credentialRef:k=>k}),
    ...get(file("credentials/credentials/src/api-key.ts"),["LEGAL_API_KEY","normalizeApiKey"])};
  const DeepSeekAuthError=load(auth.statements.find(n=>n.name?.text==="DeepSeekAuthError").getText(),"DeepSeekAuthError",{HarnessError:harness});
  const Auth=methods(auth,["authorize","order","candidate","candidates","routeKind","apiKey","account","unconnected"],
    {...launch,...helpers,DeepSeekAuthError,DeploymentError:Error});
  const Local=methods(local,["resolve","describe","inherited","dotenvFallback"],{...launch,...get(local,["maskCredential"])});
  const ref="SEARCH_KEY", base="https://fixture.invalid", url=base+"/messages", issuer="https://issuer.invalid";
  const q=JSON.stringify,list=xs=>"["+xs.join(",")+"]",json=x=>"(j "+q(JSON.stringify(x))+")";
  const rows=obj=>list(Object.entries(obj).map(([k,v])=>"("+q(k)+","+list(Array.from(v,c=>c.codePointAt(0)))+")"));
  const defs=["import SearchCredentialResult","open HarnessSecurity HarnessSecurity.SearchCredentialResult Lean",
    "private def j (s : String) := (Json.parse s).toOption.getD .null",
    "private def quote (s : String) := (Json.str s).compress",
    'private def host (s : String) := if s = "https://doc.invalid/a" then "doc.invalid" else s',
    'private def parse (s : String) : Option Authorization.Url := if s ∈ ["'+url+'","'+base+'"] then some ⟨"'+base+'","","","fixture.invalid"⟩ else none',
    'private def policy : ToolCompletion.Environment := ⟨fun _ => .ok none,fun _ => .ok (.accept .keep []),fun _ => .error ⟨"unused",none⟩,fun _ => .ok none⟩'];
  const journalFixture=require("./search-journal-compare.cjs")(compiler,dsh,out);
  let count=0,checks=0;
  function check(expr,expected){defs.push("#guard ("+expr+") == "+expected);checks++;}
  async function run(c,key,ambient){
    const id="scr"+count++, queries=c.queries??["one"], unique=[...new Set(queries)];
    const capture=journalFixture.start();
    const agent={session:{requestContext:()=>({provider:c.account?"account":undefined}),append:(tag,data)=>{
      assert.equal(tag,"web/deepseek-search-llm-request");capture.append(tag,data);journals.push(data);
    }}};
    const journals=[],settled=[],sent=[],seen=[],warnings=[],events=[];
    const caller=new AbortController(),stored=key===undefined||ambient?{}:{[ref]:key};
    const values=ambient&&key!==undefined?{[ref]:key}:{};
    const snapshot=launch.createLaunchEnvironmentSnapshot([{source:"process",values}]);
    let tool,invalidations=0;
    const account={resolveRequestCredential:async()=>c.accountToken?{headers:{[ACCOUNT_TOKEN_HEADER]:"fixed-account"},reject:async()=>{invalidations++;}}:undefined};
    const ctx={get:k=>k==="agents"?{currentInitiator:()=>agent}:k===launch.DSH_LAUNCH_ENVIRONMENT_KEY?snapshot:
      k==="credentials"?store:k==="deepseekAccount"&&c.account?account:undefined,
      tools:{register:t=>{tool=t;}},systemPrompt:{section(){},getSectionOrder(){return 0;}}};
    const store=Object.assign(new Local(),{ctx,values:new Map(Object.entries(stored))});
    const thrown=c.raw!==undefined?c.raw:c.dom?new DOMException("fixture stop","AbortError"):Error("fixed local service error");
    if(c.storeFault)store.resolve=async()=>{if(c.during)caller.abort();throw thrown;};
    const service=Object.assign(new Auth(),{ctx,connections:new Map()});
    if(c.account)service.connections.set("account",{route:"account",connection:()=>({baseURL:base})});
    ctx.deepseekAuth=service;
    const cfg={baseURL:base,apiKeyEnv:ref,model:"fixture-model",apiVersion:"v",maxUses:2,maxTokens:16};
    const blocks=[{type:"web_search_tool_result",content:[{type:"web_search_result",title:"Public",url:"https://doc.invalid/a",snippet:"fixed reply"}]}];
    const fetch=async(endpoint,init)=>{
      assert.equal(endpoint,url);sent.push(init.headers);
      if(c.status)return {ok:false,status:c.status,json:async()=>({error:"fixed detail"})};
      return {ok:true,json:async()=>({content:c.noBlocks?[]:blocks})};
    };
    const Provider=methods(provider,["search","authHeaders"],{...deps,WebError,fetch});
    const search=Object.assign(new Provider(),{resolveOptions:()=>resolveOptions(ctx,cfg)});
    const runtime=Object.assign(new Runtime(),{selectSearchProvider:()=>search});
    ctx.web={search:async(req,signal)=>{
      try{return await runtime.search(req,signal);}finally{settled.push(unique.indexOf(req.query));}
    }};
    applyWebSearchTool(ctx,4,4,800,120000,false);
    if(c.pre)caller.abort();
    const exec={name:"web_search",callId:"fixture",arguments:{queries},agent,signal:caller.signal,token:Symbol()};
    const slot=Object.assign(new Slot(),{canonicalResults:new WeakMap(),concludingExecutions:new WeakSet(),resolveExecution:()=>tool,
      cancellationStates:new WeakMap([[exec,{callerSignal:caller.signal,bodyInvoked:false}]]),
      contentProjectors:new WeakMap(),contentFinalizers:new WeakMap(),tools:{},
      ctx:{waterfall:async(_carrier,_name,_exec,_value,next)=>next(),logger:{warn:m=>warnings.push(m)},
        events:{dispatch:(_mode,args)=>{events.push(args[1]);return [(_e,result)=>seen.push(result),()=>{throw Error("observer");}];}}}});
    const prior=await slot.dispatchToolBody(exec);
    const returned=await slot.complete(exec,{kind:"post-result",result:prior});
    assert.equal(events.length,1);assert.equal(warnings.length,1);assert.equal(seen[0],returned);
    assert.equal(sent.length,c.pre||c.missing||c.invalid||c.storeFault||c.badQuery?0:unique.length);
    for(const h of sent){
      if(c.accountToken)assert.equal(h[ACCOUNT_TOKEN_HEADER],"fixed-account");
      else {assert.equal(h["x-api-key"],key.trim());assert.equal(h.authorization,"Bearer "+key.trim());}
    }
    const record= journals.map(j=>unique.indexOf(j.body.messages[0].content[0].text.slice("Perform a web search for the query: ".length)));
    assert.ok(record.every(i=>i>=0));
    const lease=c.accountToken?'(.grant ⟨"fixed-account",⟨"'+issuer+'","","","issuer.invalid"⟩⟩)':".absent";
    const accountConnection=c.account?'(some ⟨"'+base+'","DEEPSEEK_API_KEY"⟩)':"none";
    const options="⟨"+[base,c.account?"account":"",ref,cfg.model,cfg.apiVersion].map(q).join(",")+",16,2⟩";
    const fault=c.storeFault?'(fun _ => some ⟨"STORE",'+q(String(thrown?.message??thrown))+'⟩)':"(fun _ => none)";
    defs.push("private def "+id+'S : Secrets := ⟨⟨id,[⟨"process",none,'+rows(values)+"⟩],some "+rows(stored)+"⟩,"+fault+"⟩");
    defs.push("private def "+id+"C : Context := ⟨parse,"+accountConnection+","+options+",⟨fun _ => .absent,⟨"+Boolean(c.account)+
      ',false,false,'+q(base)+","+q(issuer)+","+lease+"⟩,fun _ => false⟩,⟨false,true,false,"+Boolean(c.accountToken)+"⟩,"+Boolean(c.during)+","+q(String(thrown))+"⟩");
    const wire=c.status?'(.http '+c.status+' (.direct "fixed detail"))':"(.ok "+list((c.noBlocks?[]:blocks).map(block))+")";
    defs.push("private def "+id+"B := batch "+list(queries.map(q))+" 4 4 (fun _ => "+id+"C) (fun _ => "+id+"S) quote host (fun _ _ => "+
      wire+") ⟨"+[list(record),list(settled),Boolean(c.pre||c.during),Boolean(c.pre)].join(",")+"⟩");
    const pub='ToolCompletion.searchPublication policy true '+Boolean(c.pre||c.during)+' '+(!c.pre)+' "fixture" [(fun _ => .ok),(fun _ => .throws "observer")] '+id+"B";
    check(id+"B.journals",list(journals.map(json)));check(id+"B.returned","some "+json(prior));
    check("("+id+"B.rejections.filter (fun r => r.2)).length",String(invalidations));
    check(pub,"some ⟨"+q(events[0])+","+json(returned)+","+list([json(returned),json(returned)])+",[none,some "+q(warnings[0])+"]⟩");
    const files=await journalFixture.observe({id,capture,record,unique,settled,
      sources:defs.filter(d=>d.startsWith("private def "+id+"C ")||d.startsWith("private def "+id+"S ")),
      headerOnly:Boolean(c.account)});
    return {id,prior,returned,journals,warnings,files,headers:sent};
  }
  const variants=[{}, {queries:["one","two","one"]},{queries:["中文 🌲","line\nquote\" and tab\t"]},{status:401},{status:503},{noBlocks:true},
    {account:true},{account:true,accountToken:true,status:401},{invalid:true},{invalid:true,blank:true},
    {missing:true},{storeFault:true},{storeFault:true,dom:true},{storeFault:true,dom:true,during:true},{storeFault:true,raw:"Error: "},{storeFault:true,raw:"Error: Error: nested"},{pre:true},{badQuery:true,queries:[" "]}];
  for(const c of variants){
    const ks=c.missing?[undefined,undefined]:c.invalid?(c.blank?[" ","\t"]:["a b","c\nd"]):[" padded-left ","different-right"];
    const a=await run(c,ks[0],false), b=await run(c,ks[1],true);
    for(const field of ["prior","returned","journals","warnings","files"])assert.deepEqual(a[field],b[field]);
    if(a.headers.length&&!c.accountToken)assert.notDeepEqual(a.headers,b.headers);
    check(a.id+"B",b.id+"B");
  }
  await journalFixture.finish();
  fs.writeFileSync(path.join(out,"SearchCredentialResultObservations.lean"),defs.join("\n")+"\n");
  console.log("Raw credential to returned search result observations:",checks,"across",count,"stock tool runs");
};
