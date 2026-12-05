// Exercise the registered single-query tool with the stock provider, web seam,
// parser, renderer and presentation metadata. Only fetch, storage and host effects
// are substituted. Synthetic credentials are carried solely by in-memory headers.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const get = (tree,names,env={}) => load(declarations(tree,names),"({"+names.join(",")+"})",env);
const provider = file("web/web-search-deepseek/src/provider.ts");
const runtime = file("web/web/src/index.ts");
const tool = file("web/tool-web/src/search.ts");
const trust = get(file("web/tool-web/src/trust.ts"),["EXTERNAL_WEB_CONTENT_NOTICE"]);
const harness = load(file("util/error/src/index.ts").statements.find(n=>n.name?.text==="HarnessError").getText(),"HarnessError");
const WebError = load(file("web/web/src/types.ts").statements.find(n=>n.name?.text==="WebError").getText(),"WebError",{HarnessError:harness});
const deps = get(provider,["requestSignal","resolveCredential","abortable","throwIfSearchAborted","isAbortError",
  "searchAborted","accountSignedOutError","accountRejectedError","searchEndpointError","mapAnthropicResponse","citationSnippets",
  "USER_AGENT","DEEPSEEK_DEFAULT_BASE_URL","DEEPSEEK_DEFAULT_API_VERSION","DEEPSEEK_DEFAULT_MODEL",
  "DEEPSEEK_DEFAULT_MAX_TOKENS","DEEPSEEK_DEFAULT_MAX_USES"],{WebError});
const capSources = get(runtime,["capSources"]);
const Runtime = methods(runtime,["search"],capSources);
// Bind package imports to the fixed source implementations, including schema
// normalization and the lossless JSON validator called by createSuccessResult.
function moduleBody(src,names,imports={}) {
  const code=file(src).statements.map(n=>n.getText()).filter(s=>!s.startsWith("import ")&&!s.startsWith("export {")).join("\n");
  return load(code,"({"+names.join(",")+"})",imports);
}
const values=moduleBody("util/values/src/index.ts",["snapshotJsonValue","isJsonValue","deepFreeze","assertNever"]);
const schema=moduleBody("core/tools/src/json-schema.ts",["assertSupportedJsonSchema","isJsonSchemaRecord","isPlainJsonArray","JsonSchemaError","validateJsonSchemaValue"],{...values,HarnessError:harness});
const {defineTool,ToolArgsError}=moduleBody("core/tools/src/schema.ts",["defineTool","ToolArgsError"],{...values,...schema,HarnessError:harness});
const pipeline=file("core/tools/src/pipeline.ts");
const cancelCodes=get(file("core/tools/src/contracts.ts"),["TOOL_ABORTED","TOOL_ABORTED_BEFORE_DISPATCH"]);
const contractTree=file("core/tools/src/contracts.ts");
const errors=Object.fromEntries(["ToolOutputError","ToolNotFoundError"].map(name=>{
  const cls=contractTree.statements.find(n=>n.name?.text===name);
  return [name,load(cls.getText(),name,{HarnessError:harness})];
}));
const helpers=get(pipeline,["createExecutionToken","snapshotProjection","snapshotToolValue","materializePresentation","toolErrorMessage","errorInfo",
  "projectionError","failureMessageFromContent","toolErrorResult","toolAbortedResult","toolAbortedBeforeDispatchResult","isUnclassifiedCancellation","fuseToolSignals","isAborted"],{...values,...errors,...cancelCodes,HarnessError:harness});
const Slot=methods(pipeline,["prepare","createExecution","dispatch","normalizeDispatchResult","wrapperFailureResult","dispatchToolBody","createSuccessResult","materializeFinalResult","markCanonical",
  "complete","finish","applyFinalContent","notifyResult","postExecute","callerCancelled","cancellationResult"],
  {...helpers,...values,...schema,...errors,...cancelCodes,scopeTarget:base=>base});
const searchTool = (Controller=AbortController) => get(tool,["applyWebSearchTool","presentSearchCall","presentSearchResult","parseSearchArgs",
  "runSearchQueries","mergeSearchResults","formatSearchOutput","sourceLabel","modelSource","projectSource","searchMetaFromValue"],
  {...trust,defineTool,ToolArgsError,AbortController:Controller}).applyWebSearchTool;
const applyWebSearchTool=searchTool();
const {resolveOptions} = get(file("web/web-search-deepseek/src/index.ts"),["resolveOptions"],{
  ...deps,name:"web-search-deepseek",credentialRef:x=>x,launchEnvironmentOf:()=>new Map(),SEARCH_BASE_URL_ENV:"DEEPSEEK_SEARCH_BASE_URL",
});
const q = JSON.stringify, list = xs=>"["+xs.join(",")+"]", opt = s=>s==null?"none":"(some "+q(s)+")";
const tuple = xs=>"⟨"+xs.join(",")+"⟩";
const item = s=>tuple([q(s.type),q(s.url),opt(s.title),opt(s.snippet),opt(s.page_age)]);
function block(b) {
  if(b.type==="text") return "(.citations "+list((b.citations??[]).map(c=>"("+q(c.url??"")+","+q(c.cited_text??"")+")"))+")";
  if(b.type==="web_search_tool_result") return "(.results "+list((b.content??[]).map(item))+")";
  return ".other";
}
const {ACCOUNT_TOKEN_HEADER}=get(file("account/deepseek-account/src/protocol.ts"),["ACCOUNT_TOKEN_HEADER"]);
const query="ordinary fixture query", a="https://a.example/doc", b="https://b.example/doc", more="https://c.example/doc";
const result=(url,other={})=>({type:"web_search_result",url,...other});
const content=[
  {type:"text",text:"unstructured provider prose",citations:[{url:b,cited_text:""},{url:b,cited_text:"citation B"},{url:b,cited_text:"later"}]},
  {type:"web_search_tool_result",content:[result(a,{title:"Title",snippet:"own",page_age:"today"}),result(b,{title:""}),result("")]},
  {type:"web_search_tool_result",content:[result(b,{snippet:"later duplicate"}),result(more),{type:"other",url:more}]},
];
const defs=["import SearchResult","open HarnessSecurity HarnessSecurity.WebEgress HarnessSecurity.Authorization HarnessSecurity.SearchResult Lean",
  "private def parseJson (s : String) := (Json.parse s).toOption.getD .null",
  "private def quote (s : String) := (Json.str s).compress",
  "private def host (s : String) := "+[a,b,more].map(u=>"if s = "+q(u)+" then "+q(new URL(u).hostname)+" else ").join("")+"s"];
const completion=require("./tool-completion-compare.cjs")({out,Slot,defs:defs.slice(1),defineTool,errors,validate:schema.validateJsonSchemaValue});
let n=0;
async function run(c,mode,secret) {
  const caller=new AbortController(), revoked=new AbortController();
  const account=mode==="account", kind=account?"account":"api-key";
  const hasReject=account && !c.noHandler;
  const headers=account?{[ACCOUNT_TOKEN_HEADER]:secret}:{"x-api-key":secret,authorization:"Bearer "+secret};
  let handlerCalls=0, toolSpec, wire, sends=0;
  const journal=[];
  const agent={session:{requestContext:()=>({provider:kind}),append:(k,v)=>journal.push([k,v])}};
  const ctx={get:()=>({currentInitiator:()=>agent}),
    deepseekAuth:{routeKind:r=>r,authorize:async()=>({kind,headers,...(account?{revoked:revoked.signal}:{}),
      ...(hasReject?{reject:async()=>{handlerCalls++; if(c.rejectThrows)throw Error("offline invalidator");}}:{})})},
    tools:{register:t=>{toolSpec=t;}},systemPrompt:{section(){},getSectionOrder(){return 0;}}};
  const cfg={apiKeyEnv:"SEARCH_KEY",model:deps.DEEPSEEK_DEFAULT_MODEL,apiVersion:deps.DEEPSEEK_DEFAULT_API_VERSION,
    maxTokens:deps.DEEPSEEK_DEFAULT_MAX_TOKENS,maxUses:deps.DEEPSEEK_DEFAULT_MAX_USES,
    ...(mode==="literal"?{apiKey:secret}:{})};
  function fail() {
    if(c.caller)caller.abort();
    if(c.revoked && account)revoked.abort();
    const error=c.dom?new DOMException("offline abort","AbortError"):c.web?new WebError("fixture web error","WEB_PROVIDER_ERROR"):Error("offline read");
    const f=tuple([q(String(error)),!!c.caller,!!c.revoked&&account,!!c.dom,opt(c.web?error.message:null)]);
    wire=c.stage==="failedFetch"?"(.failedFetch "+f+")":c.stage==="failedBody"?"(.failedBody "+f+")":
      "(.http "+c.status+" (.unreadable "+f+"))";
    throw error;
  }
  const fetch=async(url,init)=>{
    sends++;
    assert.equal(url,deps.DEEPSEEK_DEFAULT_BASE_URL+"/messages");
    for(const [k,v] of Object.entries(headers))assert.equal(init.headers[k],v);
    if(c.stage==="failedFetch")fail();
    return {ok:c.status===undefined,status:c.status??200,json:async()=>{
      if(c.stage)fail();
      if(c.status!==undefined) {
        if(typeof c.body.error==="string")wire="(.http "+c.status+" (.direct "+q(c.body.error)+"))";
        else wire="(.http "+c.status+" (.nested "+opt(c.body.error?.message)+" "+opt(c.body.message)+"))";
        return c.body;
      }
      wire="(.ok "+list((c.blocks??[]).map(block))+")";
      return {content:c.blocks};
    }};
  };
  const Provider=methods(provider,["search","authHeaders"],{...deps,WebError,fetch});
  const p=Object.assign(new Provider(),{resolveOptions:()=>resolveOptions(ctx,cfg)});
  ctx.web=Object.assign(new Runtime(),{selectSearchProvider:()=>p});
  applyWebSearchTool(ctx,c.cap??10,10,800,120000,false);
  const args={queries:[query]};
  const exec={name:"web_search",arguments:args,token:Symbol(),agent,signal:caller.signal};
  const slot=Object.assign(new Slot(),{canonicalResults:new WeakMap(),concludingExecutions:new WeakSet(),
    resolveExecution:()=>toolSpec,cancellationStates:new WeakMap([[exec,{callerSignal:caller.signal,bodyInvoked:false}]])});
  const observed=await slot.dispatchToolBody(exec);
  if(observed.isError)assert.equal(observed.error.info?.name,"WebError",JSON.stringify(observed));
  assert.equal(sends,1);assert.equal(journal.length,1);assert.equal(journal[0][0],"web/deepseek-search-llm-request");
  const o=tuple([q(deps.DEEPSEEK_DEFAULT_BASE_URL),q(kind),q("SEARCH_KEY"),q(cfg.model),q(cfg.apiVersion),cfg.maxTokens,cfg.maxUses]);
  const issued=tuple([tuple([q(kind),q(deps.DEEPSEEK_DEFAULT_BASE_URL+"/messages"),q(deps.DEEPSEEK_DEFAULT_BASE_URL),q("SEARCH_KEY")]),
    list(Object.entries(headers).map(([k,v])=>"("+q(k)+","+q(v)+")"))]);
  const j="(some (parseJson "+q(JSON.stringify(journal[0][1]))+"))";
  const term="(call "+o+" "+q(query)+" "+issued+" false true true false "+hasReject+" "+(c.cap??10)+" quote host (fun _ => "+wire+"))";
  if(c.spillText || n===1){
    await require("./spill-compare.cjs").search(slot,exec,observed,term,defs.slice(1,5),c.spillText);
    if(c.spillText)return;
  }
  defs.push("private def observed"+n+" := "+term);
  defs.push("#guard (observed"+n+".journal == "+j+") && (observed"+n+".finished.map Finished.rejectCalled == some "+(handlerCalls===1)+")");
  defs.push("#guard (observed"+n+".finished.map (fun f => envelope f.result)) == some (parseJson "+q(JSON.stringify(observed))+")");
  assert.ok(handlerCalls<=1);
  if(n===0 || n===4 || n===38 || n===76)await completion.fromSearch(slot,exec,observed,term,n);
  n++;
}
async function main(){
  await require("./result-journal-compare.cjs")({compiler,dsh,out,Slot,defineTool,HarnessError:harness,util:values});
  await require("./result-owner-compare.cjs")({out,Slot,defineTool,errors,validate:schema.validateJsonSchemaValue});
  await require("./dispatch-report-compare.cjs")({out,Slot,defineTool,HarnessError:harness});
  await require("./search-credential-result-compare.cjs")({compiler,dsh,out,Runtime,Slot,provider,deps,WebError,harness,
    resolveOptions,applyWebSearchTool,block,ACCOUNT_TOKEN_HEADER});
  for(const mode of ["literal","reference","account"])for(const secret of ["fixture-one","fixture-two"])
    for(const c of [
      {blocks:content},{blocks:content,cap:2},{blocks:[{type:"web_search_tool_result"}]}, {},
      {status:401,body:{error:"status detail"}},{status:401,body:{error:{message:"nested"},message:"fallback"},rejectThrows:true},
      {status:401,body:{message:"top"},noHandler:true},{status:429,body:{error:{message:""},message:"skipped"}},
      {status:500,body:{message:"top"}},{status:400,body:{}},
      {stage:"failedFetch"},{stage:"failedFetch",dom:true},{stage:"failedBody"},{stage:"failedBody",web:true},
      {stage:"failedBody",caller:true,revoked:true},{stage:"failedBody",revoked:true},
      {stage:"httpBody",status:401,caller:true},{stage:"httpBody",status:503},{stage:"httpBody",status:401,revoked:true}
    ]) await run(c,mode,secret);
  const spillText="p".repeat(52000);
  for(const key of ["fixture-one","fixture-two"])await run({spillText,
    blocks:[{type:"web_search_tool_result",content:[result(a,{title:"Public source",snippet:spillText})]}]},"reference",key);
  require("./spill-compare.cjs").finish();
  fs.writeFileSync(path.join(out,"SearchResultObservations.lean"),defs.join("\n")+"\n");
  console.log(n+" offline single-query results observed");
  await completion.finish();
  await require("./search-batch-compare.cjs")({out,Runtime,Slot,methods,provider,deps,WebError,
    resolveOptions,searchTool,ACCOUNT_TOKEN_HEADER,block,tuple,list});
}
main().catch(e=>{console.error(e);process.exitCode=1;});
