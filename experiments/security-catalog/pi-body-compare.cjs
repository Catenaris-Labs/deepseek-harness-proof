// The expected body comes from the unmodified provider code or SDK dispatcher.
// Opaque public calls in Lean receive captured results only on matching arguments.
const assert = require("node:assert/strict");
const {literal,oracle} = require("./oracle.cjs");
const publicModules = [
  "utils/text","utils/transcript","utils/hash","utils/sanitize-unicode","utils/provider-env",
  "api/constrained-sampling","api/transform-messages","api/openai-responses-shared","api/openai-prompt-cache",
];
function leanString(s) {
  if([...s].some(c=>c.codePointAt(0)<32))
    return "(String.ofList ["+[...s].map(c=>"Char.ofNat "+c.codePointAt(0)).join(",")+"])";
  return literal(s);
}
function term(v) {
  if(v===undefined)return "Value.undef";
  if(v===null)return "Value.null";
  if(typeof v==="boolean")return "(Value.bool "+v+")";
  if(typeof v==="string")return "(Value.str "+leanString(v)+")";
  if(typeof v==="number"){ assert.ok(Number.isFinite(v));return "(Value.num ("+String(v)+"))"; }
  if(v instanceof Set)return term([...v]);
  if(v instanceof Map)return term(Object.fromEntries(v));
  if(Array.isArray(v))return "(Value.arr ["+v.map(term).join(",")+"])";
  assert.equal(Object.getPrototypeOf(v),Object.prototype);
  return "(Value.obj ["+Object.entries(v).map(([k,x])=>"("+leanString(k)+","+term(x)+")").join(",")+"])";
}
function simulatedEnvironment(load,code,proc,bun,read) {
  const process=proc===undefined?undefined:{env:proc,versions:bun?{bun:"fixture"}:{}};
  const require=name=>{
    assert.equal(name,"node:fs");
    return {readFileSync:(path,encoding)=>{
      assert.equal(path,"/proc/self/environ");assert.equal(encoding,"utf-8");return read();
    }};
  };
  return load(code,"({getProviderEnvValue, initialized:()=>procEnvCache!==null})",{process,require});
}
const optionTerm=(x,f)=>x===undefined?"none":"(some "+f(x)+")";
const entriesTerm=d=>"["+Object.entries(d).map(([k,v])=>"("+leanString(k)+","+leanString(v)+")").join(",")+"]";
function create({ai,ts,load,get,out,optionReads}){
  const publicBindings={};
  for(const name of publicModules){
    const tree=ai(name);
    const code=tree.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
    const bindings=name==="utils/provider-env"?{...publicBindings,process:{env:{},versions:{}}}:publicBindings;
    Object.assign(publicBindings,load(code,"exports",bindings));
  }
  Object.assign(publicBindings,get(ai("models"),["EXTENDED_THINKING_LEVELS","getSupportedThinkingLevels","clampThinkingLevel"]));
  let promptCall;
  function prepareResponsesPrompt(...args){
    const value=publicBindings.prepareResponsesPrompt(...args);
    promptCall={args};
    return value;
  }
  let readEnv=publicBindings.getProviderEnvValue;
  const env=(...args)=>readEnv(...args);
  const clamp=publicBindings.clampThinkingLevel;
  const tree=ai("api/openai-responses");
  const parts=get(tree,["isChatGPTSignIn","OPENAI_TOOL_CALL_PROVIDERS","OPENAI_RESPONSES_MIN_OUTPUT_TOKENS",
    "CONFIGURATION_UPDATE_REQUEST_EFFORT","resolveCacheRetention","getPromptCacheRetention","getPromptCacheOptions"],{getProviderEnvValue:env});
  const envBody={...parts,...get(ai("api/simple-options"),["resolveSamplingParams"],{clampThinkingLevel:clamp}),
    clampOpenAIPromptCacheKey:publicBindings.clampOpenAIPromptCacheKey,
    prepareResponsesPrompt};
  const raw=get(tree,["getConfigurationUpdateEffort","buildParams"],envBody);
  const matchesArgs="private def matchesArgs (a b : List Value) := a.length == b.length && (a.zip b).all (fun (v,w) => (v.scalarEq .undef == w.scalarEq .undef) && v.json == w.json)";
  const transcript=require("./pi-transcript-compare.cjs").createTranscriptFixture(publicBindings,term,out,matchesArgs);
  const toolFields=require("./pi-request-tools-compare.cjs").create(out,term,matchesArgs);
  const checks=oracle(out,"PiBodyObservations","PiBody",[
    "open HarnessSecurity.PiBody", "private def parsed (s : String) := (Lean.Json.parse s).toOption.get!",matchesArgs]);
  const bytes=oracle(out,"PiBodyBytesObservations","PiJSONWire",["open PiBody PiJSONWire PiResponses PiRotation PiOAuth PiGrant PiRedirect PiDeepSeek",matchesArgs,
    'private def wireFields (h : Hop) := #[h.target.origin.protocol,h.target.origin.hostname,h.target.origin.port,h.target.pathQuery,h.verb,(h.body.map (fun s => hexBytes s.toUTF8)).getD "<absent>"]']);
  function compare(model,context,options,compat,wire,host,trace) {
    let ambient="⟨some [],false,none,none⟩";
    if(host){
      const envCode=ai("utils/provider-env").statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
      readEnv=simulatedEnvironment(load,envCode,host.proc,host.bun,()=>{
        if(host.raw===undefined)throw Error("inaccessible fixture");return host.raw;
      }).getProviderEnvValue;
      ambient="⟨"+optionTerm(host.proc,entriesTerm)+","+host.bun+",none,"+optionTerm(host.raw,leanString)+"⟩";
    }
    const grammar=publicBindings.createGrammarToolInputProperties(
      publicBindings.getDeclaredTools(context.messages),compat.supportsOpenAIGrammarTools);
    promptCall=undefined;
    const effort=raw.getConfigurationUpdateEffort(model,options,compat);
    const actual=raw.buildParams(model,context,options,compat,grammar,effort);
    const observed=promptCall;promptCall=undefined;readEnv=publicBindings.getProviderEnvValue;
    assert.equal(observed.args.length,4);
    const wireBody=wire===undefined?JSON.parse(JSON.stringify(actual)):JSON.parse(wire);
    if(wire!==undefined)assert.deepEqual(wireBody,JSON.parse(JSON.stringify(actual)));
    const ops="(⟨"+transcript.ops(observed.args,true)+","+ambient+"⟩ : PublicOps)";
    const opts=Object.fromEntries([...optionReads,"apiKey"].filter(k=>Object.hasOwn(options??{},k)).map(k=>[k,options[k]]));
    const req="(⟨"+[model,context,compat,grammar].map(term).join(",")+"⟩ : Request)";
    checks.observe("credentialClass "+req+" "+term(opts),parts.isChatGPTSignIn(model,options?.apiKey));
    checks.observe("((sourceRecord "+ops+" "+req+" "+term(opts)+").json == parsed "+literal(JSON.stringify(wireBody))+")",true);
    const record="(sourceRecord "+ops+" "+req+" "+term(opts)+")";
    bytes.observe("text "+record,wire??JSON.stringify(actual));
    if(trace?.toolInput) toolFields.compare({ops,req,opts:term(opts),actual,wire:wireBody,raw:trace.toolInput,bodyOptions:options});
    if(trace){
      const render="(fun signed => text (PiBody.record "+ops+" "+req+" "+term(opts)+" signed))";
      bytes.observe(trace.expression(render),trace.expected);
    }
    return wireBody;
  }
  return {envBody,publicBindings,compare,checkTranscript:transcript.compare,checkSchemas:()=>require("./pi-schema-compare.cjs")(publicBindings,term,out),write:()=>checks.write(),writeBytes:()=>bytes.write(),writeToolFields:()=>toolFields.write()};
}
module.exports={publicModules,create,term,leanString,simulatedEnvironment,optionTerm,entriesTerm};
