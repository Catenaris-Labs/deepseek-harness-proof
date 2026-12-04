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
function create({ai,ts,load,get,out,optionReads}){
  const publicBindings={};
  for(const name of publicModules){
    const tree=ai(name);
    const code=tree.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
    Object.assign(publicBindings,load(code,"exports",publicBindings));
  }
  Object.assign(publicBindings,get(ai("models"),["EXTENDED_THINKING_LEVELS","getSupportedThinkingLevels","clampThinkingLevel"]));
  let calls;
  const capture=(name,fn)=>(...args)=>{
    const value=fn(...args);
    calls?.push({name,args,value});
    return value;
  };
  const env=capture("envValue",publicBindings.getProviderEnvValue);
  const clamp=capture("clampLevel",publicBindings.clampThinkingLevel);
  const tree=ai("api/openai-responses");
  const parts=get(tree,["isChatGPTSignIn","OPENAI_TOOL_CALL_PROVIDERS","OPENAI_RESPONSES_MIN_OUTPUT_TOKENS",
    "CONFIGURATION_UPDATE_REQUEST_EFFORT","resolveCacheRetention","getPromptCacheRetention","getPromptCacheOptions"],{getProviderEnvValue:env});
  const envBody={...parts,...get(ai("api/simple-options"),["resolveSamplingParams"],{clampThinkingLevel:clamp}),
    clampOpenAIPromptCacheKey:capture("clampKey",publicBindings.clampOpenAIPromptCacheKey),
    prepareResponsesPrompt:capture("prompt",publicBindings.prepareResponsesPrompt)};
  const raw=get(tree,["getConfigurationUpdateEffort","buildParams"],envBody);
  const checks=oracle(out,"PiBodyObservations","PiBody",[
    "open HarnessSecurity.PiBody",
    "private def parsed (s : String) := (Lean.Json.parse s).toOption.get!",
    "private def matchesArgs (a b : List Value) := a.length == b.length && (a.zip b).all (fun (v,w) => (v.scalarEq .undef == w.scalarEq .undef) && v.json == w.json)",
  ]);
  function service(name,arity,seen) {
    const params="abcd".slice(0,arity).split("");
    let result=name==="prompt"?'(Value.obj [("input",Value.str "unmatched public call")])':'(Value.str "unmatched public call")';
    for(const obs of seen.filter(o=>o.name===name)){
      assert.equal(obs.args.length,arity);
      result="(if matchesArgs ["+params.join(",")+"] ["+obs.args.map(term).join(",")+"] then "+term(obs.value)+" else "+result+")";
    }
    return "(fun "+params.join(" ")+" => "+result+")";
  }
  function compare(model,context,options,compat,wire) {
    const grammar=new Map();calls=[];
    const effort=raw.getConfigurationUpdateEffort(model,options,compat);
    const actual=raw.buildParams(model,context,options,compat,grammar,effort);
    const seen=calls;calls=undefined;
    const wireBody=wire===undefined?JSON.parse(JSON.stringify(actual)):JSON.parse(wire);
    if(wire!==undefined)assert.deepEqual(wireBody,JSON.parse(JSON.stringify(actual)));
    const ops="(⟨"+[service("prompt",4,seen),term(parts.OPENAI_TOOL_CALL_PROVIDERS),
      service("clampKey",1,seen),service("envValue",2,seen),service("clampLevel",2,seen)].join(",")+"⟩ : PublicOps)";
    const opts=Object.fromEntries([...optionReads,"apiKey"].filter(k=>Object.hasOwn(options??{},k)).map(k=>[k,options[k]]));
    const req="(⟨"+[model,context,compat,grammar].map(term).join(",")+"⟩ : Request)";
    checks.observe("credentialClass "+req+" "+term(opts),parts.isChatGPTSignIn(model,options?.apiKey));
    checks.observe("((sourceRecord "+ops+" "+req+" "+term(opts)+").json == parsed "+literal(JSON.stringify(wireBody))+")",true);
  }
  return {envBody,compare,write:()=>checks.write()};
}
module.exports={publicModules,create};
