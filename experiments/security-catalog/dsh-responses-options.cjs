// Project own-option construction from DSH and check every materialized stock
// Responses model at the entry to the SDK protocol, without contacting a provider.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {pathToFileURL} = require("node:url");
const {registerHooks} = require("node:module");
const {createHash} = require("node:crypto");
const wireFixture = require("./dsh-responses-wire.cjs");
const {packageRoot} = wireFixture;
const {oracle} = require("./oracle.cjs");
const {jsonTerm} = require("./seed-event-compare.cjs");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,decl,only,parse} = require("../lemmascript-catalog/source.cjs")(compiler);
const {load,declarations,file} = require("./source-fixture.cjs")(compiler,dsh);
const native = require("./pinned-image-module.cjs")(compiler,dsh);
const sdk = packageRoot(process.env.DSH_PI_AI_ROOT,path.join(dsh,"packages/llm/llm-pi-ai"),"@earendil-works/pi-ai");
const dist = path.join(sdk,"dist");
const digest = bytes => createHash("sha256").update(bytes).digest("hex");
function manifest(dir) {
  const names = [];
  function collect(rel) {
    for (const e of fs.readdirSync(path.join(dir,rel),{withFileTypes:true})) {
      const n=path.join(rel,e.name);
      if (e.isDirectory()) collect(n);
      else if (e.isFile() && /\.(js|json)$/.test(n)) names.push(n);
    }
  }
  collect("");
  return names.sort().map(n=>n+" "+digest(fs.readFileSync(path.join(dir,n)))).join("\n");
}
assert.equal(digest(manifest(dist)),require("./dsh-responses-pins.json").piDistRuntime);
const dir="llm/llm-pi-ai/src/";
const adapter=file(dir+"adapter.ts");
assert.equal(digest(fs.readFileSync(path.join(dsh,"packages",dir+"adapter.ts"))),require("./sources.json")["dsh:packages/"+dir+"adapter.ts"]);
const sdkTree = name=>parse(fs.readFileSync(path.join(dist,name+".js"),"utf8"));
const readReturn = fn=>only(fn,n=>ts.isReturnStatement(n)).expression;
const keyIs = key=>"key === "+JSON.stringify(key);
const compact = n=>n.getText().replace(/\s/g,"");
function optionalField(spread) {
  const c=spread.expression;
  assert.ok(ts.isConditionalExpression(c) && ts.isObjectLiteralExpression(c.whenTrue) && !c.whenTrue.properties.length);
  assert.ok(ts.isObjectLiteralExpression(c.whenFalse) && c.whenFalse.properties.length===1);
  const property=c.whenFalse.properties[0], key=property.name.text;
  assert.ok(ts.isIdentifier(property.name));
  const tested=c.condition.left.getText();
  assert.equal(compact(c.condition),tested+'===undefined');
  assert.ok([key,"enabledReasoning","profile."+key,"options."+key].includes(tested));
  assert.equal(tested==="enabledReasoning",key==="reasoning");
  return "("+keyIs(key)+" && defined"+(key==="reasoning"?" && !off":"")+")";
}
const profile=decl(adapter,"profileOptions"), stream=decl(adapter,"streamWithSnapshot");
assert.equal(compact(decl(profile,"enabledReasoning").initializer),"reasoning==='off'?undefined:reasoning");
const opts=only(stream,n=>ts.isCallExpression(n)&&n.expression.getText()==="snapshot.models.streamSimple").arguments[2];
const profileExpr=readReturn(profile).properties.map(p=>ts.isSpreadAssignment(p)?optionalField(p):keyIs(p.name.text));
assert.equal(opts.properties[0].expression.getText(),"profileOptions(profile, reasoning, apiKey)");
const callExpr=Array.from(opts.properties).slice(1).map(p=>ts.isSpreadAssignment(p)?optionalField(p):keyIs(p.name.text));

const models=sdkTree("models"),auth=decl(models,"applyAuth");
const rest=only(auth,n=>ts.isObjectBindingPattern(n));
assert.equal(compact(rest),"{transformHeaders:_transformHeaders,...providerOptions}");
const authProps=decl(auth,"requestOptions").initializer.properties;
assert.equal(compact(authProps[0]),"...providerOptions");
const authKeys=Array.from(authProps).slice(1).map(p=>{assert.ok(ts.isShorthandPropertyAssignment(p));return keyIs(p.name.text);});
const base=readReturn(decl(sdkTree("api/simple-options"),"buildBaseOptions"));
function prop(obj,name){return only(obj,n=>ts.isPropertyAssignment(n)&&n.name.getText()===name);}
assert.equal(compact(prop(base,"onPayload").initializer),"options?.onPayload");
const responses=sdkTree("api/openai-responses");
const forwarded=only(decl(responses,"streamSimple"),n=>ts.isCallExpression(n)&&n.expression.getText()==="stream").arguments[2];
assert.deepEqual(Array.from(forwarded.properties,compact),["...base","reasoningEffort"]);
const consume=only(responses,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="stream"&&ts.isArrowFunction(n.initializer));
assert.equal(compact(decl(consume,"nextParams").initializer),"awaitoptions?.onPayload?.(params,model)");
const simpler=sdkTree("api/simple-options");
assert.equal(compact(decl(decl(simpler,"buildBaseOptions"),"samplingParams").initializer),
  'resolveSamplingParams(model,options?.reasoning??"off",options?.samplingParams)');
assert.equal(compact(readReturn(decl(simpler,"resolveSamplingParams")).whenTrue),
  "{...model.samplingParams,...thinkingLevelParams,...requestParams}");
const build=decl(responses,"buildParams");
assert.equal(compact(decl(build,"samplingParams").initializer),'resolveSamplingParams(model,reasoningEffort??"off",options?.samplingParams)');
assert.equal(compact(only(build,n=>ts.isCallExpression(n)&&n.expression.getText()==="Object.assign")),"Object.assign(params,samplingParams)");
const tsProgram=[
  "function dopProfile(key: string, defined: boolean, off: boolean): boolean { return "+profileExpr.join(" || ")+"; }",
  "function dopDispatch(key: string, profile: boolean, defined: boolean): boolean { return profile || "+callExpr.join(" || ")+"; }",
  'function dopAuth(key: string, previous: boolean): boolean { return (previous && key !== "transformHeaders") || '+authKeys.join(" || ")+"; }"
];
const actualProfile=load(declarations(adapter,["profileOptions"]),"profileOptions");
const actualCall=load("function build(profile, reasoning, apiKey, options) { return "+opts.getText()+"; }","build",
  {profileOptions:actualProfile,watchdog:{signal:undefined},model:{baseUrl:"fixture"},requestHeaders:()=>undefined});
// The adapter reads this.config.prepareHeaders from its receiver.
const callOptions=(...args)=>actualCall.call({config:{}},...args);
const defs=['open Lean DshResponsesOptions','private def json (s : String) := (Json.parse s).toOption.getD .null'];
const check=oracle(out,"DshOptionsObservations","DshResponsesOptions",defs);
const lit=s=>JSON.stringify(s);
const sampleTerm=value=>value==null?"Json.null":jsonTerm(value);
const keys=["apiKey","reasoning","thinkingBudgets","cacheRetention","transport","timeoutMs","websocketConnectTimeoutMs","maxRetries",
  "temperature","maxTokens","sessionId","signal","headers","samplingParams","onPayload","transformHeaders","env","fetch","extra"];
async function main(){
  const imod=name=>import(pathToFileURL(path.join(dist,name+".js")).href);
  const capture=wireFixture(compiler,dsh,out);
  const builtins=await imod("providers/all");
  const catalog=native(dir+"catalog.ts","catalogProvider,resolveRouteModels,PiAiCatalogError",builtins);
  const protocols={};
  for(const [file,name] of [["openai-responses","openAIResponsesApi"],["openai-completions","openAICompletionsApi"],
      ["anthropic-messages","anthropicMessagesApi"],["google-generative-ai","googleGenerativeAIApi"]]){
    protocols[name]=(await imod("api/"+file+".lazy"))[name];
  }
  const dshModels=native(dir+"models.ts","createModels,createProvider",builtins);
  const {buildProvider}=native(dir+"provider.ts","buildProvider",{...catalog,...protocols,
    ...dshModels});
  const fixtureEnv={CLOUDFLARE_ACCOUNT_ID:"fixture-account",CLOUDFLARE_GATEWAY_ID:"fixture-gateway"};
  const collection=dshModels.createModels({authContext:{env:async name=>fixtureEnv[name]}});
  const protocolURL=pathToFileURL(path.join(dist,"api/openai-responses.js")).href;
  const token=Symbol.for("dsh.proof.captureOptions");
  let seen;
  globalThis[token]=(model,context,options)=>{
    seen={model,context,options};
    return (async function*(){yield {type:"done",reason:"stop",message:{stopReason:"stop"}};})();
  };
  const hook=registerHooks({load(url,context,next){
    if(url!==protocolURL)return next(url,context);
    return {format:"module",shortCircuit:true,source:'export const streamSimple=globalThis[Symbol.for("dsh.proof.captureOptions")];'};
  }});
  const records=[],names=[],headerRoutes=[],wireInputs=[];
  const sdkDispatch=only(models,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="streamSimple");
  assert.match(compact(sdkDispatch),/awaitthis.applyAuth\(model,options\).*provider.streamSimple\(requestModel,transcript,requestOptions\)/);
  assert.match(compact(decl(models,"createProvider")),/streams.streamSimple\(model,context,options\)/);
  assert.match(compact(decl(sdkTree("api/lazy"),"lazyApi")),/streamSimple\(model,context,options\)/);
  assert.match(compact(decl(file(dir+"provider.ts"),"reuseCatalogProvider")),/base.streamSimple\(model,context,options\)/);
  const optionShape=obj => obj.properties.map(p=>ts.isSpreadAssignment(p)?"..."+p.expression.getText():p.name.getText());
  const opencode=sdkTree("providers/opencode-headers");
  const modified=only(decl(opencode,"withSessionHeader"),n=>ts.isObjectLiteralExpression(n) &&
    n.properties.some(p=>ts.isSpreadAssignment(p)&&p.expression.getText()==="options"));
  assert.deepEqual(optionShape(modified),["...options","headers"]);
  assert.match(compact(decl(sdkTree("providers/cloudflare-stream"),"cloudflareStreams")),/streamSimple\(resolveCloudflareModel\(model,options\?\.env\),context,options\)/);
  const authModel=decl(auth,"requestModel").initializer;
  assert.deepEqual(optionShape(authModel.whenTrue),["...model","baseUrl"]);
  assert.equal(authModel.whenFalse.getText(),"model");
  try{
    for(const route of builtins.builtinProviders()){
      const defaults=builtins.getBuiltinModels(route.id);
      if(!defaults.some(m=>m.api==="openai-responses"))continue;
      const providerTree=sdkTree("providers/"+route.id);
      const create=only(providerTree,n=>ts.isCallExpression(n)&&n.expression.getText()==="createProvider");
      const api=prop(create.arguments[0],"api").initializer;
      const registered=ts.isObjectLiteralExpression(api)?only(api,n=>ts.isPropertyAssignment(n)&&n.name.text==="openai-responses").initializer:api;
      const factory=compact(registered);
      assert.ok(["openAIResponsesApi()","cloudflareStreams(openAIResponsesApi())","withOpenCodeSessionHeader(openAIResponsesApi())"].includes(factory),factory);
      if(factory.startsWith("withOpenCodeSessionHeader("))headerRoutes.push(route.id);
      const resolved=catalog.resolveRouteModels({provider:route.id,defaultInput:["text"]});
      const served=resolved.models.filter(m=>m.api==="openai-responses");
      const raw=defaults.filter(m=>m.api==="openai-responses");
      assert.deepEqual(served.map(m=>m.id),raw.map(m=>m.id));
      collection.setProvider(buildProvider({provider:route.id,displayName:route.name,namesCredential:true,models:resolved.models}));
      for(const [i,base] of raw.entries()){
        const model=collection.getModel(route.id,base.id);
        assert.deepEqual(model,served[i]);
        const levels=Object.entries(base.samplingParamsByThinkingLevel??{});
        records.push("("+lit(route.id)+","+lit(base.id)+",("+sampleTerm(base.samplingParams)+"),["+
          levels.map(([k,p])=>"("+lit(k)+",("+sampleTerm(p)+"))").join(",")+"])");
        const opts=callOptions({},"off","fixture",{sessionId:"local"});
        seen=undefined;
        const vision=model.input.includes("image");
        const content=[{type:"text",text:"local"}];
        if(vision)content.push({type:"image",mimeType:"image/png",data:"QQ=="});
        const answer=await collection.streamSimple(model,{messages:[{role:"user",content,timestamp:0}]},opts).result();
        assert.ok(seen,route.id+" "+base.id+" "+answer?.errorMessage);
        assert.equal(seen.model.id,base.id);
        assert.deepEqual(seen.model.samplingParams,base.samplingParams);
        assert.deepEqual(seen.model.samplingParamsByThinkingLevel,base.samplingParamsByThinkingLevel);
        assert.equal(seen.options.onPayload,undefined);
        assert.equal(seen.options.samplingParams,undefined);
        assert.equal(seen.options.apiKey,"fixture");
        assert.equal(seen.options.sessionId,"local");
        assert.deepEqual(Object.keys(seen.options).sort(),[...new Set([...Object.keys(opts),"apiKey","headers","env"])].sort());
        // Use the actual protocol arguments. Only the endpoint, credential and network
        // transport are replaced for the local wire capture.
        const body=await capture({...seen.model,baseUrl:"https://fixture.invalid"},seen.context,seen.options);
        const parts=[{type:"input_text",text:"local"}];
        if(vision)parts.push({type:"input_image",detail:"auto",image_url:"data:image/png;base64,QQ=="});
        assert.deepEqual(body.input,[{role:"user",content:parts}]);
        wireInputs.push(vision);
        if(i===0){
          const profile='(fun key => key == "apiKey")';
          const request='(fun key => key == "sessionId")';
          for(const k of keys)check.observe("protocolOwn "+lit(route.id)+" "+profile+" "+request+" true true "+lit(k),Object.hasOwn(seen.options,k));
        }
        names.push([route.id,base.id]);
      }
    }
  }finally{hook.deregister();delete globalThis[token];}
  assert.ok(records.length>0 && headerRoutes.length>0);
  let invocations=0;
  await capture({id:"m",api:"openai-responses",provider:"fixture",baseUrl:"https://fixture.invalid",input:["text"]},
    {messages:[]},{onPayload:payload=>{invocations++;return payload;}});
  assert.equal(invocations,1);
  tsProgram.push("function dopHeaderRoute(route: string): boolean { return "+
    headerRoutes.map(r=>"route === "+lit(r)).join(" || ")+"; }");
  fs.writeFileSync(path.join(out,"DshOptionProgram.ts"),tsProgram.join("\n")+"\n");
  fs.writeFileSync(path.join(out,"DshCatalogRows.lean"),'import PiImageContext\nnamespace HarnessSecurity.DshCatalogRows\nopen Lean\n'+
    'private def json (s : String) := (Json.parse s).toOption.getD .null\n'+
    'abbrev Row := String × String × Json × List (String × Json)\n'+
    'def rows : List Row := [\n'+records.join(',\n')+'\n]\nend HarnessSecurity.DshCatalogRows\n');
  check.observe('(DshCatalogRows.rows.map (fun r => #[r.1,r.2.1])).toArray',names);
  const bodyInput=vision=>[{role:"user",content:[{type:"input_text",text:"local"},...(vision?[{type:"input_image",detail:"auto",image_url:"data:image/png;base64,QQ=="}]:[])]}];
  for(const vision of [false,true]){
    const observed=wireInputs.filter(v=>v===vision).length;
    if(observed===0)continue;
    const group=wireInputs.map(v=>v===vision?"true":"false").join(",");
    const built="("+jsonTerm(bodyInput(vision))+")";
    const expr="(DshCatalogRows.rows.zip ["+group+"]).filterMap (fun (r,includeRow) => if includeRow then some "+
      "(DshResponsesOptions.finalInput r "+built+" \"off\" \"off\" (DshResponsesOptions.protocolOwn r.1 (fun _ => true) (fun _ => true) true true) Json.null (fun _ => Json.null) == "+built+") else none)";
    check.observe("("+expr+").toArray",Array(observed).fill(true));
  }
  const flags=[...keys.slice(0,7),...keys.slice(8,11)];
  // All possible own-key combinations, with a separate case for disabled reasoning.
  let maps=0;
  for(let mask=0;mask<2**flags.length;mask++){
    const defined=k=>!!(mask & (1<<flags.indexOf(k))) && flags.includes(k);
    const supplied={extra:"unused",...Object.fromEntries(flags.filter(defined).map(k=>[k,1]))};
    for(const off of [false,true]){
      const reasoning=!defined("reasoning")?undefined:off?"off":"high";
      const prof=actualProfile(supplied,reasoning,supplied.apiKey);
      const call=callOptions(supplied,reasoning,supplied.apiKey,supplied);
      // Each position is checked against native own-property presence. Group by
      // local inputs: the Lean truth table stays small without dropping any combinations.
      for(const k of keys)for(const [fn,object] of [["profileCase",prof],["dispatchCase",call]]){
        const term=fn+" "+lit(k)+" "+defined(k)+" "+off;
        const observed=Object.hasOwn(object,k);
        if(outcomes.has(term))assert.equal(outcomes.get(term),observed);
        else outcomes.set(term,observed);
      }
      maps++;
    }
  }
  for(const [term,v] of outcomes)check.observe(term,v);
  console.log(records.length+" stock Responses models through "+new Set(names.map(x=>x[0])).size+" providers, "+maps+
    " native option combinations, "+wireInputs.length+" HTTP bodies, "+check.write()+" Lean observations");
}
const outcomes=new Map();
main().catch(e=>{console.error(e);process.exitCode=1;});
