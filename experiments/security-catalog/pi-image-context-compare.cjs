// Run the pinned DSH pi-ai adapter to its SDK handoff. The attachment backend
// records calls and settles deferred reads in reverse order; no provider I/O.
const assert=require("node:assert/strict"),{createHash}=require("node:crypto");
const {oracle}=require("./oracle.cjs"),{jsonTerm}=require("./seed-event-compare.cjs"),{wireText}=require("./restore-header-compare.cjs");
const [compiler,dsh,out]=process.argv.slice(2);
const wireCapture=require("./dsh-responses-wire.cjs")(compiler,dsh,out);
const native=require("./pinned-image-module.cjs")(compiler,dsh),dir="llm/llm-pi-ai/src/";
class LlmError extends Error{constructor(message,code,details){super(message);this.code=code;this.details=details;}}
const base=native("llm/llm/src/content.ts","projectOffloadedImages,offloadedImageText,requestImageHandleText,requiredImageOffload,contentHasImage");
const geom=native("attachment/attachment/src/request-projection.ts","requestImageDimensions");
const msgApi=native("llm/llm/src/message.ts","extractTextContent");
const replay=native(dir+"replay.ts","toPiAssistant",{LlmError});
const context=native(dir+"context.ts","toPiContext",{...base,...geom,...msgApi,...replay,LlmError,IMAGE_OFFLOAD_REQUIRED_CODE:"IMAGE_OFFLOAD_REQUIRED",brandString:s=>s});
const prefix=native(dir+"prefix-binding.ts","bindThinkingToPrefix",{createHash});
const {conversationUpdates}=native(dir+"models.ts","conversationUpdates");
const {PiAiAdapter}=native(dir+"adapter.ts","PiAiAdapter",{...context,...prefix,conversationUpdates,
  ...base,LlmAdapter:class {},LlmError,attributionHeaders:()=>({}),timeoutOf:()=>undefined,
  idleWatchdog:signal=>({signal,[Symbol.dispose](){}}),getSupportedThinkingLevels:()=>["off","high"]});
const {Session,session,stockProjections}=require("./session-format-fixture.cjs")(compiler,dsh);
const defs=['open Lean PiImageContext','private def json (s : String) := (Json.parse s).toOption.getD .null',
  'private def contentJson : Content → Json | .string s => toJson s | .parts ws => toJson (ws.map (fun | .text s => ImageRequest.textBlock s | .inlineData mt s => Json.mkObj [("type",toJson "image"),("data",toJson s),("mimeType",toJson mt)] | .file _ => Json.null))',
  'private def observedTurn (t : Turn) := if t.role == "toolResult" then Json.mkObj [("role",toJson t.role),("content",contentJson t.content),("toolCallId",toJson t.toolId),("toolName",toJson t.toolName),("isError",toJson t.isError),("timestamp",toJson 0)] else Json.mkObj [("role",toJson t.role),("content",contentJson t.content),("timestamp",toJson 0)]',
  'private def service (settings r : Json) : PiImageContext.Reply := let v := Fork.val settings (Fork.txt r "fixture"); if Fork.txt v "status" == "throw" then .threw else if Fork.txt v "status" == "reject" then .rejected else .ready ⟨Fork.txt v "mediaType",Fork.nat v "width",Fork.nat v "height",(Fork.arr (Fork.val v "data")).map (fun b => UInt8.ofNat (b.getNat?.toOption.getD 0))⟩ (Fork.nat v "reported")'];
const check=oracle(out,"PiImageContextObservations","DshResponsesOptions",defs);
const id=key=>"sha256:"+key.repeat(64);
const ref=(key,fixture,width)=>({attachmentId:id(key),mediaType:"image/png",name:fixture,width,height:15,bytes:12,fixture});
const a=ref("a","first",15),again=ref("a","last",21),b=ref("b","b",30),c=ref("c","c",17);
const allRefs=[a,again,b,c],image=(r,flag)=>({type:"image",attachment:r,...flag===undefined?{}:{offloaded:flag}}),
  text=text=>({type:"text",text}),call=(id,name)=>({type:"tool-call",id,name,arguments:"{}"});
function message(role,content,fields={}){
  const source={assistant:{kind:"model",provider:"fixture",model:"m"},tool:{kind:"tool",callId:"slot"},system:{kind:"system-prompt"}}[role]??{kind:"user"};
  const m={role,id:role,source,content,...role==="tool"?{toolCallId:"slot",isError:false}:{},...fields};
  return {type:role==="tool"?"tool/result":role+"/message",surfaceOp:"append",data:role==="user"?m:{message:m,...role==="assistant"?{turn:0,step:0,stream:[]}:{}}};
}
const user=bs=>message("user",bs), tool=bs=>message("tool",bs),system=bs=>message("system",bs),assistant=bs=>message("assistant",bs);
const off=(seq,...imageIndexes)=>({type:"image/offload",data:{targets:[{seq,imageIndexes}]}});
let sequence=0,restores=0,dispatches=0,wireChecks=0;
// Preserve multiplicity, wire order, the owning Responses field and all image keys.
function imageFields(body) {
  return body.input.flatMap(item => {
    const user = item.role === "user";
    const tool = ["function_call_output","custom_tool_call_output"].includes(item.type);
    const parts = user ? item.content : tool ? item.output : undefined;
    return Array.isArray(parts) ? parts.filter(p=>p.type==="input_image").map(p=>[user?"user":item.type,p]) : [];
  });
}
function compareFields(vision,grammar,turns,body) {
  const model = "(DshResponsesImages.fields "+vision+" "+grammar+" "+turns+").map (fun f => Json.arr #[toJson f.owner,f.part])";
  check.observe("(toJson ("+model+") == ("+jsonTerm(imageFields(body))+"))",true);
  wireChecks++;
}
async function compare(rows,{store=true,vision=true,sys=false,byteCap,countCap,quantum=1,reports={},errors={},pathOn=true,
  direct,expected,initial="request system",anthropic=false}={}){
  const n=sequence++,ms="picMs"+n,spec="picReplies"+n;
  let history;
  if(direct){history=direct;defs.push("private def "+ms+" : List Json := ["+direct.map(jsonTerm)+"]");}
  else{
    const events=rows.map((e,seq)=>({...e,seq,time:0}));
    history=Session.fromRestore("case",structuredClone(events),{id:"case",version:session.SESSION_FORMAT_VERSION,createdAt:0,isSeeded:false},0,"detached",stockProjections).deriveMessages();
    defs.push("private def "+ms+" := ((ImageOffload.stock {} [] ["+events.map(jsonTerm)+"]).map ImageOffload.transcript).getD []");restores++;
  }
  const settings=Object.fromEntries(allRefs.map((r,i)=>[r.fixture,{data:[63+i,255-i,7+i],width:5+i,height:6+i,
    mediaType:i%2?"image/webp":"image/png",reported:reports[r.fixture]??3,status:errors[r.fixture]??"ok"}]));
  defs.push("private def "+spec+" := service ("+jsonTerm(settings)+")");
  const launched=[],pending=[],settled=[];let contextAtSdk,optionsAtSdk,scheduled=false,lookups=0;
  const backend={readImageRequest(r,target,signal){
    assert.equal(signal.aborted,false);launched.push(r);
    assert.deepEqual(target,{...geom.requestImageDimensions(r.width,r.height,225),maxBytes:64});
    const s=settings[r.fixture];if(s.status==="throw")throw new LlmError("fixture synchronous error","FIXTURE_THROW");
    if(!scheduled){scheduled=true;setImmediate(()=>{for(const f of pending.reverse())f();});}
    return new Promise((resolve,reject)=>{pending.push(()=>{settled.push(r.fixture);if(s.status==="reject")reject(new LlmError("fixture rejected","FIXTURE_REJECT"));
      else resolve({...s,bytes:s.reported,data:Uint8Array.from(s.data)});});});
  }};
  const stop=new Error("captured at streamSimple"),api=anthropic?"anthropic-messages":"openai-responses";
  const model={id:"m",api,provider:"fixture",input:vision?["text","image"]:["text"],reasoning:false,baseUrl:"https://fixture.invalid",
    compat:{supportsMidConvoSystemMessages:sys}},profile={modelErrors:new Map(),piProvider:"fixture",requestImagePixelBudget:225,
    requestImageMaxBytes:64,maxRequestImageBytes:byteCap,maxRequestImages:countCap,imageOffloadCountQuantum:quantum};
  const snapshot={profiles:new Map([["fixture",profile]]),models:{getModel:()=>model,streamSimple(_m,ctx,opts){
    contextAtSdk=structuredClone(ctx);optionsAtSdk={...opts};delete optionsAtSdk.signal;throw stop;
  }}};
  const adapter=new PiAiAdapter({resolveApiKey:async()=>undefined,resolveAttachments(){lookups++;return store?backend:undefined;},
    resolveImageAccess(_store,r){return pathOn?{readonlyPath:"/normalized/"+r.fixture}:undefined;}});
  let error;
  try{await adapter.streamWithSnapshot({provider:"fixture",model:"m",messages:history,system:initial},snapshot).next();assert.fail("stream returned");}
  catch(e){if(e!==stop){assert.ok(["UNSUPPORTED_CONTENT","IMAGE_OFFLOAD_REQUIRED","FIXTURE_THROW","FIXTURE_REJECT","INVALID_REQUEST"].includes(e.code),String(e.stack));error=e;}}
  if(expected!==undefined)assert.equal(error?.code??"success",expected);
  await new Promise(resolve=>setImmediate(resolve));
  assert.deepEqual(settled,launched.filter(r=>errors[r.fixture]!=="throw").map(r=>r.fixture).reverse());
  const access=pathOn?'(fun r => some ("/normalized/" ++ Fork.txt r "fixture"))':'(fun _ => none)';
  const opt=v=>v===undefined?"none":"some "+v;
  const bounds="(⟨"+opt(byteCap)+","+opt(countCap)+",1,"+quantum+"⟩ : ImageRequest.Bounds)";
  const result="picResult"+n;
  defs.push("private def "+result+" := run "+vision+" "+store+" "+sys+" [] "+bounds+" "+access+" "+spec+" "+ms);
  const eq=(term,v)=>check.observe("("+term+" == ("+jsonTerm(v)+"))",true);
  eq("toJson "+ms,history);
  eq("toJson (calls "+vision+" "+store+" "+spec+" "+ms+")",launched);
  check.observe("("+ms+".any hasImage && "+vision+")",lookups===1);
  check.observe(result+".isSome",!!contextAtSdk);
  if(error?.code==="IMAGE_OFFLOAD_REQUIRED")check.observe("overBudget (refs "+ms+") "+bounds+" "+spec,error.details.offloadImages);
  let postedInput;
  if(contextAtSdk){
    dispatches++;
    for(const key of ["onPayload","samplingParams","fetch","transformHeaders"]){
      check.observe("DshResponsesOptions.dispatchCase "+JSON.stringify(key)+" false false",Object.hasOwn(optionsAtSdk,key));
    }
    if (!anthropic) {
      const body = await wireCapture(model,contextAtSdk,optionsAtSdk);
      postedInput=body.input;
      compareFields(vision,"(fun _ => false)","("+result+".getD [])",body);
    }
    eq("toJson ("+result+".map (List.map observedTurn))",contextAtSdk.messages.filter(m=>["user","toolResult"].includes(m.role)));
    eq("toJson (initialPrompt "+wireText(initial)+" "+ms+")",contextAtSdk.systemPrompt??"");
    assert.equal(contextAtSdk.messages.filter(m=>!["user","toolResult"].includes(m.role)).some(m=>Array.isArray(m.content)&&m.content.some(b=>b.type==="image")),false);
  }
  return {launched,contextAtSdk,postedInput,errorCode:error?.code,offloadCount:error?.details?.offloadImages};
}
(async()=>{
  const multi=[system([text("one")]),user([image(a),text("middle"),image(b)]),assistant([call("slot","reader")]),tool([image(again),image(c)])];
  const baseline=await compare(multi,{expected:"success"});
  await compare(multi,{anthropic:true,pathOn:false});
  for(const last of [false,true])await compare([...multi,off(last?3:1,0)],{expected:"success"});
  assert.deepEqual(await compare(multi,{errors:{first:"throw"},reports:{first:999},expected:"success"}),baseline);
  const failed=await compare(multi,{errors:{last:"reject"},expected:"FIXTURE_REJECT"});
  assert.deepEqual(await compare(multi,{errors:{last:"reject",first:"throw"},expected:"FIXTURE_REJECT"}),failed);
  await compare(multi,{errors:{b:"throw"},expected:"FIXTURE_THROW"});
  await compare(multi,{errors:{last:"throw"},expected:"FIXTURE_THROW"});
  await compare(multi,{byteCap:16,reports:{last:7},expected:"IMAGE_OFFLOAD_REQUIRED"});
  await compare(multi,{byteCap:16,reports:{last:3},expected:"success"});
  await compare(multi,{countCap:1,quantum:2,expected:"IMAGE_OFFLOAD_REQUIRED"});
  const allMarked=[user([image(a)]),off(0,0)];
  for(const vision of [true,false])for(const store of [true,false])await compare(allMarked,{vision,store,expected:vision&&store?"success":"UNSUPPORTED_CONTENT"});
  await compare([user([image(a,true),image(again,"yes")])]);
  for(const sys of [true,false]){
    await compare([system([text("lead")]),user([text("a"),text("b")]),system([text("after</system-reminder>")]),tool([])],{sys});
    await compare([assistant([call("slot","first"),call("slot","latest")]),tool([image(b)]),user([])],{sys});
  }
  await compare([user([image(a)]),message("developer",[text("update")]),tool([text("ok")])]);
  for(const role of ["assistant","system","developer"]){
    await compare([],{direct:[{role:"user",content:[image(a)]},{role,content:[image(b,true)]}],expected:"UNSUPPORTED_CONTENT"});
  }
  await compare([],{direct:[{role:"user",content:[image(a),{type:"tool-removal",toolName:"x"}]}],expected:"UNSUPPORTED_CONTENT"});
  await compare([],{direct:[{role:"user",content:[image(a)]},{role:"developer",content:[{type:"tool-addition",toolName:"absent"}]}],expected:"INVALID_REQUEST"});
  await compare([],{direct:[{role:"user",content:[image(a)]},{role:"developer",content:[{type:"fixture-note"}]}],expected:"UNSUPPORTED_CONTENT"});
  await compare([user([image(a)]),tool([image(again,true)])],{byteCap:0,reports:{first:0},expected:"success"});
  // SDK-level fixtures also exercise inputs which the DSH adapter would reject
  // before this point, including vision downgrade, and the custom grammar output carrier.
  const grammarTool={name:"reader",description:"reader",parameters:{type:"object",properties:{body:{type:"string"}},required:["body"]},
    constrainedSampling:{type:"grammar",variants:{openai_regex:"[a-z]+"}}};
  const imageBlock={type:"image",mimeType:"image/png",data:"QQ=="};
  const sdkTurns=[{role:"user",content:[imageBlock,text("gap"),imageBlock],timestamp:0},
    {role:"toolResult",toolCallId:"a",toolName:"reader",isError:true,content:[imageBlock,imageBlock],timestamp:0}];
  const turns='([{ role := "user", content := .parts [.inlineData "image/png" "QQ==",.text "gap",.inlineData "image/png" "QQ=="] },'+
    '{ role := "toolResult", toolName := "reader", isError := true, content := .parts [.inlineData "image/png" "QQ==",.inlineData "image/png" "QQ=="] }] : List Turn)';
  for (const vision of [true,false]) for (const grammar of [true,false]) {
    const model={id:"m",api:"openai-responses",provider:"fixture",baseUrl:"https://fixture.invalid",
      input:vision?["text","image"]:["text"],compat:{supportsOpenAIGrammarTools:grammar}};
    const body=await wireCapture(model,{messages:sdkTurns,tools:[grammarTool]});
    assert.equal(body.input.at(-1).type,grammar?"custom_tool_call_output":"function_call_output");
    compareFields(vision,grammar?'(fun name => name == "reader")':'(fun _ => false)',turns,body);
  }
  // Check the right-biased sampler on the actual serialized top-level input.
  const samplingModel={id:"m",api:"openai-responses",provider:"fixture",baseUrl:"https://fixture.invalid",input:["text"]};
  const sampleContext={messages:[{role:"user",content:"sample",timestamp:0}]};
  const built=(await wireCapture(samplingModel,sampleContext)).input;
  let samplingChecks=0;
  for (const [base,level,request] of [[{},{},{}],[{input:[]},{},{}],[{input:[]},{input:null},{}],
      [{input:[]},{input:null},{input:built}],[{temperature:0},{},{temperature:1}]]) {
    const body=await wireCapture({...samplingModel,samplingParams:base,samplingParamsByThinkingLevel:{off:level}},
      sampleContext,{samplingParams:request});
    const args=[built,base,level,request].map(v=>"("+jsonTerm(v)+")").join(" ");
    check.observe("(DshResponsesImages.samplingInput "+args+" == ("+jsonTerm(body.input)+"))",true);
    samplingChecks++;
  }
  console.log(check.write()+" pi-ai image observations, "+sequence+" histories, "+restores+" stock restores, "+dispatches+" SDK handoffs, "+wireChecks+" image-field HTTP comparisons, "+samplingChecks+" sampling-input comparisons");
})().catch(e=>{console.error(e);process.exitCode=1;});
