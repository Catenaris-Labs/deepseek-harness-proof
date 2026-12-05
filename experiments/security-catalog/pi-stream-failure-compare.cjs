// HTTP 200 responses from an in-memory SDK Fetch, with actual SSE decoding,
// Pi's stream processor and runLoop. Observe tool-batch entry without running a tool.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {oracle} = require("./oracle.cjs");
const {leanString} = require("./pi-body-compare.cjs");

module.exports = async function compare({out,root,folder,get,ai,api,file,load,ts,adapter,lazy,Handler,Manager,streamAssistantResponse}) {
  const shared = ai("api/openai-responses-shared");
  // Compile the stock incremental argument parser with its stock final parser.
  // Type-only imports disappear; parseToolCallArguments never calls partialParse.
  const moduleBody = tree => tree.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
  const parseToolCallArguments=load(moduleBody(ai("utils/json-parse")),"parseToolCallArguments");
  const ToolCallArgumentsStream=load(moduleBody(ai("utils/streaming-json")),"ToolCallArgumentsStream",{parseToolCallArguments});
  let nativeOpen;
  class ObservedSet extends Set {
    constructor(...args) { super(...args); nativeOpen=this; }
  }
  const processor = Parser => get(shared,["processResponsesStream","mapStopReason","appendReasoningRemovals",
    "customInput","appendCustomInput","closeCustomInput","sendCustomInput","encodeTextSignatureV1"],{
    ...get(ai("api/constrained-sampling"),["grammarToolInputJsonStart","appendGrammarToolInputJsonDelta","closeGrammarToolInputJson"]),
    ToolCallArgumentsStream:Parser,Set:ObservedSet,...get(ai("models"),["calculateCost"])
  });
  const {processResponsesStream}=processor(ToolCallArgumentsStream);
  const support = {...get(ai("utils/headers"),["headersToRecord"]),...get(api,["applyServiceTierPricing","getServiceTierCostMultiplier"])};
  const checks = oracle(out,"PiStreamFailureObservations","PiStreamFailure",["open PiStreamFailure PiErrorDisplay"]);
  const model = {id:"fixture",provider:"openai",api:"openai-responses",baseUrl:"https://api.openai.com/v1",
    cost:{input:0,output:0,cacheRead:0,cacheWrite:0}};
  const add=(i,item)=>({type:"response.output_item.added",output_index:i,item});
  const done=(i,item)=>({type:"response.output_item.done",output_index:i,item});
  const text={type:"message",id:"m"};
  const first={type:"custom_tool_call",id:"item1",call_id:"one",name:"fixture",input:"seed"};
  const second={...first,id:"item2",call_id:"two",name:"second"};
  const json={type:"function_call",call_id:"j",id:"args",name:"lookup",arguments:'{"value":'};
  const base=[add(0,text),{type:"response.output_text.delta",output_index:0,delta:"partial 🦊"},
    add(1,first),{type:"response.custom_tool_call_input.delta",output_index:1,delta:" next"}];
  const closed=done(1,{...first,input:"seed next"});
  const completed={type:"response.completed",response:{status:"completed"}};
  const incomplete=reason=>({type:"response.incomplete",response:{status:"incomplete",incomplete_details:{reason}}});
  const failed=extra=>({type:"response.failed",response:{status:"failed",...extra}});
  function itemEvents(events){
    return "["+events.filter(e=>["response.output_item.added","response.output_item.done"].includes(e.type)).map(e=>{
      let item;
      switch(e.item.type){
        case "message": item=".text";break;
        case "reasoning": item=".reasoning";break;
        case "custom_tool_call":case "function_call":{
          const c=e.item;
          const kind=c.type==="custom_tool_call"?"custom":"json";
          item="(."+kind+" ⟨"+leanString(c.name)+","+leanString(c.call_id+"|"+c.id)+"⟩)";
          break;
        }
        default: item=".ignored";
      }
      return "."+e.type.split(".").at(-1)+" "+e.output_index+" "+item;
    }).join(",")+"]";
  }
  const cases = [
    {end:[],expr:'afterStream false "pending" "" [] false'},
    {end:[failed({error:{code:"service",message:"unavailable"}})],err:'.provider true "service" "unavailable" ""'},
    {end:[failed({error:{},incomplete_details:{reason:"other"}})],err:'.provider true "" "" "other"'},
    {end:[failed({incomplete_details:{reason:"busy"}})],err:'.provider false "" "" "busy"'},
    {end:[failed({})],err:'.provider false "" "" ""'},
    {end:[{type:"error",code:"internal",message:"stopped"}],err:'.event "internal" "stopped"'},
    {end:[add(2,second),completed],expr:'afterStream true "toolUse" "" [⟨"fixture","one|item1"⟩,⟨"second","two|item2"⟩] false'},
    {end:[closed,add(2,second),completed],expr:'afterStream true "toolUse" "" [⟨"second","two|item2"⟩] false'},
    {end:[closed,failed({error:{code:"late",message:"subscription_sharing_usage_limit_exceeded"}})],
      err:'.provider true "late" "subscription_sharing_usage_limit_exceeded" ""'},
    {end:[closed,incomplete("content_filter")],expr:'afterStream true "error" "Response incomplete: content_filter" [] false'},
    {end:[closed,incomplete("")],expr:'afterStream true "error" "Response incomplete without a provider reason" [] false'},
    {end:[done(3,second),completed],expr:'afterStream true "toolUse" "" CALLS false'},
    {end:[add(2,{...second,call_id:first.call_id,id:first.id}),closed,completed],expr:'afterStream true "toolUse" "" CALLS false'},
    {end:[closed,add(2,json),{type:"response.function_call_arguments.delta",output_index:2,delta:"5}"},
      completed],expr:'afterStream true "toolUse" "" CALLS false'},
    {end:[closed,add(2,json),done(2,{...json,arguments:'{"value":5}'}),failed({})],err:'.provider false "" "" ""'},
    {end:[closed,completed],cancel:true,expr:'afterStream true "toolUse" "" CALLS true'},
    {end:[completed],cancel:true,expr:'afterStream true "toolUse" "" CALLS true'},
    {end:[closed,completed],control:true}
  ];
  let serial=0;
  for(const c of cases) for(const flushed of [false,true]){
    const journal=path.join(folder,"sse-"+(++serial)+".jsonl");
    if(flushed)fs.writeFileSync(journal,"");
    const manager=Object.assign(new Manager(),{persist:true,flushed,sessionFile:journal,fileEntries:[],byId:new Map(),leafId:null});
    const session=Object.assign(new Handler(),{sessionManager:manager,_entryIdsByMessage:new Map(),_eventListeners:[],
      _extensionRunner:{emit:async()=>{},emitMessageEnd:async()=>undefined}});
    let prefix, entered=0, posts=0;
    const wrapped=adapter({...support,processResponsesStream:async(iter,output,...rest)=>{
      try{return await processResponsesStream(iter,output,...rest);}
      finally{prefix=structuredClone(output.content);}
    }});
    const controller=new AbortController();
    const opts={signal:controller.signal,onProviderStreamEvent:e=>{
      if(c.cancel && e.type==="response.completed")controller.abort();
    },apiKey:"sk-fixture-stream",maxRetries:0,fetch:async()=>{
      posts++;
      const data=[...base,...c.end].map(e=>"data: "+JSON.stringify(e)+"\n\n").join("")+"data: [DONE]\n\n";
      return new Response(data,{headers:{"content-type":"text/event-stream"}});
    }};
    const source=()=>lazy.lazyStream(model,async()=>wrapped(model,{},opts));
    const {runLoop}=get(file("agent/src/agent-loop.ts"),["runLoop"],{
      streamAssistantResponse,declareToolChanges:(_ctx,queued)=>queued,
      executeToolCalls:async()=>{entered++;return {messages:[],terminate:true};}
    });
    const trace=[],messages=[],context={messages:[]};
    await runLoop(context,messages,{model,convertToLlm:async msgs=>msgs,finishTurn:async()=>({action:"end"})},
      undefined,async e=>{
        trace.push(e.type);
        if(["message_start","message_update","message_end"].includes(e.type)) await session._handleAgentEvent(e);
      },source);
    assert.equal(posts,1);assert.equal(messages.length,1);assert.equal(context.messages[0],messages[0]);
    assert.deepEqual(trace.slice(-3),["message_end","turn_end","agent_end"]);
    const row=JSON.parse(fs.readFileSync(journal,"utf8").trim()).message;
    assert.deepEqual(row,JSON.parse(JSON.stringify(messages[0])));
    assert.equal(prefix?.[0].text,"partial 🦊");assert.equal(prefix[1].arguments.input,"seed next");
    assert.deepEqual(row.content,prefix);
    assert.equal(entered,c.control?1:0);
    const events=itemEvents([...base,...c.end]);
    const calls="(pendingCalls "+events+")";
    const expected=[...nativeOpen];
    for(const field of ["name","id"]){
      checks.observe("("+calls+".map OpenCall."+field+").toArray",expected.map(b=>b[field]));
    }
    if(c.control || c.expr){
      const exitArgs=(c.expr ?? 'afterStream true "toolUse" "" CALLS false').replace("afterStream ","")
        .replace(/\[.*\]|CALLS/g,events);
      checks.observe("(finalGate {} 1 true "+exitArgs+" true).isSome",entered>0);
    }
    if(c.control){assert.equal(row.stopReason,"toolUse");continue;}
    const f=c.err?"("+c.err+" : Failure)":"(("+c.expr.replace(/\[.*\]|CALLS/g,calls)+").getD (.ordinary \"missing\"))";
    const before="(["+prefix.map(b=>leanString(JSON.stringify(b))).join(",")+"] : List String)";
    const result="(caught "+before+" "+!!c.cancel+" "+f+")";
    checks.observe(result+".content.toArray",row.content.map(b=>JSON.stringify(b)));
    checks.observe(result+".result.reason",row.stopReason);
    checks.observe(result+".result.message.toArray",Array.from({length:row.errorMessage.length},(_,i)=>row.errorMessage.charCodeAt(i)));
    checks.observe("(PiSessionAudit.atBatch {} 1 true true "+result+".result.reason true).isSome",entered>0);
  }
  console.log("Pi streamed failure: "+checks.write()+" differential observations in "+serial+" SDK requests");
  await require("./pi-final-arguments-compare.cjs")({out,root,adapter,model,support,processor,ToolCallArgumentsStream,ai,file,load,ts});
};
