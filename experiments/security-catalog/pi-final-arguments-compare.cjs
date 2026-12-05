// Exercise the final parse on a real SDK SSE response and pass its actual
// finished call to the agent's stock scheduler with an inert recording tool.
const assert = require("node:assert/strict");
const path = require("node:path");
const {pathToFileURL} = require("node:url");
const {oracle} = require("./oracle.cjs");

const codes = text => Array.from({length:text.length},(_,i)=>text.charCodeAt(i));
const list = xs => "["+xs.join(",")+"]";
const term = text => list(codes(text));
module.exports = async function compare({out,root,adapter,model,support,processor,ToolCallArgumentsStream,ai,file,load,ts}) {
  const body = tree => tree.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
  const {repairJson} = load(body(ai("utils/json-parse")),"({repairJson})");
  const schemaRoot = path.join(root,"packages/schema/src");
  const fs=require("node:fs"),digest=require("node:crypto").createHash("sha256");
  for(const f of fs.readdirSync(schemaRoot,{recursive:true}).filter(name=>name.endsWith(".ts")).sort()){
    digest.update(f.split(path.sep).join("/")).update("\0").update(fs.readFileSync(path.join(schemaRoot,f))).update("\0");
  }
  assert.equal(digest.digest("hex"),require("./sources.json")["pi:packages/schema/src/"]);
  const {compile} = await import(pathToFileURL(path.join(schemaRoot,"validator.ts")));
  const {formats} = await import(pathToFileURL(path.join(schemaRoot,"formats/index.ts")));
  const validateToolArguments = load(body(ai("utils/validation")),"validateToolArguments",{compile,formats});
  const {executeToolCalls,runToolCall} = load(body(file("agent/src/agent-loop.ts")),"({executeToolCalls,runToolCall})",
    {validateToolArguments,PI_ATTRIBUTION:""});
  const checks=oracle(out,"PiFinalArgumentsObservations","PiFinalArguments",[`open PiFinalArguments PiInvocation PermissionEntry
private def fixtureParse (rows : List (PiFinalArguments.Units × Parsed)) (s : PiFinalArguments.Units) :=
  (rows.lookup s).getD (.thrown [])
private def entryToken (route : PiRoute) (codec : Codec) (g : Gates) (result : FinalArgs) :=
  (invoke route [⟨"fixture",1,1⟩] "fixture" "c|i" g codec true 0 result).map Entry.args
private def value (a : FinalArgs) := match a with | .ok v => v+1 | .bad _ => 0
private def diagnostic (a : FinalArgs) := match a with | .bad d => d.toArray | _ => #[]
`]);
  const inputSchema={type:"object",properties:{value:{type:"number"}},required:["value"],additionalProperties:true};
  const compiled=compile(inputSchema,{formats,coerce:true,unresolvedRefs:"reject"});
  let previews=[], finishedText=[];
  class ObservedArguments extends ToolCallArgumentsStream {
    finish(){finishedText.push(this.text);return super.finish();}
  }
  const {processResponsesStream}=processor(ObservedArguments);
  const stream=adapter({...support,processResponsesStream:(iter,output,sink,...rest)=>
    processResponsesStream(iter,output,{push(event){
      if(event.type==="toolcall_start" || event.type==="toolcall_delta")
        previews.push(structuredClone(event.partial.content[event.contentIndex].arguments));
      sink.push(event);
    }},...rest)});
  const add=(type,fields)=>({type,...fields});
  const samples=[
    {initial:'{"value":',pieces:[["d","5}"]]}, {initial:'{"value":1}',last:'{"value":"8"}'},
    {initial:'{"value":1}',pieces:[["r",'{"value":3}'],["d"," "]]},
    {initial:'{"value":',pieces:[["r",'{"value":2}']]}, {initial:'{"value":6}',pieces:[["r",""]]},
    {initial:'{"amount":"4"}',prepare:"rename"}, {initial:"[]",prepare:"fixed"},
    {initial:"{",prepare:"fixed"}, {initial:"null",prepare:"fixed"}, {initial:"42",prepare:"fixed"},
    {initial:"  \ufeff\u3000",prepare:"fixed"}, {initial:"",last:""}, {initial:"false"},
    {initial:'{"value":7,"text":"a\nb"}'}, {initial:'{"value":7,"text":"a\\qb"}'},
    {initial:'{"value":7,"text":"a\u0000b"}'}, {initial:'{"value":"abc"}'},
    {initial:'{"value":9}',block:true}, {initial:'{"value":9}',last:'{"value":'},
    {initial:'{"value":1,"a":"\ud83e',pieces:[["d",'\udd8a"}']]},
    {initial:'{"value":2}',pieces:[["r",'{"value":']],last:'{"value":3}'}
  ];
  for(const raw of ['"\\u0041"','"\\u12q0"','"\\', '\r\n','\ud83e\udd8a','"a\\\\\\"',...Array.from({length:32},(_,n)=>'"'+String.fromCharCode(n)+'"')]){
    checks.observe("(repair "+term(raw)+").toArray",codes(repairJson(raw)));
  }
  samples.push({initial:'{"value":',pieces:[["d","2}"]],interleave:true},
    {initial:"",noOpen:true,last:'{"value":3}'});
  function frame(e){
    const idx=e.output_index;
    if(e.item){
      const c=e.item;
      const call="(.json ⟨"+JSON.stringify(c.name)+","+JSON.stringify(c.call_id+"|"+c.id)+"⟩)";
      return (e.type.endsWith("added")?".added":".done")+" "+idx+" "+call+" "+term(c.arguments??"");
    }
    return ".argument "+idx+(e.type.endsWith("delta")?" (.delta "+term(e.delta):" (.replace "+term(e.arguments))+")";
  }
  let requests=0,bodies=0;
  for(const sample of samples){
    const pieces=sample.pieces??[], item={type:"function_call",call_id:"c",id:"i",name:"fixture",arguments:sample.initial};
    const closing={...item,arguments:sample.last};
    const events=[add("response.output_item.added",{output_index:0,item}),
      ...pieces.map(([action,v])=>action==="d"?add("response.function_call_arguments.delta",{output_index:0,delta:v}):
        add("response.function_call_arguments.done",{output_index:0,arguments:v})),
      add("response.output_item.done",{output_index:0,item:closing}),add("response.completed",{response:{status:"completed"}})];
    if(sample.noOpen)events.shift();
    if(sample.interleave){
      const other={...item,id:"other",call_id:"s",name:"unregistered",arguments:'{"note":'};
      events.splice(1,0,add("response.output_item.added",{output_index:7,item:other}));
      events.splice(-2,0,add("response.function_call_arguments.delta",{output_index:7,delta:'"side"}'}),
        add("response.output_item.done",{output_index:7,item:{...other,arguments:undefined}}));
    }
    previews=[];finishedText=[];
    const captured=[];
    const result=stream(model,{},{
      apiKey:"sk-fixture-args",maxRetries:0,fetch:async()=>{
        requests++;
        return new Response(events.map(e=>"data: "+JSON.stringify(e)+"\n\n").join("")+"data: [DONE]\n\n",
          {headers:{"content-type":"text/event-stream"}});
      }
    });
    for await(const e of result){if(e.type==="toolcall_end")captured.push(e.toolCall);}
    const final=await result.result();
    assert.equal(final.stopReason,"toolUse");assert.equal(captured.length,sample.interleave?2:1);
    const call=final.content[0];assert.equal(call,captured.at(-1));assert.equal(call.id,"c|i");
    if(sample.last==='{"value":"8"}'){
      assert.deepEqual(previews[0],{value:1});assert.deepEqual(call.arguments,{value:"8"});
    }
    const raw=sample.last || pieces.reduce((before,[op,v])=>op==="d"?before+v:v,sample.initial);
    const tokens=["{}"];
    function intern(v){
      const s=JSON.stringify(v);
      if(!tokens.includes(s))tokens.push(s);
      return tokens.indexOf(s);
    }
    const prepare = v => sample.prepare==="fixed"?{value:4}:sample.prepare==="rename"?{value:v.amount}:v;
    const rows=[];
    for(const key of new Set([raw,repairJson(raw)])){
      let parsed;
      try{const v=JSON.parse(key);
        parsed=v!==null && typeof v==="object" && !Array.isArray(v)?".object "+intern(v):".other";
      }catch(e){parsed=".thrown "+term(e.message);}
      rows.push("("+term(key)+","+parsed+")");
    }
    const rawTerm="(closeText "+term(sample.initial)+" "+list(pieces.map(([a,v])=>"."+(a==="d"?"delta":"replace")+" "+term(v)))+" "+term(sample.last??"")+")";
    const product="(finish (fixtureParse "+list(rows)+") 0 "+rawTerm+")";
    const frames=list(events.filter(e=>e.output_index!==undefined).map(frame));
    const completions="(completions 0 none "+frames+")";
    checks.observe("("+completions+".map (fun c => c.text.toArray)).toArray",[codes(finishedText.at(-1))]);
    checks.observe("("+completions+".map (fun c => c.call.id)).toArray",[call.id]);
    if(sample.interleave)checks.observe("((completions 7 none "+frames+").map (fun c => c.text.toArray)).toArray",[codes(finishedText[0])]);
    assert.equal(finishedText.at(-1),raw);
    checks.observe(rawTerm+".toArray",codes(finishedText.at(-1)));checks.observe("(repair "+rawTerm+").toArray",codes(repairJson(raw)));
    checks.observe("value "+product,call.argumentsError?0:intern(call.arguments)+1);
    checks.observe("diagnostic "+product,codes(call.argumentsError??""));
    const prepared=prepare(structuredClone(call.arguments)), preparedId=intern(prepared);
    const expected=compiled.parse(structuredClone(prepared));
    const checked=expected.ok?"some "+intern(expected.value):"none";
    const codec="(⟨fun _ n => if n = "+intern(call.arguments)+" then some "+preparedId+" else none, "+
      "fun _ n => if n = "+preparedId+" then "+checked+" else none⟩ : Codec)";
    const gates="(⟨false,true,true,false,"+!!sample.block+",false⟩ : Gates)";
    const before=structuredClone(call);
    for(const route of ["direct","serial","parallel"]){
      let entered,hookArgs,hooks=0,preparations=0;
      const tool={name:"fixture",parameters:inputSchema,prepareArguments(raw){preparations++;return prepare(raw);},
        execute:async(id,args)=>{assert.equal(id,call.id);assert.equal(args,hookArgs);
          entered=intern(args);bodies++;args.recordingMutation=true;return {content:[],details:{}};}};
      const cfg={toolExecution:route==="serial"?"sequential":"parallel",beforeToolCall:async({args})=>{
        hooks++;hookArgs=args;return {block:!!sample.block};
      }};
      const context={messages:[final],tools:[tool]};
      if(route==="direct")await runToolCall(call,{...cfg,context,assistantMessage:final});
      else await executeToolCalls(context,final,cfg,undefined,async()=>{});
      assert.equal(preparations,1);
      assert.deepEqual(call,before);
      if(sample.last==='{"value":"8"}') assert.equal(entered,intern({value:8}));
      if(call.argumentsError || !expected.ok)assert.equal(hooks,0);
      if(route!=="direct"){
        const batch="batchArgument {} 1 0 0 "+frames+" true true false "+(route==="parallel")+
          ' [⟨"fixture",1,1⟩] '+gates+" "+codec+" true (fixtureParse "+list(rows)+") 0";
        checks.observe("(("+batch+").map (fun e => e.args+1)).getD 0",entered===undefined?0:entered+1);
      }
      checks.observe("((entryToken ."+route+" "+codec+" "+gates+" "+product+").map Nat.succ).getD 0",entered===undefined?0:entered+1);
    }
  }
  assert.ok(bodies>0);
  console.log("Pi final arguments: "+checks.write()+" observations in "+requests+" SDK streams, "+bodies+" inert tool entries");
};
