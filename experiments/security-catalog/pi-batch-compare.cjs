// Drive the stock batch branches and sinks with an in-memory model stream.
// Releasing pending tools one at a time determines completion order without
// timers. Run the actual history converter on the retained result prefix.
const assert = require("node:assert/strict");
const {literal,oracle} = require("./oracle.cjs");

module.exports = async function compare({file,load,declarations,observeBatch,out}) {
  const agent=file("agent/src/agent-loop.ts");
  const makeRun=observer=>load(declarations(agent,["runLoop","streamAssistantResponse"]),"runLoop",{
    normalizeContext:c=>c,mergeClientIdentity:()=>({}),DEFAULT_AGENT_IDENTITY:{},
    declareToolChanges:(_ctx,msgs)=>msgs,...observeBatch(observer),
  });
  const replay=file("ai/src/api/transform-messages.ts");
  const transform=load(declarations(replay,["NON_VISION_USER_IMAGE_PLACEHOLDER","NON_VISION_TOOL_IMAGE_PLACEHOLDER",
    "replaceImagesWithPlaceholder","downgradeUnsupportedImages","transformMessages"]),"transformMessages",{Date:{now:()=>12345}});
  const defs=["open PiBatch Lean",
    'private def j (s : String) := (Json.parse s).toOption.getD .null',
    'private def dest : PiReplay.Model := ⟨"p","a","m"⟩',
    'private def synthetic (slots : List Slot) (k : Nat) (stop : String) := (PiReplay.synth (PiReplay.replay dest none (.assistant 0 dest stop (slots.map Slot.call) :: originals 1 (slots.take k)))).map (fun c => [c.id,c.name])'];
  const check=oracle(out,"PiBatchObservations","PiBatch",defs);
  const list=xs=>"["+xs.join(",")+"]";
  const json=v=>"(j "+literal(JSON.stringify(v))+")";
  const optional=v=>v===undefined?"none":"(some "+json(v)+")";
  const project=m=>({toolCallId:m.toolCallId,toolName:m.toolName,details:m.details,isError:m.isError});
  const interruption=new Error("fixture sink stopped before acknowledging message_end");
  const turn={provider:"p",api:"a",model:"m"};
  async function trial({kinds,mode="parallel",toolSerial=false,order=[],cut=Infinity,stop="toolUse"}){
    const calls=kinds.map((kind,i)=>({type:"toolCall",id:i===3?"other":"shared",name:kind==="absent"?"not-registered":"probe",arguments:{i}}));
    const msg={role:"assistant",...turn,stopReason:stop,content:[{type:"text",text:"fixture"},...calls]};
    const stream=()=>({result:async()=>msg,async *[Symbol.asyncIterator](){yield {type:"done"};}});
    const gates=calls.map(()=>Promise.withResolvers()), entered=[], finished=[], ended=[], resultMessages=[];
    const records=kinds.map((kind,i)=>{
      const ok=stop!=="length" && ["ok","replace","omit","null"].includes(kind);
      return {toolCallId:calls[i].id,toolName:calls[i].name,details:!ok?{}:kind==="omit"?undefined:kind==="null"?null:{slot:i,final:kind==="replace"},isError:!ok};
    });
    const term=list(records.map(r=>"⟨⟨"+literal(r.toolCallId)+","+literal(r.toolName)+"⟩,"+optional(r.details)+","+r.isError+"⟩"));
    const finalized=[];
    const run=makeRun(f=>{
      const index=calls.indexOf(f.toolCall);
      assert.notEqual(index,-1,"finalization must retain the source call object");
      finalized.push({index,details:f.result.details,failed:f.isError});
    });
    function observePrefix(done,ends){
      const expr="fromMessage "+literal(stop)+" "+literal(mode)+" "+toolSerial+" "+term+" "+list(done)+" "+ends;
      const native=json(resultMessages.map(project));
      check.observe("(toJson ("+expr+") == "+native+")",true);
      const callList=list(calls.map(c=>"⟨"+literal(c.id)+","+literal(c.name)+"⟩"));
      const observations=list(finalized.map(e=>"⟨"+e.index+","+optional(e.details)+","+e.failed+"⟩"));
      const fromJobs="fromCompletions "+literal(stop)+" "+literal(mode)+" "+toolSerial+" "+callList+" "+observations+" "+ends;
      check.observe("toJson ("+fromJobs+") == "+native,true);
    }
    const probe={name:"probe",description:"fixture",parameters:{type:"object",required:["i"],properties:{i:{type:"integer"}}},
      executionMode:toolSerial?"sequential":"parallel",async execute(_id,{i}){
        entered.push(i);
        if(order.length)await gates[i].promise;
        if(kinds[i]==="throw")throw Error("fixture body failure");
        if(kinds[i]==="omit")return {content:[]};
        return {content:[],details:kinds[i]==="null"?null:{slot:i,final:false}};
      }};
    const context={messages:[],tools:[probe]};
    const emit=async e=>{
      if(e.type==="tool_execution_end"){ended.push(e);if(order.length)finished.push(e.result.details.slot);}
      if(e.type==="message_end"&&e.message.role==="toolResult"){
        if(resultMessages.length===cut)throw interruption;
        resultMessages.push(e.message);
      }
    };
    let batch;
    const execution=run(context,[],{model:{},convertToLlm:m=>m,toolExecution:mode,
      beforeToolCall:async({args})=>({block:kinds[args.i]==="block"}),
      afterToolCall:async({args})=>kinds[args.i]==="replace"?{details:{slot:args.i,final:true}}:undefined,
      finishTurn:t=>{batch=t.toolResults;return {action:"end"};},
    },undefined,emit,stream);
    // Attach immediately so expected sink interruptions never escape the fixture.
    const complete=execution.then(()=>true,e=>{if(e!==interruption)throw e;return false;});
    if(order.length){
      await new Promise(resolve=>setImmediate(resolve));
      assert.deepEqual(entered,calls.map((_,i)=>i));
      for(const i of order){
        gates[i].resolve();
        await new Promise(resolve=>setImmediate(resolve));
        if(finished.length<calls.length)observePrefix(finished,calls.length);
      }
      assert.deepEqual(finished,order);
    }
    const returned=await complete;
    if(returned){
      assert.deepEqual(batch,resultMessages);
      assert.ok(resultMessages.every((m,i)=>m===batch[i]));
      assert.deepEqual(context.messages.filter(m=>m.role==="toolResult"),resultMessages);
    } else assert.equal(resultMessages.length,cut);
    // Serial finalization is in input order. Once parallel publication begins,
    // all input promises have settled, including immediate and failed calls.
    const seq=mode==="sequential"||toolSerial||stop==="length";
    const done=order.length?finished:calls.map((_,i)=>i).slice(0,seq?ended.length:calls.length);
    observePrefix(done,Math.min(calls.length,cut));
    const kept=resultMessages.length;
    // The image-downgrade pass can copy genuine messages. Mark source rows
    // so a copy is distinguishable from a newly synthesized receipt.
    const target={provider:"p",api:"a",id:"m",input:["text"]};
    const tagged=resultMessages.map((row,i)=>({...row,fixtureSourceOrdinal:i}));
    const converted=transform([msg,...tagged],target);
    const clearTags=converted.map(({fixtureSourceOrdinal,...row})=>row);
    assert.deepEqual(clearTags,transform([msg,...resultMessages],target));
    const synthetic=converted.filter(m=>m.role==="toolResult"&&!Object.hasOwn(m,"fixtureSourceOrdinal"))
      .map(m=>[m.toolCallId,m.toolName]);
    check.observe("toJson (synthetic "+term+" "+kept+" "+literal(stop)+") == "+json(synthetic),true);
  }
  function permutations(xs){
    if(!xs.length)return [[]];
    return xs.flatMap((v,i)=>permutations(xs.filter((_,j)=>j!==i)).map(t=>[v,...t]));
  }
  for(const order of permutations([0,1,2])) for(const cut of [0,1,2,Infinity])
    await trial({kinds:["ok","replace","ok"],order,cut});
  for(const mode of ["sequential","parallel"])for(const toolSerial of [true,false])
    for(const stop of ["toolUse","length","error","aborted"])for(const cut of [0,2,Infinity])
      await trial({kinds:["replace","block","absent","throw","omit","null","ok"],toolSerial,mode,stop,cut});
  await trial({kinds:[]});
  console.log("Pi batch publication and replay observations:",check.write());
};
