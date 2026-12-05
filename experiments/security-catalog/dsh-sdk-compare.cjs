const {wireText}=require("./restore-header-compare.cjs");
function eventTerm(e,value){
  const i=wireText(String(e.contentIndex)), f=term=>"(DshSdkEvents.Event.frame ("+term+"))";
  switch(e.type){
    case "start":return f(".start");
    case "text_start":case "thinking_start":return f(".textStart "+i+" "+(e.type==="thinking_start"));
    case "text_delta":case "thinking_delta":return f(".textDelta "+i+" "+(e.type==="thinking_delta")+" "+wireText(e.delta));
    case "text_end":case "thinking_end":return f(".textEnd "+i+" "+(e.type==="thinking_end")+" "+wireText(e.content));
    case "toolcall_start":return f(".toolStart "+i+" "+value(e.partial));
    case "toolcall_delta":return f(".toolDelta "+i+" "+wireText(e.delta));
    case "toolcall_end":return f(".toolEnd "+i+" "+value(e.toolCall));
    case "done":return "(.done "+value(e.message)+")";
    case "error":return "(.error "+value(e.error)+")";
    default:throw Error(e.type);
  }
}
module.exports={eventTerm};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
  const {createHash}=require("node:crypto");
  const [compiler,dsh,out]=process.argv.slice(2),pi=process.env.PI_ROOT;
  const {oracle}=require("./oracle.cjs"),{file,load}=require("./source-fixture.cjs")(compiler,dsh);
  const {ts,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
  const native=require("./pinned-image-module.cjs")(compiler,dsh),dir="llm/llm-pi-ai/src/";
  class LlmError extends Error{constructor(message,code){super(message);this.code=code;}}
  const helpers=native("llm/llm/src/error.ts","isContextWindowExceededError,isQuotaExceededError,EMPTY_RESPONSE_CODE,QUOTA_EXCEEDED_CODE,CONTEXT_WINDOW_EXCEEDED_CODE",{HarnessError:Error});
  const piFile="packages/ai/src/utils/overflow.ts",bytes=fs.readFileSync(path.join(pi,piFile));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),require("./sources.json")["pi:"+piFile]);
  const {isContextOverflow}=load(bytes.toString(),"exports");
  const {toPiReplayState}=native(dir+"replay.ts","toPiReplayState",{LlmError});
  const {toStreamChunks}=native(dir+"stream.ts","toStreamChunks",{...helpers,isContextOverflow,LlmError,toPiReplayState,brandString:x=>x});
  const {BlockAssembler}=native("llm/llm/src/assembler.ts","BlockAssembler",{brandString:s=>s});
  const stream=file(dir+"stream.ts"),regexes=[];
  function collect(n){if(ts.isRegularExpressionLiteral(n))regexes.push(n.getText());ts.forEachChild(n,collect);}
  collect(decl(stream,"classifyPiAiError"));
  regexes.push(...Object.values(require("./dsh-overflow-rules.cjs")(compiler,dsh,pi)).flat());
  function regex(raw){const split=raw.lastIndexOf("/");return new RegExp(raw.slice(1,split),raw.slice(split+1));}
  const leading=regex(decl(stream,"LEADING_HTTP_STATUS").initializer.getText());
  const defs=["open PiBody DshThinkingPrefix DshSdkEvents DshBlockAssembly",
    'private def viewChunk : Chunk → Value\n'+
    '  | .part i (.start t) => .arr [.str "block-start",.str i,.str t]\n'+
    '  | .part i (.delta t x) => .arr [.str (if t then "text-delta" else "reasoning-delta"),.str i,.str x]\n'+
    '  | .part i (.close b) => .arr [.str "block-end",.str i,b]\n'+
    '  | .part i (.call id n a) => .arr [.str "tool-call-delta",.str i,.str id,(n.map Value.str).getD .null,.str a]\n'+
    '  | .usage u => .arr [.str "usage",u]\n  | .finish r m => .arr [.str "finish",r,m]'];
  const checks=oracle(out,"DshSdkObservations","DshSdkEvents",defs);
  const vals=new Map(),q=JSON.stringify;
  function val(v){
    if(v===undefined)return "Value.undef";
    if(v===null)return "Value.null";
    if(typeof v==="string")return "(.str "+wireText(v)+")";
    if(typeof v==="boolean")return "(.bool "+v+")";
    if(typeof v==="number"){assert.ok(Number.isSafeInteger(v));return "(.num ("+v+"))";}
    const expr=Array.isArray(v)?"Value.arr ["+v.map(val).join(",")+"]":"Value.obj ["+Object.entries(v).map(([k,x])=>"("+wireText(k)+","+val(x)+")").join(",")+"]";
    if(!vals.has(expr)){const id="seValue"+vals.size;vals.set(expr,id);defs.push("private def "+id+" := "+expr);}
    return vals.get(expr);
  }
  function view(c){
    const {type,index}=c,i=String(index);
    switch(type){
      case "block-start":return [type,i,c.blockType];
      case "text-delta":case "reasoning-delta":return [type,i,c.text];
      case "block-end":return [type,i,c.block];
      case "tool-call-delta":return [type,i,c.id,c.name??null,c.argumentsDelta];
      case "usage":return [type,c.usage];
      case "finish":return [type,c.reason,c.replayState??null];
      default:throw Error(type);
    }
  }
  const body=[{type:"text",text:"hello"},{type:"thinking",thinking:"private",thinkingSignature:"s"}];
  const usage={input:4,cacheRead:1,cacheWrite:2,output:3,totalTokens:10};
  const msg=(stopReason,extras={})=>({api:"anthropic-messages",provider:"fixture",model:"native",content:body,usage,stopReason,...extras});
  const done=m=>({type:"done",message:m}),error=m=>({type:"error",error:m});
  const tool=(name,id="id",args={})=>({type:"toolCall",name,id,arguments:args});
  const begin=(i,content)=>({type:"toolcall_start",contentIndex:i,partial:{content}});
  const delta=(i,v)=>({type:"toolcall_delta",contentIndex:i,delta:v});
  const close=(i,c)=>({type:"toolcall_end",contentIndex:i,toolCall:c});
  const bad=[close(3,{...tool("A"),argumentsError:"first"}),close(1,{...tool("B"),argumentsError:"second"})];
  let histories=0,pulls=0;
  async function sample(events,options={}){
    const {budget,flip=false,window=100,broken=false,initial=false}=options;
    const id="se"+histories++,controller=new AbortController();
    if(initial)controller.abort();
    let fetched=0;
    async function* source(){for(const e of events){fetched++;yield e;}if(broken)throw new LlmError("source rejected","UPSTREAM");}
    const delivered=[],it=toStreamChunks(source(),window,controller.signal,"requested","digest");
    let ending,abortAtUsage=initial;
    try{
      while(budget===undefined||delivered.length<budget){
        const r=await it.next();if(r.done){ending=".returned";break;}
        delivered.push(r.value);
        if(r.value.type==="usage"&&flip){controller.abort();abortAtUsage=true;}
      }
      if(!ending){await it.return();ending=".cancelled";}
    }catch(e){assert.ok(e instanceof LlmError);ending="(.raised "+wireText(e.code)+" "+wireText(e.message)+")";}
    const terminal=events.findIndex(e=>e.type==="done"||e.type==="error");
    if(terminal>=0)assert.ok(fetched<=terminal+1);
    const ms=events.flatMap(e=>e.type==="done"?[e.message]:e.type==="error"?[e.error,{...e.error,stopReason:"aborted"}]:[]);
    const texts=[...new Set(ms.flatMap(m=>[m.errorMessage??"","pi-ai stream error"]))];
    const status=s=>leading.exec(s)?.[0],all=[...new Set([...texts,...texts.map(s=>status(s)??s)])];
    const matches=regexes.flatMap(r=>all.filter(s=>regex(r).test(s)).map(s=>"("+wireText(r)+","+wireText(s)+")"));
    defs.push("private def "+id+"Env : DshSdkSource.Env := { window := some ("+window+" : Float), test := fun r s => (["+
      matches.join(",")+"] : List (String × String)).contains (r,s) }");
    const config="⟨"+id+"Env,some \"requested\",some \"digest\","+abortAtUsage+"⟩";
    const end=broken?'(.raised "UPSTREAM" "source rejected")':'eof';
    defs.push("private def "+id+"Events : List DshSdkEvents.Event := ["+events.map(e=>eventTerm(e,val)).join(",")+"]");
    defs.push("private def "+id+" := drive "+config+" "+end+" {} "+id+"Events");
    const requests=budget===undefined?delivered.length+1:budget;
    defs.push("private def "+id+"Read := DshSdkEvents.read "+config+" "+end+" {} "+requests+" "+id+"Events");
    checks.observe("("+id+"Read.fetched == "+fetched+")",true);
    const t=id+"Read.trace";
    checks.observe("("+t+".chunks.map (fun c => jsText (viewChunk c)) == ["+delivered.map(c=>wireText(q(view(c)))).join(",")+"])",true);
    checks.observe("("+t+".ending == "+ending+")",true);
    const assembled=new BlockAssembler();for(const c of delivered)assembled.push(c);
    const publicBody=assembled.interruptedBlocks();
    checks.observe("((interrupted (consume "+t+".chunks)).map jsText == ["+publicBody.map(b=>wireText(q(b))).join(",")+"])",true);
    pulls+=delivered.length;return publicBody;
  }
  async function main(){
    const prefix=[{type:"start"},...["text","thinking"].flatMap(k=>[{type:k+"_start",contentIndex:0},{type:k+"_delta",contentIndex:0,delta:"part"},{type:k+"_end",contentIndex:0,content:k}]),
      delta(5,"missing start"),begin(1,[body[0],tool("read","a")]),begin(0,[tool("write","b")]),delta(1,"arg"),delta(0,"other"),
      begin(1,[body[0],tool("","new")]),delta(1,""),begin(1,[body[0]]),delta(1,"again"),close(1,tool("closed","own",{"2":"b","1":"a",x:[null,"\ud800"]}))];
    for(const opts of [{},{budget:0},{budget:3},{budget:17},{budget:50}])await sample([...prefix,done(msg("toolUse")),error(msg("error"))],opts);
    for(const stop of ["stop","length","toolUse","pending","deferred","aborted","error"]){
      await sample([done(msg(stop))]);await sample([...bad,done(msg(stop)),done(msg("length"))]);
    }
    await sample([done(msg("stop",{content:[]}))]);await sample([done(msg("stop"))],{window:2});
    await sample([...bad,done(msg("length",{usage:{...usage,output:0}}))],{window:5});
    for(const text of ["401 denied","insufficient quota","429 busy","413 too large","400 bad request","503 wrapping 401","timeout","stream ended without done","socket closed","other","prompt is too long"]){
      await sample([error(msg("error",{errorMessage:text}))]);
    }
    for(const opts of [{budget:0},{budget:1},{budget:2},{budget:3},{flip:true},{initial:true}]){
      await sample([error(msg("error",{errorMessage:"401 denied"})),done(msg("stop"))],opts);
      await sample([...bad,done(msg("stop"))],opts);
    }
    for(const text of ["Throttling error: prompt too long","400 status code (no body)","401_ignored","401é","model context length exceeded"]){
      await sample([error(msg("error",{provider:"cerebras",errorMessage:text}))]);
    }
    for(const input of [97,98,99])await sample([done(msg("length",{usage:{...usage,input,output:0}}))]);
    for(const budget of [0,1,2,3,4,5,6]){
      const twins=[];
      for(const secret of ["old","new"])twins.push(await sample([
        begin(1,[body[0],tool(secret,secret)]),delta(1,secret),{type:"text_delta",contentIndex:0,delta:"visible"},
        close(1,tool(secret,secret,{field:secret})),{type:"thinking_delta",contentIndex:2,delta:"visible thought"}],{budget}));
      assert.deepEqual(...twins);
    }
    await sample([]);await sample(prefix,{broken:true});await sample([done(msg("stop"))],{broken:true});
    console.log(histories+" SDK iterator traces, "+pulls+" observed yields, "+checks.write()+" Lean comparisons");
  }
  main().catch(e=>{console.error(e);process.exitCode=1;});
}
