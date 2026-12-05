// Drive the stock prepare -> compact -> retry -> stream/complete boundary
// offline. Compare every ordered call, including its entire prompt and options.
const assert=require("node:assert/strict");
const [compiler,pi,out]=process.argv.slice(2);
const {core,file,exportsOf,comp,contentText,convertToLlm}=require("./pi-compaction-source.cjs")(compiler,pi);
const {literal,oracle}=require("./oracle.cjs");
const {sliceHead}=exportsOf(core("tools/truncate"),["isHighSurrogate","isLowSurrogate","sliceHead"]);
const render=exportsOf(core("compaction/utils"),["TOOL_RESULT_MAX_CHARS","truncateForSummary","serializeConversation",
  "SUMMARIZATION_SYSTEM_PROMPT","computeFileLists","formatFileOperations"],{sliceHead,contentText});
const normalize=exportsOf(file("ai/src/utils/transcript.ts"),["createInitialSystemMessage","normalizeContext"]);
const retry=exportsOf(file("ai/src/utils/retry.ts"),["buildProviderErrorPattern","NON_RETRYABLE_PROVIDER_LIMIT_ERROR_PATTERN",
  "RETRYABLE_PROVIDER_ERROR_PATTERN","DEFAULT_MAX_AGENT_RETRY_DELAY_MS","retryDelayMs","RetrySleepAbortError",
  "sleep","isRetryableAssistantError","retryAssistantCall"]);
const usage={input:1,output:1,cacheRead:0,cacheWrite:0,totalTokens:2,cost:{input:0,output:0,cacheRead:0,cacheWrite:0,total:0}};
const {combineUsage}=exportsOf(core("usage-totals"),["combineUsage"]);
const now=Date.parse("2025-04-02T00:00:00Z"),stamp=new Date(now).toISOString();
let tick,draw,complete;
const transport=exportsOf(core("compaction/compaction"),["SUMMARIZATION_PROMPT","UPDATE_SUMMARIZATION_INSTRUCTIONS",
  "UPDATE_SUMMARIZATION_PROMPT","TURN_PREFIX_SUMMARIZATION_PROMPT","getSummarizationFailure","createSummarizationOptions",
  "completeSummarization","buildSummarizationContext","generateSummaryWithUsage","generateTurnPrefixSummary","compact"],
  {...retry,...render,...normalize,convertToLlm,contentText,combineUsage,Date:{now:()=>now+tick++},
   uuidv7:()=>"fixture-"+draw++,completeSimple:(...args)=>complete(...args)});
const defs=["open PiSummaryRequest PiContextSecrecy PiContextProjection Lean Fork",
 "private def json (s : String) := (Json.parse s).toOption.getD .null",
 "private def millis (_ : String) : Json := toJson "+now,
 "private def cost (j : Json) := units j.compress",
 "private def output (s : Send) : Json := toJson [toJson (if s.phase == .history then \"history\" else \"turn\"),s.payload.model,s.payload.context,s.payload.options]"];
const checks=oracle(out,"PiSummaryObservations","PiSummaryRequest",defs);
const encoded=new Map();
function json(x){
  const str=JSON.stringify(x);
  if(!encoded.has(str)){const def="value"+encoded.size;encoded.set(str,def);defs.push("private def "+def+" := json "+literal(str));}
  return encoded.get(str);
}
const fields={z:"last",a:{two:2,one:1}};
defs.push("private def args : Arguments := fun _ _ _ obj => if obj == "+json(fields)+" then ["+
  Object.entries(fields).map(([k,v])=>"("+literal(k)+","+literal(JSON.stringify(v))+")").join(",")+"] else []");
const text=text=>({type:"text",text}),msg=message=>({type:"message",message});
const usr=msg({role:"user",content:[text("one"),{type:"image",data:"AA==",mimeType:"fixture"},text("two")],timestamp:3});
const toolCall={type:"toolCall",id:"t",name:"read",arguments:fields};
const ast=msg({role:"assistant",content:[{type:"thinking",thinking:"private thinking"},text("a"),toolCall,text("b")],timestamp:4});
const result=s=>msg({role:"toolResult",toolName:"read",toolCallId:"t",content:[text(s)],timestamp:5});
const tool=result("public tool result"),big=result("x".repeat(1999)+"🌿"+"end");
const hidden=s=>msg({role:"bashExecution",command:s,output:s,timestamp:7,excludeFromContext:true});
const h=hidden("alpha"),j=hidden("🌿extra");
const cp={type:"compaction",firstKeptEntryId:"r0",summary:"earlier checkpoint",tokensBefore:4};
const edit=(target,replacement)=>({type:"context_edit",targetId:target,replacement});
const histories=[[],[usr,cp],[h,usr],[j,usr],[h,ast,tool],[j,ast,tool],[h,usr,ast,tool],[j,usr,ast,tool],
  [usr,ast,tool,usr,cp,usr,ast,big,usr],[usr,h,ast,tool,edit("r0",null),usr],
  [usr,ast,big,usr,ast,tool],[msg({role:"system",content:"old",timestamp:1}),usr,ast,big,usr]];
const paths=histories.map(xs=>xs.map((e,i)=>({...e,id:"r"+i,parentId:i?"r"+(i-1):null,timestamp:stamp})));
const models=[{provider:"sample",id:"m",reasoning:true},{provider:"sample",id:"other",reasoning:false}];
const modes=["ok","retry","length","tool","throw","laterThrow","permanent","aborted","backoffAbort","callbackThrow","exhaust"];
const receipt=(reason,tools=false,err)=>({role:"assistant",stopReason:reason,content:tools?[toolCall]:[text("summary")],
  errorMessage:err,usage});
function answer(mode,p,i){
  if(mode==="throw" || mode==="laterThrow" && p==="turn")return {throw:true};
  if(mode==="length")return {m:receipt("length")};
  if(mode==="tool")return {m:receipt("stop",true)};
  if(mode==="permanent")return {m:receipt("error",false,"fixture permanent failure")};
  if(mode==="aborted")return {m:receipt("aborted")};
  if(mode==="exhaust" || ["retry","backoffAbort","callbackThrow"].includes(mode) && i===0)
    return {m:receipt("error",false,"server_busy"),delay:mode==="backoffAbort"?"abort":mode==="callbackThrow"?"failed":"proceed"};
  return {m:receipt("stop")};
}
function leanReply(mode,p,i){
  const a=answer(mode,p,i);if(a.throw)return ".failed";
  return "(replyOf "+json(a.m)+" "+retry.isRetryableAssistantError(a.m)+" ."+(a.delay??"proceed")+")";
}
for(const mode of modes){
  const bodies=["history","turn"].map(p=>"  | ."+p+" => if i = 0 then "+leanReply(mode,p,0)+" else "+leanReply(mode,p,1));
  defs.push("private def "+mode+"Script : Phase → Request → Nat → PiSummaryRequest.Reply := fun phase _ i => match phase with");
  defs.push(...bodies);
}
const toOpt=x=>x===undefined?"none":"(some "+json(x)+")", optStr=x=>x===undefined?"none":"(some "+literal(x)+")";
let runs=0,actualCalls=0;
const schedules=new Set(),failures=new Set();
async function trial(pathIdx,keep,mode){
  const rows=paths[pathIdx],prep=comp.prepareCompaction(rows,{keepRecentTokens:keep});
  const model=models[runs%2],contextKey=runs%3?"fixture-key":undefined,headers=runs%3?{"X-Test":"abc"}:undefined;
  const focus=runs%2?"focus on files":"",thinking=runs%3?"high":"off",env=runs%2?{TEST:"v"}:undefined;
  const sessionId=[undefined,"","existing"][runs%3];
  const ctl=new AbortController(),observed=[],counter={history:0,turn:0};
  draw=0;tick=0;
  complete=async(m,ctx,opts)=>{
    const p=ctx.messages[1].content[0].text.startsWith("# Conversation\n")?"turn":"history";
    assert.equal(opts.signal,ctl.signal);
    observed.push([p,m,ctx,{...opts,signal:"same-abort-signal"}]);
    const a=answer(mode,p,counter[p]++);
    if(a.throw)throw Error("fixture: producer threw");
    return a.m;
  };
  const stream=async(...args)=>({result:()=>complete(...args)});
  let failed=false;
  if(prep){
    try{await transport.compact(prep,model,contextKey,headers,focus,ctl.signal,thinking,runs%2?stream:undefined,env,
      {enabled:true,maxRetries:2,baseDelayMs:0}, {onRetryScheduled:()=>{
        if(mode==="backoffAbort")ctl.abort();
        if(mode==="callbackThrow")throw Error("fixture: callback threw");
      }},sessionId);}
    catch(e){
      assert.match(String(e),/fixture: (producer|callback) threw|failed:|attempted to call a tool/);
      failed=true;
    }
  }
  if(failed)failures.add(mode);
  schedules.add(Object.keys(counter).filter(k=>counter[k]).join("+"));
  actualCalls+=observed.length;
  const call="caller"+runs++;
  defs.push("private def "+call+" : Caller := ⟨"+[json(model),toOpt(contextKey),toOpt(headers),toOpt(env),optStr(thinking),optStr(sessionId),toOpt("same-abort-signal")].join(",")+"⟩");
  const term="sends millis cost args "+literal(focus)+" (fun i => "+now+"+i) (fun i => \"fixture-\"++toString i) "+
    call+" "+mode+"Script "+keep+" 2 path"+pathIdx;
  checks.observe("(("+term+").map output == ["+observed.map(json).join(",")+"])",true);
}
async function main(){
  paths.forEach((r,i)=>defs.push("private def path"+i+" : List Json := ["+r.map(json).join(",")+"]"));
  for(let i=0;i<paths.length;i++)for(const keep of [0,4,15,20000])await trial(i,keep,"ok");
  for(const mode of modes.slice(1))await trial(6,0,mode);
  assert.deepEqual([...schedules].sort(),["","history","history+turn","turn"]);
  for(const mode of ["length","tool","throw","laterThrow","permanent","callbackThrow","exhaust"])assert.ok(failures.has(mode),mode);
  assert.ok(retry.isRetryableAssistantError(receipt("error",false,"server_busy")));
  for(const s of ["x".repeat(2000),"x".repeat(2001),"x".repeat(1999)+"🌿z"]){
    const m=result(s).message;
    checks.observe("(toJson (serialize args .history ["+json(m)+"]) == "+json(render.serializeConversation([m]))+")",true);
  }
  console.log(checks.write()+" Pi summary comparisons, "+runs+" compactions, "+actualCalls+" captured completion or stream calls.");
}
main().catch(e=>{console.error(e);process.exitCode=1;});
