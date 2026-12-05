// Fixed-source, offline recording and compaction. No shell or model is invoked.
const assert = require("node:assert/strict");
const [compiler,pi,out] = process.argv.slice(2);
const {file,methods,load,declarations} = require("./source-fixture.cjs")(compiler,pi);
const {api} = require("./pi-session-source.cjs")(compiler,pi);
const {oracle,literal} = require("./oracle.cjs");
const core = p=>file("coding-agent/src/core/"+p+".ts");
function exportsOf(tree,names,env={}){return load(declarations(tree,names),"({"+names.join(",")+"})",env);}
const {convertToLlm} = exportsOf(core("messages"),["COMPACTION_SUMMARY_PREFIX","COMPACTION_SUMMARY_SUFFIX",
  "BRANCH_SUMMARY_PREFIX","BRANCH_SUMMARY_SUFFIX","bashTruncationNote","bashExecutionToText","convertToLlm"]);
const {contentText} = exportsOf(file("ai/src/utils/text.ts"),["contentText"]);
const transcript=exportsOf(file("ai/src/utils/transcript.ts"),["isSystemMessage","getCurrentTools","getCurrentSystemMessage"],{contentText});
const ops=exportsOf(core("compaction/utils"),["createFileOps","addFileOp","extractFileOpsFromMessage"]);
const comp=exportsOf(core("compaction/compaction"),["ESTIMATED_IMAGE_CHARS","estimateTextAndImageContentChars",
  "estimateTokens","isCutPointMessage","isTurnStartMessage","isTurnStartEntry","findValidCutPoints","findTurnStartIndex",
  "findCutPoint","isProjectedTurnStart","findProjectedTurnStartIndex","findProjectedCutPoint","calculateContextTokens",
  "getAssistantUsage","getLastAssistantUsageInfo","estimateContextTokens","estimateProjectedContextTokens",
  "extractFileOperations","getMessagesFromProjectedEntryForCompaction","prepareCompaction"],{...api,...transcript,...ops});
const stamp="2025-01-01T00:00:00.000Z";
const Session = methods(core("agent-session"),["recordBashResult","_flushPendingBashMessages"],{Date:{now:()=>Date.parse(stamp)}});
const recordInputs=[];
function recorded(command,result,hidden,streaming){
  recordInputs.push({command,result,hidden});
  const received=[];
  const sm=Object.assign(new Session(),{isStreaming:streaming,sessionManager:{appendMessage:m=>received.push(m)},
    _refreshFinalizedContext:()=>{},_pendingBashMessages:[]});
  sm.recordBashResult(command,result,{excludeFromContext:hidden});
  assert.equal(received.length,streaming?0:1);
  sm._flushPendingBashMessages();
  assert.equal(received.length,1);
  return received[0];
}
const text=s=>({type:"text",text:s});
const user=s=>({role:"user",content:s,timestamp:1});
const assistant={role:"assistant",content:[text("answer"),{type:"toolCall",name:"read",id:"t",arguments:{path:"file"}}],timestamp:2};
const result={role:"toolResult",toolName:"read",toolCallId:"t",content:[text("result")],timestamp:3};
const system={role:"system",content:"prompt",sections:{test:"hi"},timestamp:0};
const entry=(type,fields)=>({type,...fields});
const msg=message=>entry("message",{message});
const pathOf=xs=>xs.map((x,i)=>({...x,id:"r"+i,parentId:i?"r"+(i-1):null,timestamp:stamp}));
const cut=(index,summary)=>entry("compaction",{firstKeptEntryId:"r"+index,summary,tokensBefore:5});
const edit=(index,replacement)=>entry("context_edit",{targetId:"r"+index,replacement});
const receipts=[
  recorded("alpha",{output:"",exitCode:0},true,false),
  recorded("β",{output:"🔐".repeat(13),cancelled:true,truncated:true,fullOutputError:"sample"},true,true),
  recorded("public",{output:"👋",exitCode:3,truncated:true,fullOutputPath:"/log"},false,true),
  recorded("empty",{output:"",cancelled:true,truncated:true,fullOutputError:"io"},false,false),
  recorded("new",{output:"ok",exitCode:0,truncated:true},false,false)];
const h=msg(receipts[0]),j=msg(receipts[1]),u=msg(user("prompt")),a=msg(assistant),r=msg(result),meta=entry("custom",{data:1});
const seq=x=>[msg(system),u,x,meta,a,r,u,edit(4,null),edit(5,null),a];
const histories=[[],[h],[j],seq(h),seq(j),[a,r,h,meta],[u,h,a,edit(2,null)],
  [u,h,a,edit(2,null),edit(0,{content:"new"})],[u,h,a,edit(2,null),edit(2,{content:"again"}),u],
  [u,h,a,edit(1,{content:"edited"}),u,edit(1,null),a],
  [u,meta,h,a,cut(1,"one"),a,cut(1,"two"),h,r,u],[u,h,cut(0,"final")],
  [msg(receipts[2]),msg(receipts[3]),msg(receipts[4]),entry("custom_message",{content:"hi",customType:"k",display:false}),
    entry("branch_summary",{fromId:"r1",summary:"branch"}),msg({role:"user",content:[{type:"image",data:"AA==",mimeType:"x"}],timestamp:0}),a,r]];
const defs=["open PiContextSecrecy PiContextProjection Lean Fork",
  "private def json (s : String) := (Json.parse s).toOption.getD .null",
  "private def millis (_ : String) : Json := toJson "+Date.parse(stamp),
  "private def jsLength (v : Json) := units v.compress",
  "private def cutJson (c : Cut) := toJson [toJson c.firstKept,toJson c.turnStart,toJson c.split]",
  "private def prepJson : Option (String × Bool × List Json × List Json) → Json",
  "  | none => .null",
  "  | some (id,split,h,t) => toJson [toJson id,toJson split,toJson h,toJson t]"];
const checks=oracle(out,"PiSecrecyObservations","PiContextSecrecy",defs);
const json=j=>"(json "+literal(JSON.stringify(j))+")";
const observe=(term,v)=>checks.observe("("+term+" == "+json(v)+")",true);
for(const [i,{command,result,hidden}] of recordInputs.entries()){
  observe("PiContextText.recorded "+literal(command)+" "+json(result)+" "+Date.parse(stamp)+" "+hidden,receipts[i]);
}
let windows=0;
const summaryView=p=>p?[p.firstKeptEntryId,p.isSplitTurn,convertToLlm(p.messagesToSummarize),convertToLlm(p.turnPrefixMessages)]:null;
for(const [i,history] of histories.entries()){
  const rows=pathOf(history), id="trial"+i;
  const p=api.buildSessionProjection(rows);
  defs.push("private def "+id+" : List Json := ["+rows.map(json).join(",")+"]");
  defs.push("private def "+id+"P := projectPath millis "+id);
  defs.push("private def "+id+"V := "+id+"P.entries.map fun (e,ms) => projected millis jsLength e ms");
  observe("toJson ("+id+"P.entries.flatMap Prod.snd |>.filterMap convert)",convertToLlm(p.messages));
  const rawMs=rows.flatMap(api.sessionEntryToContextMessages);
  observe("toJson (("+id+".flatMap (messagesFor millis)).map (tokens jsLength))",rawMs.map(comp.estimateTokens));
  const bounds=new Set([0,1,5,20,10000]);
  for(const budget of bounds){
    const prep=comp.prepareCompaction(rows,{keepRecentTokens:budget});
    observe("prepJson (fromPath millis jsLength "+id+" "+budget+")",summaryView(prep));
    for(const [s,e] of [[0,rows.length],[Math.min(1,rows.length),Math.max(Math.min(1,rows.length),rows.length-1)]]){
      const c=comp.findCutPoint(rows,s,e,budget);
      observe("cutJson (observation ("+id+".map (entryView millis jsLength)) "+s+" "+e+" "+budget+").1",
        [c.firstKeptEntryIndex,c.turnStartIndex,c.isSplitTurn]);
      const limit=Math.min(e,p.entries.length), start=Math.min(s,limit);
      const projected=comp.findProjectedCutPoint(p.entries,start,limit,budget);
      observe("cutJson (projectedCut "+id+"V "+start+" "+limit+" "+budget+")",
        [projected.firstKeptEntryIndex,projected.turnStartIndex,projected.isSplitTurn]);
      windows++;
    }
  }
}
for(const budget of [0,1,5,20,10000]){
  const xs=pathOf(seq(h)),ys=pathOf(seq(j));
  assert.notDeepEqual(xs,ys);
  assert.deepEqual(summaryView(comp.prepareCompaction(xs,{keepRecentTokens:budget})),
    summaryView(comp.prepareCompaction(ys,{keepRecentTokens:budget})));
}
console.log("Generated "+checks.write()+" Pi context checks over "+histories.length+" histories and "+windows+" raw/projected cut-window pairs.");
// Capture the summary request at the stock completion boundary. Only time
// and the completion itself are replaced. All ordinary prompt building runs.
const fixedDate={now:()=>Date.parse(stamp)};
const normalized=exportsOf(file("ai/src/utils/transcript.ts"),["createInitialSystemMessage","normalizeContext"]);
const serializer=exportsOf(core("compaction/utils"),["TOOL_RESULT_MAX_CHARS","truncateForSummary","serializeConversation",
  "SUMMARIZATION_SYSTEM_PROMPT"],{contentText});
const stop=Symbol("captured");
let request;
const summary=exportsOf(core("compaction/compaction"),["SUMMARIZATION_PROMPT","UPDATE_SUMMARIZATION_INSTRUCTIONS",
  "UPDATE_SUMMARIZATION_PROMPT","createSummarizationOptions","buildSummarizationContext","generateSummaryWithUsage"],
  {...normalized,...serializer,convertToLlm,Date:fixedDate,
   completeSummarization:async(_,ctx)=>{request=ctx;throw stop;}});
async function capture(rows,previous){
  request=undefined;
  try{await summary.generateSummaryWithUsage(rows,{},undefined,undefined,undefined,undefined,"focus",previous);}
  catch(err){if(err!==stop)throw err;}
  assert.ok(request);
  return request;
}
async function verifyConsumers(){
  const SDK=(block)=>exportsOf(core("sdk"),["convertToLlmWithBlockImages"],
    {convertToLlm,settingsManager:{getBlockImages:()=>block}}).convertToLlmWithBlockImages;
  let comparisons=0;
  for(const previous of [undefined,"public previous summary"]){
    const streams=[receipts[0],receipts[1],receipts[2]].map(m=>[user("shared"),m,assistant,result]);
    const first=await capture(streams[0],previous);
    assert.deepEqual(first,await capture(streams[1],previous));
    assert.notDeepEqual(first,await capture(streams[2],previous));
    comparisons+=2;
    for(const block of [false,true]){
      const sdk=SDK(block);
      assert.deepEqual(sdk(streams[0]),sdk(streams[1]));
      assert.notDeepEqual(sdk(streams[0]),sdk(streams[2]));
      comparisons+=2;
    }
  }
  console.log(comparisons+" source comparisons passed at the SDK conversion and summary-completion boundaries.");
}
verifyConsumers().catch(e=>{console.error(e);process.exitCode=1;});
