// Project the fixed adapter predicates, then run the production replay converters
// and binding loop. Hash inputs and outputs are observed at Node's crypto boundary.
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
const {oracle}=require("./oracle.cjs");
const {wireText}=require("./restore-header-compare.cjs");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const native=require("./pinned-image-module.cjs")(compiler,dsh);
const dir="llm/llm-pi-ai/src/",source=dir+"prefix-binding.ts",ast=file(source);
const bind=decl(ast,"bindThinkingToPrefix");
const protocol=decl(ast,"PREFIX_BOUND_API").initializer.getText();
const seed=decl(ast,"DIGEST_SEED").initializer.getText();
function translated(expr,substitutions){
  let s=expr.getText();
  for(const [from,to] of substitutions){assert.ok(s.includes(from),from);s=s.replace(from,to);}
  return s;
}
const signed=only(decl(ast,"signed"),n=>ts.isReturnStatement(n)).expression;
const need=only(bind,n=>ts.isIfStatement(n)&&n.expression.getText().includes("prefixDigests.get(message)")).expression;
const skip=only(bind,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith("api !==")).expression;
const streamFn=decl(file(dir+"adapter.ts"),"streamWithSnapshot");
const manualExpr=decl(streamFn,"manualThinking").initializer;
const functions=[
  "function dpbManual(capable: boolean, enabled: boolean, off: boolean, adaptive: boolean): boolean { return "+
    translated(manualExpr,[["model.reasoning","capable"],["reasoning !== undefined","enabled"],["reasoning !== 'off'","!off"],
      ["(model as Model<'anthropic-messages'>).compat?.forceAdaptiveThinking !== true","!adaptive"]])+"; }",
  "function dpbSeed(): string { return "+seed+"; }",
  "function dpbBound(api: string): boolean { return !("+translated(skip,[["PREFIX_BOUND_API",protocol]])+"); }",
  "function dpbSigned(kind: string, redacted: boolean, signature: boolean): boolean { return "+
    translated(signed,[["block.type","kind"],["block.redacted === true","redacted"],["(block.thinkingSignature ?? '').length > 0","signature"]])+"; }",
  "function dpbRemove(role: string, api: string, kept: boolean, digestAgrees: boolean, signed: boolean): boolean { return "+
    translated(need,[["message.role","role"],["message.api","api"],["PREFIX_BOUND_API",protocol],["index !== kept","!kept"],
      ["prefixDigests.get(message) !== digest","!digestAgrees"],["message.content.some(signed)","signed"]])+"; }"
];
fs.writeFileSync(path.join(out,"DshPrefixProgram.ts"),functions.join("\n")+"\n");
let pairs=[];
function hashRecorder(algorithm){
  assert.equal(algorithm,"sha256");
  const pieces=[],actual=createHash(algorithm);
  return {update(s){assert.equal(typeof s,"string");pieces.push(s);actual.update(s);return this;},digest(format){
    assert.equal(format,"hex");assert.equal(pieces.length,3);assert.equal(pieces[1],"\0");
    const input=pieces.join(""),result=actual.digest(format);
    assert.equal(result,createHash("sha256").update(input).digest("hex"));
    pairs.push([input,result]);return result;
  }};
}
const {bindThinkingToPrefix}=native(source,"bindThinkingToPrefix",{createHash:hashRecorder});
class LlmError extends Error{constructor(message,code){super(message);this.code=code;}}
const {toPiReplayState,toPiAssistant}=native(dir+"replay.ts","toPiReplayState,toPiAssistant",{LlmError});
const defs=["open DshThinkingPrefix PiBody"];
const check=oracle(out,"DshThinkingObservations","DshThinkingPrefix",defs);
const openRound=load(declarations(ast,["openToolRoundAssistant"]),"openToolRoundAssistant");
const roles=["assistant","toolResult","user","system"];
defs.push('private def rowOfRole (s : String) : Row := ⟨0,.obj [("role",.str s)]⟩',
  'private def roleLists : Nat → List (List Row) | 0 => [[]] | n+1 => (roleLists n).flatMap (fun xs => ["assistant","toolResult","user","system"].map (fun s => xs ++ [rowOfRole s]))');
let histories=[[]],suffixCases=0;
for(let len=0;len<=4;len++){
  check.observe('((roleLists '+len+').map (fun ms => ((kept true ms).map Nat.succ).getD 0)).toArray',
    histories.map(ms=>openRound(ms)+1));
  suffixCases+=histories.length;
  histories=histories.flatMap(xs=>roles.map(role=>[...xs,{role}]));
}
const strings=new Map();
function str(s){
  if(/^[ -~]{0,80}$/.test(s))return JSON.stringify(s);
  if(strings.has(s))return strings.get(s);
  const n="dpbS"+strings.size;strings.set(s,n);
  const pieces=s.match(/[ -~]+|[^ -~]+/g)??[""];
  defs.push("private def "+n+" := String.join ["+pieces.map(wireText).join(",")+"]");return n;
}
function value(v){
  if(v===undefined)return "Value.undef";
  if(v===null)return "Value.null";
  if(typeof v==="boolean")return "(.bool "+v+")";
  if(typeof v==="string")return "(.str "+str(v)+")";
  if(typeof v==="number"){assert.ok(Number.isSafeInteger(v));return "(.num ("+v+"))";}
  if(Array.isArray(v))return "(.arr ["+v.map(value).join(",")+"])";
  return "(.obj ["+Object.entries(v).map(([k,x])=>"("+str(k)+","+value(x)+")").join(",")+"])";
}
const api="anthropic-messages", base={systemPrompt:"plan",tools:[{name:"read"}]};
const user=(s="u")=>({role:"user",content:s});
const result=()=>({role:"toolResult",toolCallId:"a",content:[{type:"text",text:"ok"}]});
const make=(a=api)=>({role:"assistant",api:a,provider:"fixture",model:"m",stopReason:"toolUse",content:[
  {type:"text",text:"visible",textSignature:"text-id"},
  {type:"thinking",thinking:"one",thinkingSignature:"sig"},
  {type:"thinking",thinking:"two",redacted:true},
  {type:"thinking",thinking:"plain",thinkingSignature:""},
  {type:"toolCall",id:"a",name:"read",arguments:{},thoughtSignature:"tool-id"}]});
let n=0;
function compare(ctx,messages,lookup,manual,route=api){
  const original={...ctx,messages}, before=JSON.stringify(original), notices=[];
  pairs=[];
  const sent=bindThinkingToPrefix(original,route,lookup,manual,k=>notices.push(k));
  const changed=messages.flatMap((m,i)=>m===sent.context.messages[i]?[]:[i]);
  assert.equal(JSON.stringify(original),before);
  assert.equal(sent.context===original,changed.length===0);
  assert.equal(sent.context.messages===messages,changed.length===0);
  assert.deepEqual(notices,changed.length?[changed.length]:[]);
  const ids=[...new Set(messages)];
  const idx=ids.map((v,id)=>[id,lookup.get(v)]).filter(([,d])=>d!==undefined);
  const hash="dpbHash"+n,lookupFn="dpbRecorded"+n,model="dpbModel"+n;
  defs.push("private def "+hash+" (s : String) := ((["+[...new Map(pairs)].map(([k,v])=>"("+str(k)+","+str(v)+")").join(",")+
    "] : List (String × String)).lookup s).getD \"unobserved\"");
  defs.push("private def "+lookupFn+" (i : Nat) := (["+idx.map(([i,d])=>"("+i+","+str(d)+")").join(",")+"] : List (Nat × String)).lookup i");
  defs.push("private def "+model+" := bindPrefix "+hash+" "+lookupFn+" "+str(route)+" "+manual+" "+value(ctx)+" ["+
    messages.map(m=>"⟨"+ids.indexOf(m)+","+value(m)+"⟩").join(",")+"]");
  check.observe("("+model+".sent.map jsText == ["+sent.context.messages.map(m=>str(JSON.stringify(m))).join(",")+"])",true);
  check.observe(model+".changedAt.toArray",changed);check.observe(model+".notices.toArray",notices);
  check.observe("("+model+".digest == "+(sent.digest===undefined?"none":"some "+str(sent.digest))+")",true);
  check.observe("("+model+".hashInputs == ["+pairs.map(([k])=>str(k)).join(",")+"])",true);
  n++;return sent;
}
const a=make(),b=make(),tool=result(),u=user();
const digest=(ctx,messages)=>bindThinkingToPrefix({...ctx,messages},api,new Map(),false,()=>{}).digest;
const d=digest(base,[u]);
for(const manual of [true,false])for(const suffix of [[],[tool],[tool,result()],[tool,user()],[user(),tool]]){
  compare(base,[u,a,...suffix],new Map(),manual);
  compare(base,[u,a,...suffix],new Map([[a,d]]),manual);
}
compare(base,[u,a,tool],new Map(),false,"openai-responses");
compare(base,[u,make("openai-responses"),b],new Map(),false);
compare(base,[a,a,tool],new Map([[a,digest(base,[])]]),true);
compare(base,[a,b],new Map([[a,digest(base,[])],[b,digest(base,[a])]]),false);
compare(base,[a,b],new Map([[b,digest(base,[a])]]),false);
compare(base,[],new Map(),true);
compare({tools:undefined},[tool],new Map(),false);
const altered=structuredClone(a);
altered.content[1].thinking="alternative private text";
altered.content[2].redacted=true;
altered.content[2].thinking="changed redacted block";
const cleanPrefix=digest(base,[u,a,tool]);
const recordedLater=new Map([[b,cleanPrefix]]);
const left=compare(base,[u,a,tool,b],recordedLater,false);
const right=compare(base,[u,altered,tool,b],recordedLater,false);
assert.deepEqual(left,right);
assert.equal(left.context.messages[3],b);
const unusual={systemPrompt:"plan\u0000🧪\ud800",tools:[{"2":"two","1":"one",z:"quoted\"","\ue020":"\udc00"}]};
compare(unusual,[user("👋"),make()],new Map(),false);
const raw=make();
const durableContent=raw.content.map(x=>x.type==="thinking"?{type:"reasoning",text:x.thinking}:x.type==="text"?{type:"text",text:x.text}:
  {type:"tool-call",id:x.id,name:x.name,arguments:JSON.stringify(x.arguments)});
for(const stored of [d,undefined]){
  const state=toPiReplayState(raw,"m",stored), map=new Map();
  const m=toPiAssistant({role:"assistant",content:durableContent,source:{kind:"model",provider:"fixture",model:"m",replayState:state}},
    reason=>{throw Error(reason);},map);
  assert.equal(map.get(m),stored);
  for(const ctx of [base,{...base,systemPrompt:"amended"},{...base,tools:[]}]){
    compare(ctx,[u,m,tool],map,false);
  }
  compare(base,[u,structuredClone(m)],map,false);
}
async function adapterHistory(){
  const content=native("llm/llm/src/content.ts","contentHasImage");
  const message=native("llm/llm/src/message.ts","extractTextContent");
  const context=native(dir+"context.ts","toPiContext",{...content,...message,toPiAssistant,LlmError,brandString:s=>s});
  const events=native(dir+"stream.ts","toStreamChunks",{toPiReplayState,LlmError,isContextOverflow:()=>false});
  const modelFns=native(dir+"models.ts","conversationUpdates");
  const {Session,session,stockProjections}=require("./session-format-fixture.cjs")(compiler,dsh);
  function restore(messages){
    const events=messages.map((m,seq)=>{
      const source=m.source??(m.role==="tool"?{kind:"tool",callId:m.toolCallId}:{kind:"user"});
      const msg={...m,id:"message-"+seq,source};
      return {type:m.role==="tool"?"tool/result":m.role+"/message",surfaceOp:"append",seq,time:0,
        data:m.role==="user"?msg:{message:msg,...m.role==="assistant"?{turn:0,step:0,stream:[]}:{}}};
    });
    const header={id:"prefix",version:session.SESSION_FORMAT_VERSION,createdAt:0,isSeeded:false};
    return Session.fromRestore("prefix",structuredClone(events),header,0,"detached",stockProjections).deriveMessages();
  }
  let observed,frames=0;
  function atPrefix(original,route,digests,manual,onOmitted){
    const {messages,...ctx}=original;
    const out=bindThinkingToPrefix(original,route,digests,manual,onOmitted);
    const checked=compare(ctx,messages,digests,manual,route);
    assert.deepEqual(checked,out);
    observed={manual,out};
    return out;
  }
  const {PiAiAdapter}=native(dir+"adapter.ts","PiAiAdapter",{...context,...events,...modelFns,...content,
    bindThinkingToPrefix:atPrefix,LlmError,LlmAdapter:class {},attributionHeaders:()=>({}),timeoutOf:()=>undefined,
    idleWatchdog:signal=>({signal,next:i=>i.next(),[Symbol.dispose](){}}),getSupportedThinkingLevels:m=>m.reasoning?["off","high"]:["off"]});
  const question={role:"user",content:[{type:"text",text:"question"}]};
  const toolMessage={role:"tool",toolCallId:"a",content:[{type:"text",text:"ok"}]};
  async function request(messages,{system="plan",capable=true,effort,adaptive=false,route=api}={}){
    const notices=[];let handed;
    const model={id:"m",provider:"fixture",baseUrl:"https://fixture.invalid",input:["text"],api:route,reasoning:capable,
      compat:{forceAdaptiveThinking:adaptive}};
    const snapshot={profiles:new Map([["fixture",{modelErrors:new Map(),piProvider:"fixture"}]]),models:{
      getModel:()=>model,streamSimple(_m,ctx){handed=ctx;return (async function*(){yield {type:"done",message:{...raw,api:route,
        usage:{input:1,output:2,totalTokens:3,cacheRead:0,cacheWrite:0}}};})();}}};
    const adapter=new PiAiAdapter({resolveApiKey:async()=>undefined,onThinkingOmitted:({count})=>notices.push(count)});
    const chunks=[];
    for await(const chunk of adapter.streamWithSnapshot({provider:"fixture",model:"m",messages:restore(messages),system,reasoningEffort:effort},snapshot))chunks.push(chunk);
    frames++;
    assert.equal(handed,observed.out.context);
    const envelope=chunks.at(-1).replayState;
    assert.equal(envelope.response.prefixDigest,observed.out.digest);
    check.observe("Pure.dpbManual "+capable+" "+(effort!==undefined)+" "+(effort==="off")+" "+adaptive,observed.manual);
    return {envelope,notices,handed};
  }
  const first=await request([question]);
  const assistant={role:"assistant",content:durableContent,source:{kind:"model",provider:"fixture",model:"m",replayState:first.envelope}};
  const history=[question,assistant,toolMessage];
  const good=await request(history);
  assert.deepEqual(good.notices,[]);
  const edited=await request(history,{system:"changed"});
  assert.deepEqual(edited.notices,[1]);
  for(const params of [{effort:"high"},{effort:"off"},{effort:"high",adaptive:true},{capable:false}]){
    const out=await request(history,{system:"changed",...params});
    assert.deepEqual(out.notices,params.effort==="high"&&!params.adaptive?[]:[1]);
  }
  assert.deepEqual((await request([question,assistant],{system:"changed",effort:"high"})).notices,[1]);
  const unrelated=await request(history,{route:"openai-responses",system:"changed"});
  assert.equal(unrelated.envelope.response.prefixDigest,undefined);
  return frames;
}
adapterHistory().then(frames=>console.log(n+" replay histories, "+frames+ " restored adapter completions, "+suffixCases+" role suffixes, "+check.write()+" prefix-binding observations"))
  .catch(e=>{console.error(e);process.exitCode=1;});
