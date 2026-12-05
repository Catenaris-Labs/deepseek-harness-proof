// Lower scalar control and extract the returned records, literals and field order.
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const pins=require("./sources.json"),q=JSON.stringify;
function file(name){
  const bytes=fs.readFileSync(path.join(dsh,"packages",name));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),pins["dsh:packages/"+name],name);
  return parse(bytes.toString());
}
const stream=file("llm/llm-pi-ai/src/stream.ts"),errors=file("llm/llm/src/error.ts");
function code(n){
  if(ts.isSatisfiesExpression(n))return code(n.expression);
  if(ts.isStringLiteral(n))return n.text;
  return code(decl(errors,n.getText()).initializer);
}
const reason=decl(stream,"mapStopReason"),classify=decl(stream,"classifyPiAiError"),convert=decl(stream,"toStreamChunks");
const compact=n=>n.getText().replace(/\s/g,"");
const arms=only(convert,ts.isSwitchStatement).caseBlock.clauses;
const arm=k=>arms.find(c=>c.expression.text===k);
assert.deepEqual(arms.map(c=>c.expression.text),["start","text_start","text_delta","text_end","thinking_start","thinking_delta","thinking_end",
  "toolcall_start","toolcall_delta","toolcall_end","done","error"]);
function ordered(n,parts){let rest=compact(n);for(const p of parts){const i=rest.indexOf(p);assert.ok(i>=0,p);rest=rest.slice(i+p.length);}}
ordered(arm("toolcall_start"),["event.partial.content[event.contentIndex]","partial?.type==='toolCall'?partial.id:''",
  "partial?.type==='toolCall'?partial.name:''","toolIds.set(event.contentIndex,{id,name})","yield"]);
ordered(arm("toolcall_delta"),["toolIds.get(event.contentIndex)","known?.id??''","known?.name!==undefined&&known.name.length>0","argumentsDelta:event.delta"]);
ordered(arm("toolcall_end"),["event.toolCall.argumentsError!==undefined","argumentsError??=","break","yield","id:brandString<ToolCallId>(event.toolCall.id)",
  "name:event.toolCall.name","arguments:JSON.stringify(event.toolCall.arguments)"]);
ordered(arm("done"),["yield{type:'usage',usage:mapUsage(event.message.usage)}","argumentsError!==undefined&&event.message.stopReason!=='length'",
  "thrownewLlmError(argumentsError,'MALFORMED_RESPONSE')","yield{type:'finish',reason:mapStopReason(event.message,contextWindow)",
  "replayState:toPiReplayState(event.message,requestedModel,prefixDigest)","return"]);
ordered(arm("error"),["yield{type:'usage',usage:mapUsage(event.error.usage)}","yield{type:'finish',reason:mapStopReason(",
  "callerSignal?.aborted?{...event.error,stopReason:'aborted'}:event.error","return"]);
const patterns=require("./dsh-overflow-rules.cjs")(compiler,dsh,process.env.PI_ROOT);
assert.equal(decl(stream,"LEADING_HTTP_STATUS").initializer.getText(),"/^[45]\\d\\d\\b/");
const program=[],rules=[],flags=[];
for(const stmt of classify.body.statements.filter(ts.isIfStatement)){
  function test(n){
    if(ts.isBinaryExpression(n)&&n.operatorToken.kind===ts.SyntaxKind.BarBarToken)return "("+test(n.left)+" || "+test(n.right)+")";
    assert.ok(ts.isCallExpression(n));const key="f"+flags.length;flags.push(key);
    if(n.expression.getText()==="isQuotaExceededError"){assert.equal(n.arguments[0].text,"message");rules.push("anyMatch env quotaRules message");}
    else{assert.equal(n.expression.name.text,"test");assert.equal(n.expression.expression.kind,ts.SyntaxKind.RegularExpressionLiteral);
      const arg=n.arguments[0].text;assert.ok(["statusSource","message"].includes(arg));rules.push("env.test "+q(n.expression.expression.getText())+" "+arg);}
    return key;
  }
  program.push("  if ("+test(stmt.expression)+") return "+q(code(only(stmt,ts.isReturnStatement).expression))+";");
}
const fallback=classify.body.statements.at(-1);
const template=(n,fields)=>{
  assert.ok(ts.isTemplateExpression(n));return [q(n.head.text),...n.templateSpans.flatMap(s=>{
    const v=fields[s.expression.getText()];assert.ok(v,s.expression.getText());return [v,q(s.literal.text)];
  })].join(" ++ ");
};
const fmt=only(arm("toolcall_end"),ts.isTemplateExpression);
const lsc=["function dseErrorCode("+flags.map(k=>k+": boolean").join(", ")+"): string {",...program,"  return "+q(code(fallback.expression))+"; }",
  "function dseOverflow(pi: boolean, reason: string, defined: boolean, recognized: boolean): boolean { return pi || (reason === 'error' && defined && recognized); }"];
ordered(reason,["constpiAiOverflow=isContextOverflow(message,contextWindow)","constharnessOverflow=message.stopReason==='error'&&message.errorMessage!==undefined&&isContextWindowExceededError(message.errorMessage)","if(piAiOverflow||harnessOverflow)"]);
fs.writeFileSync(path.join(out,"DshSdkProgram.ts"),lsc.join("\n")+"\n");
const lines=['import DshBlockAssembly','import «DshSdkProgram.types»','namespace HarnessSecurity.DshSdkSource','open PiBody DshThinkingPrefix',
  'structure Env where','  window : Option Float','  test : String → String → Bool',
  ...Object.entries(patterns).filter(([k])=>k!=="bodyless").map(([k,rs])=>'def '+k+'Rules : List String := ['+rs.map(q).join(",")+']'),
  'def leading (s : String) : Option String := match s.toList with',
  "  | a::b::c::rest => if (a == '4' || a == '5') && b.isDigit && c.isDigit && !(rest.head?.any (fun x => x.isAlphanum || x == '_')) then some (String.ofList [a,b,c]) else none",
  '  | _ => none',
  'def jsNumber : Value → Float',
  '  | .num n => let bits := PiJSONNumber.nearestBits n.mantissa.natAbs (10^n.exponent); let f := Float.ofBits bits.toUInt64; if n.mantissa < 0 then -f else f',
  '  | _ => Float.ofBits 0x7ff8000000000000',
  'def anyMatch (env : Env) (rules : List String) (s : String) := rules.any (fun r => env.test r s)',
  'def piOverflow (env : Env) (stop : String) (msg : Value) :=',
  '  let text := stringVal (msg.get "errorMessage")',
  '  let u := msg.get "usage"',
  '  let w := env.window.getD 0',
  '  let total := jsNumber (u.get "input") + jsNumber (u.get "cacheRead")',
  '  (stop == "error" && !text.isEmpty && !anyMatch env skipRules text && (anyMatch env overflowRules text || (stringVal (msg.get "provider") == "cerebras" && env.test '+q(patterns.bodyless)+' text))) ||',
  '  (stop == "stop" && w != 0 && total > w) || (stop == "length" && (u.get "output").scalarEq (.num 0) && w != 0 && total >= w * Float.ofBits 0x3fefae147ae147ae)',
  'def classify (env : Env) (message : String) :=','  let statusSource := (leading message).getD message',
  '  Pure.dseErrorCode '+rules.map(x=>"("+x+")").join(" "),
  'def argumentError (name detail : String) := '+template(fmt,{"event.toolCall.name":"name","event.toolCall.argumentsError":"detail"})];
const ir=n=>{
  if(ts.isObjectLiteralExpression(n))return ".obj ["+n.properties.map(p=>"("+q(p.name.text)+","+ir(p.initializer??p.name)+")").join(",")+"]";
  if(ts.isStringLiteral(n)||ts.isSatisfiesExpression(n)||n.getText().endsWith("_CODE"))return ".str "+q(code(n));
  if(ts.isTemplateExpression(n))return ".str ("+template(n,{"message.model":"stringVal (msg.get \"model\")"})+")";
  if(ts.isBinaryExpression(n)&&n.operatorToken.kind===ts.SyntaxKind.QuestionQuestionToken)
    return "("+ir(n.left)+").coalesce ("+ir(n.right)+")";
  if(ts.isPropertyAccessExpression(n)&&n.expression.text==="message")return "msg.get "+q(n.name.text);
  if(n.getText()==="text")return "detail";
  assert.equal(n.getText(),"classifyPiAiError(text)");return ".str (classify env (stringVal detail))";
};
const ret=n=>ir(only(n,ts.isReturnStatement).expression);
const overflow=reason.body.statements.find(ts.isIfStatement);
lines.push('def finishReason (env : Env) (msg : Value) : Value :=','  let stop := stringVal (msg.get "stopReason")',
  '  let err := msg.get "errorMessage"','  if Pure.dseOverflow (piOverflow env stop msg) stop (DshReplayEnvelope.defined err) (anyMatch env contextRules (stringVal err)) then '+ret(overflow),
  '  else match stop with');
for(const c of only(reason,ts.isSwitchStatement).caseBlock.clauses){
  let val;
  if(c.expression.text==="stop"){
    const cond=c.statements.find(ts.isIfStatement);assert.equal(compact(cond.expression),"message.content.length===0");
    val="if (blocks msg).isEmpty then "+ret(cond)+" else "+ir(c.statements.at(-1).expression);
  }else if(c.expression.text==="error")val="let detail := "+ir(decl(c,"text").initializer)+"; "+ret(c);
  else val=ret(c);
  lines.push("  | "+q(c.expression.text)+" => "+val);
}
lines.push('  | _ => .undef');
const u=only(decl(stream,"mapUsage"),ts.isReturnStatement).expression;
const parts=u.properties.map(p=>{
  if(ts.isSpreadAssignment(p)){
    const c=p.expression;assert.equal(c.whenFalse.properties.length,0);
    const field=c.whenTrue.properties[0],key=field.initializer.name.text;
    assert.equal(compact(c.condition),"usage."+key+">0");
    return '(if (u.get '+q(key)+').greater (.num 0) then [('+q(field.name.text)+',u.get '+q(key)+')] else [])';
  }
  assert.equal(p.initializer.expression.text,"usage");return '[('+q(p.name.text)+',u.get '+q(p.initializer.name.text)+')]';
});
lines.push('def mappedUsage (u : Value) : Value := .obj ('+parts.join(" ++ ")+')');
for(const [k,fn] of [["text","text"],["thinking","thinking"]]){
  const yieldOf=s=>only(arm(k+"_"+s),ts.isYieldExpression).expression;
  const fld=(n,key)=>n.properties.find(p=>p.name.text===key).initializer;
  for(const s of ["start","delta","end"])assert.equal(fld(yieldOf(s),"index").getText(),"event.contentIndex");
  assert.equal(fld(yieldOf("delta"),"text").getText(),"event.delta");
  const end=fld(yieldOf("end"),"block");
  assert.equal(fld(end,"text").getText(),"event.content");
  lines.push("def "+fn+"Tag : String := "+q(fld(yieldOf("start"),"blockType").text),
    "def "+fn+"End (s : String) : Value := .obj [(\"type\",.str "+q(fld(end,"type").text)+"),(\"text\",.str s)]");
}
lines.push('end HarnessSecurity.DshSdkSource');
fs.writeFileSync(path.join(out,"DshSdkSource.lean"),lines.join("\n")+"\n");
