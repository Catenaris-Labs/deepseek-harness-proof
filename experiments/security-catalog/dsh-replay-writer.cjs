// Recover the response projection and scalar decisions from the pinned writer.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const [compiler, dsh, out] = process.argv.slice(2);
const {ts, parse, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {createHash}=require("node:crypto");
const pins=require("./sources.json");
function file(name){
  const key="packages/"+name;
  const source=fs.readFileSync(path.join(dsh,key));
  assert.equal(createHash("sha256").update(source).digest("hex"),pins["dsh:"+key],name);
  return parse(source.toString());
}
const dir = "llm/llm-pi-ai/src/";
const writer = decl(file(dir+"replay.ts"), "toPiReplayState");
const adapter = decl(file(dir+"adapter.ts"), "streamWithSnapshot");
const chunks = decl(file(dir+"stream.ts"), "toStreamChunks");
const assembly = decl(file("llm/llm/src/assembler.ts"), "assembled");
const compact = node => node.getText().replace(/\s/g,"");
const includes = (node, text) => assert.ok(compact(node).includes(text), text);
includes(adapter, "const{context,digest}=bindThinkingToPrefix(");
includes(adapter, "streamSimple(model,context,");
includes(adapter, "toStreamChunks(events,model.contextWindow,options.signal,model.id,digest)");
includes(chunks, "replayState:toPiReplayState(event.message,requestedModel,prefixDigest)");
includes(writer, "requestedModel=message.model");
includes(assembly, "envelope.blocks.length!==all.length)return{blocks,replay:undefined}");
includes(assembly, "response:envelope.response,blocks:envelope.blocks.filter((_,position)=>kept[position])");
const checkExpr = (node, expected, replacements) => {
  const actual = compact(node);
  assert.equal(actual,expected);
  return Object.entries(replacements).reduce((s,[k,v])=>s.replace(k,v),actual);
};
const pred = only(chunks,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith("argumentsError !==")).expression;
const stop = checkExpr(pred,"argumentsError!==undefined&&event.message.stopReason!=='length'",
  {"argumentsError!==undefined":"bad","event.message.stopReason":"reason"});
const test = decl(assembly,"kept").initializer;
const limit = checkExpr(test.condition,"this.finish.kind==='max-tokens'",{"this.finish.kind":"kind"});
const keep = checkExpr(test.whenTrue.arguments[0].body,"block.type!=='tool-call'",{"block.type":"tag"});
fs.writeFileSync(path.join(out,"DshWriterProgram.ts"),[
  "function drwReject(bad: boolean, reason: string): boolean { return "+stop+"; }",
  "function drwKeep(kind: string, tag: string): boolean { return !("+limit+") || ("+keep+"); }"
].join("\n")+"\n");
const step = only(file("core/agent-loop/src/agent.ts"),n=>ts.isMethodDeclaration(n)&&n.name.getText()==="step");
const ordered = (node,parts) => {
  let rest=compact(node);
  for(const part of parts){const n=rest.indexOf(part);assert.ok(n>=0,part);rest=rest.slice(n+part.length);}
};
ordered(step,["if(signal.aborted)","constcontent=live.interruptedBlocks()","if(content.length>0)",
  "this.session.append('assistant/message'", "replayState:live.replayState", "interrupted:true",
  "this.session.append('assistant/attempt'","this.session.append('assistant/attempt'",
  "constfinish=live.finish","if(finish.kind==='error'||finish.kind==='aborted')",
  "this.session.append('assistant/attempt'","constmessage=createAssistantMessage({content:live.blocks()",
  "provider:request.provider","model:request.model","replayState:live.replayState","consttoolCalls=message.content.filter(block=>block.type==='tool-call')","duplicateToolCallError(toolCalls)",
  "if(invalidBatch!==undefined)","this.session.append('assistant/attempt'","throwinvalidBatch",
  "this.session.append('assistant/message'","step,message,","if(finish.kind==='max-tokens')return","if(toolCalls.length===0)return",
  "constmaxParallelToolCalls=this.loopCtx.agentLoop.config.maxParallelToolCalls.get()",
  "awaitthis.loopCtx.tools.execute({calls:toolCalls,signal,agent:this,log:{turn,step},maxParallelToolCalls,toolSet:decision.toolSet,})"]);
const service=only(file("core/tools/src/index.ts"),n=>ts.isMethodDeclaration(n)&&n.name.getText()==="execute");
ordered(service,["duplicateToolCallError(input.calls)","if(invalidBatch!==undefined)throwinvalidBatch",
  "returnthis.selectExecutor(input.agent).execute(input)"]);
const calls=decl(step,"toolCalls").initializer;
const tag=checkExpr(calls.arguments[0].body,"block.type==='tool-call'",{"block.type":"tag"});
const maxReturn=only(step,n=>ts.isIfStatement(n)&&compact(n.expression)==="finish.kind==='max-tokens'");
const max=checkExpr(maxReturn.expression,"finish.kind==='max-tokens'",{"finish.kind":"kind"});
fs.writeFileSync(path.join(out,"DshDispatchProgram.ts"),
  "function dsdTool(tag: string): boolean { return "+tag+"; }\n"+
  "function dsdTruncated(kind: string): boolean { return "+max+"; }\n");
const q = JSON.stringify;
function fields(object, owner){
  return object.properties.map(p=>{
    if(ts.isSpreadAssignment(p)){
      const c=p.expression, f=c.whenFalse.properties[0];
      assert.ok(ts.isConditionalExpression(c)&&c.whenTrue.properties.length===0&&c.whenFalse.properties.length===1);
      const key=f.name.text;
      const field=key==="prefixDigest"?"prefixDigest":owner+"."+key;
      assert.equal(compact(c.condition),field+"===undefined");
      assert.equal(f.initializer?compact(f.initializer):key,field);
      return key==="prefixDigest"?'digestFields digest':'DshReplaySource.optional '+owner+' '+q(key);
    }
    const key=p.name.text, v=p.initializer;
    let val;
    if(ts.isStringLiteral(v))val=".str "+q(v.text);
    else if(ts.isNumericLiteral(v))val=".num "+v.text;
    else if(compact(v)==="requestedModel")val="requested";
    else {assert.equal(compact(v),owner+"."+key);val=owner+".get "+q(key);}
    return "[("+q(key)+","+val+")]";
  }).join(" ++ ");
}
const response=fields(decl(writer,"response").initializer,"message");
const cases=[];
for(const c of only(writer,ts.isSwitchStatement).caseBlock.clauses){
  assert.ok(ts.isCaseClause(c));
  cases.push("  | "+q(c.expression.text)+" => .obj ("+fields(only(c,ts.isReturnStatement).expression,"block")+")");
}
const generated=[
  "import DshReplayEnvelope","namespace HarnessSecurity.DshWriterSource","open PiBody DshThinkingPrefix",
  "def digestFields : Option String → List (String × Value) | none => [] | some d => [(\"prefixDigest\",.str d)]",
  "def header (message requested : Value) (digest : Option String) : Value := .obj ("+response+")",
  "def annotation (block : Value) : Value := match stringVal (block.get \"type\") with",
  ...cases,"  | _ => .undef","end HarnessSecurity.DshWriterSource"
];
fs.writeFileSync(path.join(out,"DshWriterSource.lean"),generated.join("\n")+"\n");
