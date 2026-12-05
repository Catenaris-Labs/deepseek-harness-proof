// Compile the scalar replay tests and extract the validator's finite field sets
// and the index-aligned reconstruction branches from the pinned adapter AST.
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
const {oracle}=require("./oracle.cjs"), {wireText}=require("./restore-header-compare.cjs");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file}=require("./source-fixture.cjs")(compiler,dsh);
const native=require("./pinned-image-module.cjs")(compiler,dsh), src="llm/llm-pi-ai/src/replay.ts", tree=file(src);
const read=decl(tree,"readReplayState"), replay=decl(tree,"replayedAssistant");
const compact=n=>n.getText().replace(/\s/g,"");
function predicate(parent,start){
  return only(parent,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith(start)).expression;
}
function sub(n,parts){let s=n.getText();for(const [from,to] of parts){assert.ok(s.includes(from),from);s=s.replace(from,to);}return s;}
const opt=predicate(read,"response['responseModel'] !==");
const lsc=[
  ["dreBadObject","objectType: boolean, nil: boolean, array: boolean",predicate(read,"typeof rawResponse"),
    [["typeof rawResponse !== 'object'","!objectType"],["rawResponse === null","nil"],["Array.isArray(rawResponse)","array"]]],
  ["dreBadRequired","str: boolean, empty: boolean",predicate(read,"typeof response[key]"),[["typeof response[key] !== 'string'","!str"],["response[key].length === 0","empty"]]],
  ["dreBadOptional","defined: boolean, correctType: boolean",opt,[["response['responseModel'] !== undefined","defined"],["typeof response['responseModel'] !== 'string'","!correctType"]]],
  ["dreWrongTag","kind: string",predicate(read,"response['kind']"),[["response['kind']","kind"]]],
  ["dreWrongProvider","actual: string, source: string",predicate(replay,"state.response.provider"),[["state.response.provider","actual"],["source.provider","source"]]],
  ["dreWrongModel","actual: string, source: string",predicate(replay,"state.response.model"),[["state.response.model","actual"],["source.model","source"]]]
];
const constants=(expr)=>{let a=expr;while(ts.isAsExpression(a))a=a.expression;
  assert.ok(ts.isArrayLiteralExpression(a));return a.elements.map(e=>{assert.ok(ts.isStringLiteral(e));return e.text;});};
const loopKeys=v=>constants(only(read,n=>ts.isForOfStatement(n)&&n.initializer.getText()==="const "+v).expression);
const allowed=name=>constants(only(read,n=>ts.isCallExpression(n)&&ts.isPropertyAccessExpression(n.expression)&&n.expression.name.text==="includes"&&
  compact(n.arguments[0]).includes(name)).expression.expression);
const optional=read.body.statements.filter(n=>ts.isIfStatement(n)&&/^response\['\w+'\] !== undefined/.test(n.expression.getText()))
  .map(n=>{const k=n.expression.left.left.argumentExpression.text;assert.equal(compact(n.expression),"response['"+k+"']!==undefined&&typeofresponse['"+k+"']!=='string'");return k;});
const version=predicate(read,"response['version']").right;assert.ok(ts.isNumericLiteral(version));
function ordered(node,parts){let text=compact(node);
  for(const part of parts){const at=text.indexOf(part);assert.ok(at>=0,part);text=text.slice(at+part.length);}
}
ordered(replay,["readReplayState(rawState)","state.response.provider!==source.provider","state.response.model!==source.model",
  "state.blocks.length!==message.content.length","message.content.map((block,index)=>","constreplay=state.blocks[index]",
  "replay===undefined||replay.type!==block.type","constassistant:AssistantMessage=",
  "if(state.response.prefixDigest!==undefined)prefixDigests?.set(assistant,state.response.prefixDigest)","returnassistant"]);
ordered(decl(tree,"toPiAssistant"),["source.replayState===undefined","returnforeignAssistant(message)","replayedAssistant(message,source,source.replayState,prefixDigests)",
  "error.code!=='INVALID_REPLAY_STATE'","throwerror","onDegrade?.(error.message)","returnforeignAssistant(message)"]);
ordered(decl(tree,"foreignAssistant"),["case'text':","text:block.text","case'reasoning':","thinking:block.text",
  "case'tool-call':","id:block.id","name:block.name","arguments:parseArguments(block.arguments)","case'image':","'UNSUPPORTED_CONTENT'","api:'dsh-foreign'"]);
const functions=lsc.map(([fn,args,expr,replacements])=>"function "+fn+"("+args+"): boolean { return "+sub(expr,replacements)+"; }");
functions.push("function dreVersion(): number { return "+version.text+"; }");
fs.writeFileSync(path.join(out,"DshReplayProgram.ts"),functions.join("\n")+"\n");
const list=a=>"["+a.map(x=>JSON.stringify(x)).join(",")+"]";
function blockCase(tag){
  const clause=only(replay,n=>ts.isCaseClause(n)&&n.expression.text===tag);
  const ret=only(clause,n=>ts.isReturnStatement(n)).expression;
  const fields=ret.properties.map(p=>{
    if(ts.isSpreadAssignment(p)){
      const c=p.expression;assert.ok(ts.isConditionalExpression(c)&&c.whenFalse.properties.length===0&&c.whenTrue.properties.length===1);
      const field=c.whenTrue.properties[0],k=field.name.text;
      assert.equal(compact(c.condition),"replay.type==='"+tag+"'&&replay."+k+"!==undefined");
      assert.equal(compact(field.initializer),"replay."+k);return 'optional annotation "'+k+'"';
    }
    const k=p.name.text, v=p.initializer;
    if(ts.isStringLiteral(v))return '[("'+k+'",.str '+JSON.stringify(v.text)+')]';
    if(ts.isPropertyAccessExpression(v)&&v.expression.getText()==="block")return '[("'+k+'",body.get "'+v.name.text+'")]';
    assert.equal(compact(v),"parseArguments(block.arguments)");return '[("'+k+'",parseArgs parse (body.get "arguments"))]';
  });
  return '  | "'+tag+'" => some (.obj ('+fields.join(' ++ ')+'))';
}
const lean=[
 'import DshThinkingPrefix','namespace HarnessSecurity.DshReplaySource','open PiBody',
 ...Object.entries({required:loopKeys("key"),responseStrings:optional,blockStrings:loopKeys("signature"),stops:allowed("stopReason"),tags:allowed("type")}).map(([k,v])=>'def '+k+' : List String := '+list(v)),
 'def optional (v : Value) (k : String) : List (String × Value) := match v.get k with | .undef => [] | x => [(k,x)]',
 'def parseArgs (parse : String → Value) (raw : Value) : Value := match parse (DshThinkingPrefix.stringVal raw) with | .obj fs => .obj fs | _ => .obj []',
 'def combine (parse : String → Value) (body annotation : Value) : Option Value :=',
 '  match DshThinkingPrefix.stringVal (body.get "type") with',...["text","reasoning","tool-call"].map(blockCase),'  | _ => none',
 'end HarnessSecurity.DshReplaySource'];
fs.writeFileSync(path.join(out,"DshReplaySource.lean"),lean.join("\n")+"\n");
class LlmError extends Error{constructor(message,code){super(message);this.code=code;}}
const {toPiAssistant,toPiReplayState}=native(src,"toPiAssistant,toPiReplayState",{LlmError});
const {Session,session,stockProjections}=require("./session-format-fixture.cjs")(compiler,dsh);
const defs=['open DshReplayEnvelope DshThinkingPrefix PiBody'];
const check=oracle(out,"DshReplayObservations","DshReplayEnvelope",defs);
const strings=new Map(), vals=new Map();
function str(s){
  if(/^[ -~]{0,80}$/.test(s))return JSON.stringify(s);
  if(strings.has(s))return strings.get(s);
  const id="dreString"+strings.size;strings.set(s,id);
  defs.push("private def "+id+" := String.join ["+(s.match(/[ -~]+|[^ -~]+/g)??[""]).map(wireText).join(",")+"]");return id;
}
function val(v){
  if(v===undefined)return "Value.undef";
  if(v===null)return "Value.null";
  if(typeof v==="boolean")return "(.bool "+v+")";
  if(typeof v==="number"){assert.ok(Number.isSafeInteger(v));return "(.num ("+v+"))";}
  if(typeof v==="string")return "(.str "+str(v)+")";
  const body=Array.isArray(v)?"Value.arr ["+v.map(val).join(",")+"]":
    "Value.obj ["+Object.entries(v).map(([k,x])=>"("+str(k)+","+val(x)+")").join(",")+"]";
  if(vals.has(body))return vals.get(body);
  const id="dreValue"+vals.size;vals.set(body,id);defs.push("private def "+id+" := "+body);return id;
}
const source={kind:"model",provider:"fixture",model:"requested"};
const orig={api:"anthropic-messages",provider:"fixture",model:"native",responseId:"turn",
  responseModel:"native",providerThinkingLevel:"high",stopReason:"toolUse",content:[
    {type:"text",text:"old text",textSignature:"text-metadata"},
    {type:"thinking",thinking:"old thought",redacted:true,thinkingSignature:"thinking-metadata"},
    {type:"toolCall",id:"old",name:"old",arguments:{},thoughtSignature:"call-metadata",namespace:"scope"}]};
const body=[{type:"text",text:"durable 🧪"},{type:"reasoning",text:"durable thought"},{type:"tool-call",id:"call",name:"read",arguments:'{"z":1,"a":"ok"}'}];
const stored=toPiReplayState(orig,"requested","prefix");
let count=0,accepted=0,degraded=0,unsupported=0,restores=0;
const parses=new Map(), coercions=new Map(), cases=[];
function observe(raw=stored,bs=body,srcBody=source,restore=true){
  let msg={id:"assistant",role:"assistant",source:{...srcBody,...raw==="absent"?{}:{replayState:raw}},content:bs};
  if(restore){
    const header={id:"replay",version:session.SESSION_FORMAT_VERSION,createdAt:0,isSeeded:false};
    const events=[{type:"assistant/message",surfaceOp:"append",seq:0,time:0,data:{message:msg,turn:0,step:0,stream:[]}}];
    const restored=Session.fromRestore("replay",structuredClone(events),header,0,"detached",stockProjections).deriveMessages();
    if(!bs.length){assert.deepEqual(restored,[]);return;}
    assert.equal(restored.length,1);[msg]=restored;restores++;
  }
  const state=msg.source.replayState, notices=[],map=new Map();
  const prior={role:"assistant"};map.set(prior,"prior");
  let result;
  try{result=toPiAssistant(msg,s=>notices.push(s),map);}
  catch(e){assert.equal(e.code,"UNSUPPORTED_CONTENT");unsupported++;}
  const digest=map.get(result);
  assert.equal(map.get(prior),"prior");assert.equal(map.size,digest===undefined?1:2);
  if(result)assert.equal(map.has({...result}),false);
  if(notices.length)degraded++;
  const nativeMode=!!result && state!==undefined && notices.length===0;
  if(nativeMode)accepted++;
  assert.ok(notices.length<=1);
  for(const block of msg.content){
    if(block.type!=="tool-call")continue;
    let parsed;
    try{parsed=JSON.parse(block.arguments);}catch{parsed=undefined;}
    parses.set(str(block.arguments),val(parsed));
  }
  for(const v of [state?.response?.stopReason,...(Array.isArray(state?.blocks)?state.blocks.map(b=>b?.type):[])]){
    const key=val(v);coercions.set(key,str(String(v)));
  }
  cases.push({idx:count++,source:val({...msg.source,replayState:undefined}),body:"["+msg.content.map(val).join(",")+"]",raw:val(state),
    nativeMode,digest,text:result===undefined?undefined:str(JSON.stringify(result)),diag:notices.length>0});
  return result;
}
const initial=observe();
const modified=structuredClone(stored);
modified.blocks[0].textSignature="changed";
modified.blocks[1].thinkingSignature="other";
modified.blocks[1].redacted=false;
modified.blocks[2].thoughtSignature="new";
modified.blocks[2].namespace="different";
const changed=observe(modified);
function publicContent(message){
  const keys=["type","text","thinking","id","name","arguments"];
  return message.content.map(block=>Object.fromEntries(Object.entries(block).filter(([k])=>keys.includes(k))));
}
assert.notDeepEqual(initial.content,changed.content);
assert.deepEqual(publicContent(initial),publicContent(changed));
for(const k of ["responseModel","responseId","providerThinkingLevel","prefixDigest"]){
  const a=structuredClone(stored);delete a.response[k];observe(a);
  const b=structuredClone(stored);b.response[k]=42;observe(b);
}
for(const [k,v] of [["version",1],["kind","previous-adapter"],["api",""],["provider","other"],["model","different"],["stopReason","unknown"]]){
  const a=structuredClone(stored);a.response[k]=v;observe(a);
}
for(const k of ["textSignature","thinkingSignature","thoughtSignature","namespace","redacted"]){
  const a=structuredClone(stored);a.blocks[0][k]=17;observe(a);
}
observe("absent");observe(null);observe({response:null});observe({...stored,blocks:null});
const shorter=observe({...stored,blocks:stored.blocks.slice(1)});
const reversed=observe({...modified,blocks:[...modified.blocks].reverse()});
assert.deepEqual(shorter,reversed);
observe({...stored,blocks:[...stored.blocks,null]});observe({...stored,blocks:[...stored.blocks,{}]});
for(const s of ["not JSON","[]","null",'{"nested":[1,null]}']){
  const b=structuredClone(body);b[2].arguments=s;observe(stored,b);observe("absent",b);
}
observe(stored,[...body,{type:"image"}],source,false);
observe("absent",[{type:"image"}],source,false);
observe("absent",[{type:"extension-note"},body[0]],source,false);
const repeated={...stored,blocks:[stored.blocks[0],{type:"text",textSignature:"second"}]};
observe(repeated,[body[0],{type:"text",text:"second text"}]);
const empty=toPiReplayState({...orig,content:[],stopReason:"stop"},"requested");observe(empty,[]);observe(empty,[],source,false);
// The source allocates a new SDK assistant on every successful reconstruction.
const common={role:"assistant",content:body,source:{...source,replayState:stored}}, table=new Map();
const first=toPiAssistant(common,undefined,table);
const newer=structuredClone(common);newer.source.replayState.response.prefixDigest="later";
const second=toPiAssistant(newer,undefined,table);
assert.deepEqual(first,second);assert.notEqual(first,second);
assert.deepEqual([...table.values()],["prefix","later"]);
const undecorated=structuredClone(common);delete undecorated.source.replayState.response.prefixDigest;
const third=toPiAssistant(undecorated,undefined,table);
assert.equal(table.has(third),false);
for(const [key,assistant] of [[0,first],[1,second],[2,third]]){
  const expected=table.get(assistant);
  check.observe('(install (fun _ => none) [(0,some "prefix"),(1,some "later"),(2,none)] '+key+' == '+
    (expected===undefined?'none':'some '+str(expected))+')',true);
}
defs.push('private def parser (s : String) : Value := ((['+[...parses].map(([k,v])=>'('+k+','+v+')').join(',')+'] : List (String × Value)).lookup s).getD .undef');
defs.push('private def convertString (v : Value) : String := '+[...coercions].map(([k,v])=>'if (reprStr v) == (reprStr ('+k+' : Value)) then '+v+' else ').join('')+'""');
for(const c of cases){
  const call="dreRun"+c.idx, args="convertString parser "+c.source+" "+c.body+" "+c.raw;
  defs.push("private def "+call+" := run "+args);
  check.observe("(attempt "+args+").isSome",c.nativeMode);
  check.observe("("+call+".message.map jsText == "+(c.text===undefined?"none":"some "+c.text)+")",true);
  check.observe(call+".diagnostic",c.diag);
  check.observe("("+call+".digest == "+(c.digest===undefined?"none":"some "+str(c.digest))+")",true);
}
console.log(count+" histories, "+restores+" stock restores, "+accepted+" native, "+degraded+" degradation notices, "+unsupported+" unsupported, "+check.write()+" observations");
