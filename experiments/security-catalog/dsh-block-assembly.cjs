// Project the scalar branches and the actual field sources of open blocks.
const assert=require("node:assert/strict");
const {createHash}=require("node:crypto"),fs=require("node:fs"),path=require("node:path");
const [compiler,dsh,out]=process.argv.slice(2);
const {parse,only,ts}=require("../lemmascript-catalog/source.cjs")(compiler);
const name="packages/llm/llm/src/assembler.ts";
const raw=fs.readFileSync(path.join(dsh,name));
assert.equal(createHash("sha256").update(raw).digest("hex"),require("./sources.json")["dsh:"+name]);
const tree=parse(raw.toString()),method=k=>only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()===k);
const compact=n=>n.getText().replace(/\s/g,"");
const push=method("push"), cut=method("interruptedBlocks"), assemble=method("assemble");
const visible=only(cut,n=>ts.isArrowFunction(n)&&ts.isBinaryExpression(n.body)).body;
const scalar=compact(visible);
assert.equal(scalar,"(block?.type==='text'||block?.type==='reasoning')&&block.text.trim()!==''");
const delta=only(push,ts.isConditionalExpression);
assert.equal(compact(delta),"chunk.type==='text-delta'?'text':'reasoning'");
const program=[
  "function dasVisible(tag: string, nonblank: boolean): boolean { return "+scalar.replaceAll("block?.type","tag").replace("block.text.trim()!==''","nonblank")+"; }",
  "function dasDelta(text: boolean): string { return "+compact(delta).replace("chunk.type==='text-delta'","text")+"; }"
];
fs.writeFileSync(path.join(out,"DshAssemblyProgram.ts"),program.join("\n")+"\n");
function ordered(node,parts){
  let text=compact(node);
  for(const part of parts){const i=text.indexOf(part);assert.ok(i>=0,part);text=text.slice(i+part.length);}
}
ordered(push,["case'block-start':","if(!this.partials.has(chunk.index))","this.order.push(chunk.index)","this.partials.set(chunk.index,",
  "case'text-delta':","case'reasoning-delta':","this.ensure(chunk.index,","if(partial.block)return","partial.text+=chunk.text",
  "case'tool-call-delta':","if(partial.block)return","partial.toolCallId=chunk.id","if(chunk.name)partial.toolCallName=chunk.name",
  "partial.toolCallArguments+=chunk.argumentsDelta","case'block-end':","this.ensure(chunk.index,chunk.block.type)","if(partial.block)return",
  "partial.block=chunk.block","case'usage':","this._usage=chunk.usage","case'finish':","this._finish=chunk.reason","this._replayState=chunk.replayState"]);
ordered(method("ensure"),["this.partials.get(index)","if(!partial)","blockType,text:'',toolCallArguments:''","this.partials.set(index,partial)","this.order.push(index)"]);
ordered(cut,["this.order.map(","partial.block?.type??partial.blockType","if(type!=='text'&&type!=='reasoning')returnundefined","returnthis.assemble(partial,index)",".filter("]);
ordered(assemble,["if(partial.block)returnpartial.block","switch(partial.blockType)"]);
const values=new Map([
  ["partial.text",".str text"],["partial.toolCallId??brandString<ToolCallId>(`call-${index}`)",'.str (id.getD ("call-" ++ index))'],
  ["partial.toolCallName??''",'.str (callName.getD "")'],["partial.toolCallArguments",".str args"]
]);
const arms=[];
for(const c of only(assemble,ts.isSwitchStatement).caseBlock.clauses){
  if(ts.isDefaultClause(c)){assert.ok(ts.isThrowStatement(c.statements[0]));continue;}
  const obj=only(c,ts.isReturnStatement).expression;
  const fields=obj.properties.map(p=>{
    const term=ts.isStringLiteral(p.initializer)?".str "+JSON.stringify(p.initializer.text):values.get(compact(p.initializer));
    assert.ok(term,p.getText());return "("+JSON.stringify(p.name.text)+","+term+")";
  });
  arms.push("  | "+JSON.stringify(c.expression.text)+" => some (.obj ["+fields.join(",")+"])");
}
fs.writeFileSync(path.join(out,"DshAssemblySource.lean"),["import DshReplayWriter","namespace HarnessSecurity.DshAssemblySource","open PiBody",
  "def openBlock (tag text args index : String) (id callName : Option String) : Option Value := match tag with",...arms,
  "  | _ => none","end HarnessSecurity.DshAssemblySource"].join("\n")+"\n");
