// Preserve the separate sources of the tool's target, version and display text.
const assert = require("node:assert/strict");
module.exports = function ({ts,dsh,decl,only,call,write}) {
  const local = dsh("fs/fs-local/src/index.ts");
  const result = decl(dsh("fs/tool-fs/src/mutation-result.ts"),"mutationResult");
  const edit = dsh("fs/tool-fs/src/edit.ts");
  const compact = n => n.getText().replace(/\s+/g,"");
  assert.deepEqual(result.body.statements.map(compact),[
    "const{version,...result}=outcome",
    "ctx.emit('fs/observed',target,{kind:'present',version},exec)",
    "return{path:ctx.fs.processPath(target),...result}",
  ]);
  assert.deepEqual(call(edit,"mutationResult").arguments.map(compact),["ctx","target","outcome","exec"]);
  assert.deepEqual(call(edit,"formatEditOutput").arguments.map(compact),["value.path","args.replace_all??false"]);
  assert.equal(compact(decl(local,"processPath").body.statements[0]),"returnString(target.targetKey)");
  const body=decl(local,"editText");
  const callback=call(body,"this.withLock").arguments[1];
  assert.deepEqual(callback.body.statements.at(-1).expression.properties.map(compact),
    ["version:this.versionAfterWrite(after,target)","before:original.content","after:edited.content"]);
  assert.equal(compact(callback.body.statements.at(-2)),"constafter=awaitprobe(target.targetKey)");
  assert.equal(compact(call(body,"writeFileAtomic").arguments[0]),"target.targetKey");
  const version=decl(local,"versionAfterWrite").body.statements;
  assert.equal(compact(version[0]),"if(after)returnafter.version");
  const missing=only(version[1],ts.isTemplateExpression);
  assert.deepEqual(missing.templateSpans.map(s=>compact(s.expression)),["target.targetKey"]);
  const confirmation=decl(edit,"formatEditOutput").body.statements[0].expression;
  function concat(t) {
    const parts=[JSON.stringify(t.head.text)];
    for(const span of t.templateSpans){
      assert.equal(span.expression.getText(),"displayPath");
      parts.push("displayPath",JSON.stringify(span.literal.text));
    }
    return parts.join(" + ");
  }
  const io=dsh("fs/fs-local/src/fsio.ts");
  const versionTemplate=only(decl(io,"versionOf"),ts.isTemplateExpression);
  const fields=versionTemplate.templateSpans.map(span=>span.expression.getText().replace("info.",""));
  assert.deepEqual(fields,["dev","ino","size","mtimeNs","ctimeNs"]);
  const token=[JSON.stringify(versionTemplate.head.text)];
  versionTemplate.templateSpans.forEach((span,i)=>token.push(fields[i],JSON.stringify(span.literal.text)));
  const expectedError=name=>decl(io,name).body.statements[0].expression.getText()
    .replace("error instanceof Error","isError").replace("'code' in error","hasCode").replace("error.code","code");
  assert.equal(compact(call(decl(io,"probe"),"probeStats").arguments[1]),"path=>stat(path,{bigint:true})");
  assert.deepEqual(decl(io,"probeStats").body.statements[0].catchClause.block.statements.map(compact),
    ["if(!isENOENT(error)&&!isENOTDIR(error))throwfsErrorFromErrno('stat',absolutePath,error)","returnnull"]);
  write("function frToken("+fields.map(f=>f+": string").join(",")+"): string { return "+token.join(" + ")+";}\n"+
    "function frAbsent(isError: boolean,hasCode: boolean,code: string): boolean {return ("+expectedError("isENOENT")+
    ") || ("+expectedError("isENOTDIR")+");}\n"+"function frVersion(present: boolean, observed: string, key: string): string {return present ? observed : "+
    JSON.stringify(missing.head.text)+" + key + "+JSON.stringify(missing.templateSpans[0].literal.text)+";}\n"+
    "function frMessage(displayPath: string,replaceAll: boolean): string {return "+confirmation.condition.getText()+
    " ? "+concat(confirmation.whenTrue)+" : "+concat(confirmation.whenFalse)+";}");
};
