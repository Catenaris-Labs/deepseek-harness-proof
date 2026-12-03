const assert=require("node:assert/strict");
module.exports=({ts,dsh,decl,only,call,field,base,write})=>{
  const impl=dsh("spill/spill-policy/src/index.ts"), backend=dsh("spill/spill-local/src/index.ts");
  const store=dsh("spill/spill-local/src/store.ts"), meter=dsh("llm/token-meter/src/estimate.ts");
  const policy=decl(impl,"apply"), bound=decl(policy,"bound"), save=decl(store,"saveTextFile");
  const mount=base.match(/- id: spill-policy\s+name: '@deepseek-ai\/dsh-spill-policy'\s+config:\s+maxInlineTokens: (\d+)/);
  assert.ok(mount&&base.includes("name: '@deepseek-ai/dsh-spill-local'"));
  const defs=[],fn=(n,p,t,e)=>defs.push("function "+n+"("+p+"): "+t+" { return "+e+"; }");
  const constant=(n,v)=>fn(n,"","number",String(v));
  const compact=n=>n.getText().replace(/\s+/g,"");
  const check=(n,...xs)=>xs.forEach(x=>assert.ok(compact(n).includes(x),x));
  const test=(n,prefix)=>only(n,x=>ts.isIfStatement(x)&&x.expression.getText().startsWith(prefix)).expression;
  const gate=test(policy,"decision.kind !==").getText().replace("decision.kind","kind")
    .replace("Object.hasOwn(decision, 'value')","hasValue").replace("exec.name","name");
  fn("spBypass","kind: string, hasValue: boolean, name: string","boolean",gate);
  fn("spNested","nested: boolean, images: boolean","boolean",test(policy,"exec.parent !== undefined && !hasImages").getText()
    .replace("exec.parent !== undefined","nested").replace("hasImages","images"));
  const limit=test(bound,"content.reduce");
  fn("spInline","total: number, cap: number","boolean",limit.getText().replace(limit.left.getText(),"total").replace("maxTokens","cap"));
  constant("spDefaultLimit",mount[1]);
  constant("spDensity",decl(meter,"CHARS_PER_TOKEN").initializer.text);
  constant("spOverhead",decl(meter,"BLOCK_OVERHEAD").initializer.text);
  check(decl(meter,"estimateContent"),"Math.ceil(block.text.length/CHARS_PER_TOKEN)+BLOCK_OVERHEAD");
  check(bound,"constowner=(execasSpillPolicyExec).agent?.session.header.id","owner:{sessionId:owner}","source:{kind:'tool',toolName,callId,label}","content:fullText(content)");
  check(decl(policy,"fullText"),"if(block.type==='text')returnblock.text",".join('')");
  check(policy,"constcontent=decision.content??result.content","exec.parent===undefined?'result':'dispatch'","dispatch.name,dispatch.subCallId,'dispatch'");
  const local=decl(backend,"saveText");
  check(local,"root:this.root","sessionId:input.owner.sessionId","suggestedName:input.suggestedName","content:input.content","locator:brandString<SpillLocator>(saved.path)");
  fn("spHint","","string",only(local,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="retrievalHint").initializer.getText());
  const dir=decl(store,"sessionDir");
  check(dir,"createHash('sha256').update(sessionId).digest('hex').slice(0,12)");
  const component=call(dir,"join").arguments[1];
  assert.equal(component.templateSpans[0].expression.getText(),"hash");
  fn("spSessionDir","hash: string","string",JSON.stringify(component.head.text)+" + hash");
  constant("spHashDigits",call(dir,"createHash('sha256').update(sessionId).digest('hex').slice").arguments[1].text);
  constant("spRandomBytes",call(save,"randomBytes").arguments[0].text);
  const mkdir=call(save,"mkdir"),open=call(save,"open");
  assert.equal(field(mkdir.arguments[1],"recursive").getText(),"true");
  constant("spDirMode",Number(field(mkdir.arguments[1],"mode").getText()));
  constant("spFileMode",Number(open.arguments[2].getText()));
  fn("spOpenFlag","","string",open.arguments[1].getText());
  fn("spRetry","code: string","boolean","code === "+call(save,"isErrno").arguments[1].getText());
  const encoder=decl(store,"encodeSegment");
  check(encoder,"if(raw.length===0)return'~'","if(raw==='.')return'~002E'","if(raw==='..')return'~002E~002E'",
    "raw.charCodeAt(i)","/^[A-Za-z0-9._-]$/.test(ch)","code.toString(16).toUpperCase().padStart(4,'0')");
  check(save,"randomBytes(6).toString('hex')}-${encodeSegment(options.suggestedName)}","handle.writeFile(options.content)","finally{awaithandle.close()}","bytes:Buffer.byteLength(options.content,'utf8')");
  check(decl(store,"privateRoot"),"defaultRoot??=mkdtempSync(join(tmpdir(),DEFAULT_ROOT_PREFIX))");
  const notice=dsh("spill/spill-policy/src/notice.ts"), retain=dsh("spill/spill-policy/src/retention.ts");
  const omit=dsh("util/output-retention/src/index.ts");
  function template(node,holes) {
    const out=[JSON.stringify(node.head.text)];
    for(const span of node.templateSpans) {
      assert.ok(Object.hasOwn(holes,span.expression.getText()),span.expression.getText());
      out.push(holes[span.expression.getText()],JSON.stringify(span.literal.text));
    }
    return out.join(" + ");
  }
  const omission=only(decl(omit,"describeOmitted"),n=>ts.isTemplateExpression(n)&&n.head.text==="Omitted ");
  const omittedText=template(omission,{"omitted.count":"bytes",unit:"'bytes'"});
  const strings=Object.fromEntries(["OPEN","LOCATION","GUIDANCE_SEPARATOR","CLOSE"].map(n=>[n,decl(notice,n).initializer.getText()]));
  fn("spNotice","bytes: string, path: string, hint: string","string",template(only(decl(notice,"formatSpillNotice"),n=>
    ts.isTemplateExpression(n)&&n.templateSpans.some(x=>x.expression.getText()==="LOCATION")),
    {...strings,"describeOmitted(omitted, 'bytes')":"("+omittedText+")",imageNotice:"''","ref.locator":"path","ref.retrievalHint":"hint"}));
  const gap=only(decl(impl,"GAP"),n=>ts.isPropertyAssignment(n)&&n.name.getText()==="text").initializer;
  fn("spGap","","string",JSON.stringify(gap.text));
  check(decl(retain,"retainContent"),"Math.ceil(budget/2)","Math.floor(budget/2)","tail.reverse()","original.text.slice(headCharacters)");
  check(decl(retain,"fitText"),"while(low<high)","candidate.length===0||price({type:'text',text:candidate})<=budget");
  check(bound,"price(GAP)+price({type:'text',text:", "Math.max(0,maxTokens-reserved)", "retained.head.length+retained.tail.length===0",
    "previous.text+=block.text","awaitspillStore.saveText(");
  write(defs.join("\n")+"\n");
};
