const assert = require("node:assert/strict");
module.exports = ({ts,pi,decl,only,program,layout}) => {
  const msgs=pi("coding-agent/src/core/messages.ts");
  const comp=pi("coding-agent/src/core/compaction/compaction.ts");
  pi("coding-agent/src/core/compaction/utils.ts");
  const convert=decl(msgs,"convertToLlm");
  const clause=(fn,role)=>only(fn,n=>ts.isCaseClause(n) && n.expression.text===role);
  const bash=clause(convert,"bashExecution");
  const excluded=only(bash,ts.isIfStatement);
  assert.equal(excluded.expression.getText(),"m.excludeFromContext");
  assert.equal(excluded.thenStatement.statements[0].getText(),"return undefined;");
  const stats=clause(decl(comp,"estimateTokens"),"bashExecution");
  const zero=only(stats,ts.isIfStatement);
  assert.equal(zero.expression.getText(),"message.excludeFromContext");
  assert.equal(zero.thenStatement.expression.getText(),"0");
  assert.match(stats.getText(),/message.command.length \+ message.output.length/);
  const fn=(name,args,type,body)=>"function "+name+"("+args+"): "+type+" { return "+body+"; }";
  function roleSet(name) {
    const clauses=only(decl(comp,name),ts.isCaseBlock).clauses;
    let pending=[],roles=[];
    for(const c of clauses){
      pending.push(c.expression.text);
      if(!c.statements.length)continue;
      assert.equal(c.statements.length,1);
      const ret=c.statements[0].expression.getText();
      assert.ok(ret==="true"||ret==="false");
      if(ret==="true")roles.push(...pending);
      pending=[];
    }
    assert.deepEqual(pending,[]);
    return roles.map(r=>"role === "+JSON.stringify(r)).join(" || ");
  }
  const interactive=pi("coding-agent/src/modes/interactive/interactive-mode.ts");
  assert.equal(decl(interactive,"isExcluded").initializer.getText(),'text.startsWith("!!")');
  const agent=pi("coding-agent/src/core/agent-session.ts");
  for(const token of ['role: "bashExecution"','excludeFromContext: options?.excludeFromContext','this._pendingBashMessages.push(bashMessage)','this.sessionManager.appendMessage(bashMessage)'])
    assert.ok(decl(agent,"recordBashResult").getText().includes(token));
  const sdk=pi("coding-agent/src/core/sdk.ts");
  assert.ok(decl(sdk,"convertToLlmWithBlockImages").getText().includes("const converted = convertToLlm(messages)"));
  for(const tree of [comp,pi("coding-agent/src/core/compaction/branch-summarization.ts")])
    assert.match(tree.text,/const llmMessages = convertToLlm\(\w+\);\s*const conversationText = serializeConversation\(llmMessages\)/);
  const group=only(convert,ts.isCaseBlock).clauses;
  const modes={bashExecution:"bash",custom:"custom",branchSummary:"branch",compactionSummary:"summary",
    system:"pass",user:"pass",assistant:"pass",toolResult:"pass"};
  assert.deepEqual(group.filter(ts.isCaseClause).map(c=>c.expression.text),Object.keys(modes));
  const arms=Object.entries(modes).map(([k,v])=>"role === "+JSON.stringify(k)+" ? "+JSON.stringify(v)+" : ").join("");
  const guards=only(decl(comp,"findCutPoint"),n=>ts.isCallExpression(n)&&n.expression.getText()==="cutPoints.find").arguments[0].body;
  const projectedCut=decl(comp,"findProjectedCutPoint");
  const projectedCandidate=only(projectedCut,n=>ts.isCallExpression(n)&&n.expression.getText()==="cutPoints.find").arguments[0].body;
  assert.equal(projectedCandidate.getText(),guards.getText());
  const advanceExpr=decl(projectedCut,"isRecoveryOmissionSuffix").initializer;
  const any=advanceExpr.left.right, all=advanceExpr.right;
  assert.equal(any.expression.getText(),"suffix.some");
  assert.equal(all.expression.getText(),"suffix.every");
  const advance=advanceExpr.getText().replace(any.getText(),"hasOmitted").replace(all.getText(),"allOmitted")
    .replace("exceededBudget","hit").replace("hasExternalReplacement","external");
  const record=decl(decl(agent,"recordBashResult"),"bashMessage").initializer;
  const names=record.properties.filter(p=>!ts.isSpreadAssignment(p)).map(p=>p.name.text);
  assert.equal(new Set(names).size,names.length);
  const roleValue=record.properties.find(p=>p.name?.text==="role").initializer;
  assert.ok(ts.isStringLiteral(roleValue));
  assert.equal(record.properties.find(p=>p.name?.text==="excludeFromContext").initializer.getText(),"options?.excludeFromContext");
  // Json objects are key maps. Install the two security fields last so their
  // lookup proof is independent of the optional payload fields.
  const fields=record.properties.filter(p=>!["role","excludeFromContext"].includes(p.name?.text)).map(p=>{
    const key=p.name?.getText();
    const value=p.initializer?.getText() ?? key;
    if(value==="command" || value==="Date.now()")
      return '[('+JSON.stringify(key)+', Lean.toJson '+({"command":"cmd","Date.now()":"stamp"}[value])+')]';
    if(ts.isSpreadAssignment(p)){
      assert.equal(p.getText(),"...(result.fullOutputError === undefined ? {} : { fullOutputError: result.fullOutputError })");
      return 'field "fullOutputError"';
    }
    assert.equal(value,"result."+key);
    return "field "+JSON.stringify(key);
  });
  program([fn("psMode","role: string","string",arms+'"drop"'),
    fn("psSkip","hidden: boolean","boolean",excluded.expression.getText().replace("m.excludeFromContext","hidden")),
    fn("psCut","role: string","boolean",roleSet("isCutPointMessage")),
    fn("psTurn","role: string","boolean",roleSet("isTurnStartMessage")),
    fn("psAdvance","hit: boolean,external: boolean,hasOmitted: boolean,allOmitted: boolean","boolean",advance),
    fn("psImageCost","","number",decl(comp,"ESTIMATED_IMAGE_CHARS").initializer.getText()),
    fn("psCandidate","candidate: number,i: number","boolean",guards.getText())].join("\n")+"\n");
  // Extract exact template segments and concatenation operands for the public formatter.
  const lit=s=>JSON.stringify(s);
  const vars={"msg.command":"cmd","msg.output":"output","msg.exitCode":"code","bashTruncationNote(msg)":"note",
    "msg.fullOutputPath":"path","msg.fullOutputError":"err"};
  function expr(n){
    if(ts.isStringLiteralLike(n))return lit(n.text);
    assert.ok(ts.isTemplateExpression(n),n.getText());
    const parts=[lit(n.head.text)];
    for(const span of n.templateSpans){
      const v=vars[span.expression.getText()];assert.ok(v,span.expression.getText());
      parts.push(v,lit(span.literal.text));
    }
    return parts.join(" ++ ");
  }
  const body=decl(msgs,"bashExecutionToText").body.statements;
  const rhs=block=>expr(block.statements[0].expression.right);
  const t=decl(msgs,"bashTruncationNote").body.statements;
  const spec=(name,args,value)=>"def "+name+" "+args+" : String := "+value;
  const tsName=k=>decl(msgs,k).initializer.text;
  layout(["import Lean.Data.Json","namespace HarnessSecurity.PiContextText",
    "def payloadFields (cmd : String) (result : Lean.Json) (stamp : Nat) : List (String × Lean.Json) :=",
    "  let field := fun (k : String) => (result.getObjVal? k).toOption.toList.map (fun v => (k,v))",
    "  "+fields.join(" ++ "),
    "def recorded (cmd : String) (result : Lean.Json) (stamp : Nat) (hidden : Bool) : Lean.Json :=",
    "  ((Lean.Json.mkObj (payloadFields cmd result stamp)).setObjVal! \"role\" (Lean.toJson "+roleValue.getText()+")).setObjVal! \"excludeFromContext\" (Lean.toJson hidden)",
    spec("command","(cmd : String)",expr(body[0].declarationList.declarations[0].initializer)),
    spec("body","(output : String)","if output != \"\" then "+rhs(body[1].thenStatement)+" else "+rhs(body[1].elseStatement)),
    spec("cancelled","",rhs(body[2].thenStatement)),spec("status","(code : String)",rhs(body[2].elseStatement.thenStatement)),
    spec("truncated","(note : String)",rhs(body[3].thenStatement)),
    spec("note","(path err : String)","if path != \"\" then "+expr(t[0].thenStatement.expression)+" else if err != \"\" then "+expr(t[1].thenStatement.expression)+" else "+expr(t[2].expression)),
    ...["BRANCH","COMPACTION"].map(k=>spec(k==="BRANCH"?"branch":"summary","(s : String)",
      lit(tsName(k+"_SUMMARY_PREFIX"))+" ++ s ++ "+lit(tsName(k+"_SUMMARY_SUFFIX")))),
    "end HarnessSecurity.PiContextText"].join("\n")+"\n");
};
