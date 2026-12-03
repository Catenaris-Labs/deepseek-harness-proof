// Extract branch order, field reads and diagnostics from the pinned registry.
const assert = require("node:assert/strict");
module.exports = ({ts,dsh,decl,only,write}) => {
  const tree=dsh("core/tools/src/pipeline.ts");
  const post=decl(tree,"postExecute"), complete=decl(tree,"complete"), notify=decl(tree,"notifyResult");
  const parts=[];
  const fn=(name,args,type,body)=>parts.push("function "+name+"("+args+"): "+type+" { "+body+" }");
  const cond=(node)=>node.expression.getText().replaceAll("decision.kind","kind")
    .replaceAll("Object.hasOwn(decision, 'content')","hasContent").replaceAll("Object.hasOwn(decision, 'value')","hasValue")
    .replaceAll("result.isError","failed");
  const branches=post.body.statements.filter(ts.isIfStatement);
  assert.equal(branches.length,3);
  const failed=branches[2].thenStatement.statements.find(ts.isIfStatement);
  assert.ok(failed);
  fn("tcRoute","kind: string, hasContent: boolean, hasValue: boolean, failed: boolean","string",
    "if ("+cond(branches[0])+") return 'block'; if ("+cond(branches[1])+") return 'both'; "+
    "if ("+cond(branches[2])+") { if ("+cond(failed)+") return 'failed'; return 'value'; } return 'accept';");
  function diagnostic(name,node) {
    assert.ok(ts.isStringLiteral(node),name);
    fn(name,"","string","return "+JSON.stringify(node.text)+";");
  }
  const thrown=node=>only(node,n=>ts.isNewExpression(n)&&n.expression.getText()==="TypeError").arguments[0];
  diagnostic("tcBothError",thrown(branches[1]));
  diagnostic("tcFailedError",thrown(failed));
  const fallback=decl(tree,"failureMessageFromContent");
  const msg=only(fallback,n=>ts.isConditionalExpression(n)&&n.condition.getText()==="text.length > 0");
  const guard=only(complete,n=>ts.isConditionalExpression(n)&&n.condition.getText().includes("this.callerCancelled"));
  fn("tcCancel","cancelled: boolean, failed: boolean","boolean","return "+
    guard.condition.getText().replace("this.callerCancelled(exec)","cancelled").replace("postResult.isError","failed")+";");
  diagnostic("tcEmptyFeedback",msg.whenFalse);
  const nonText=only(fallback,ts.isTemplateExpression);
  const warning=only(notify,ts.isTemplateExpression);
  function fromTemplate(name,args,n,vars){
    const out=[JSON.stringify(n.head.text)];
    for(const span of n.templateSpans){
      assert.ok(Object.hasOwn(vars,span.expression.getText()));
      out.push(vars[span.expression.getText()],JSON.stringify(span.literal.text));
    }
    fn(name,args,"string","return "+out.join(" + ")+";");
  }
  fromTemplate("tcNonText","kind: string",nonText,{"block.type":"kind"});
  fromTemplate("tcWarning","tool: string, id: string, msg: string",warning,
    {toolName:"tool",callId:"id","toolErrorMessage(error)":"msg"});
  const emit=only(notify,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.ctx.events.dispatch");
  diagnostic("tcEvent",emit.arguments[1].elements[1]);
  const compact=n=>n.getText().replace(/\s+/g,"");
  for(const [n,items] of [[post,["content:decision.feedback","...decisionContexts.length>0?{additionalContexts:decisionContexts}:{}",
    "...result.additionalContexts??[]","...decisionContexts,","this.createSuccessResult(exec,tool,decision.value)",
    "...decision.content!==undefined?{content:decision.content}:{}"]],
    [decl(tree,"finish"),["this.applyFinalContent(exec,materializedResult)","this.notifyResult(exec,finalResult)","returnfinalResult"]],
    [notify,["Object.freeze(exec)","callback(exec,result)","Promise.resolve(returned).catch(reportFailure)"]]]) {
    for(const part of items)assert.ok(compact(n).includes(part),part);
  }
  write(parts.join("\n")+"\n");
};
