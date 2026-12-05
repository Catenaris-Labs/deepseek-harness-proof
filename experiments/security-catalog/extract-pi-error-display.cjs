const assert = require("node:assert/strict");
module.exports = ({pi,sdk,ts,decl,only}) => {
  const error = pi("ai/src/utils/error-body.ts"), responses = pi("ai/src/api/openai-responses.ts");
  const compact = n => n.getText().replace(/\s+/g,"");
  const has = (n,...parts) => {for(const part of parts) assert.ok(compact(n).includes(part),part);};
  const choose=decl(error,"formatProviderError").body.statements[0].expression;
  const substitutions={"norm.messageCarriesBody":"carries","norm.status === undefined":"noStatus","norm.body === undefined":"noBody"};
  let expr=choose.getText();
  for(const [a,b] of Object.entries(substitutions)){assert.ok(expr.includes(a));expr=expr.replace(a,b);}
  const catcher=only(responses,n=>ts.isCatchClause(n)&&n.block.getText().includes("formatProviderError("));
  const stop=catcher.block.statements[0].expression.right;
  assert.equal(stop.condition.getText(),"options?.signal?.aborted");
  const hint=only(catcher,n=>ts.isIfStatement(n)&&n.expression.getText().includes('includes("subscription_sharing_usage_limit_exceeded")'));
  const next=hint.elseStatement;
  const app=n=>n.thenStatement.statements[0].expression.right;
  const format=decl(error,"formatProviderError").body.statements[0].thenStatement.statements[0].expression.whenTrue;
  const pre=only(catcher,n=>ts.isCallExpression(n)&&n.expression.getText()==="formatProviderError").arguments[1];
  has(decl(error,"normalizeProviderError"),"body===undefined||error.message.includes(body)");
  has(decl(error,"extractBody"),"bodyText.trim()","truncateErrorText(trimmed,MAX_PROVIDER_ERROR_BODY_CHARS)");
  has(decl(error,"pickBodyText"),"if(isPlainNonEmptyObject(error.error))returnsafeJsonStringify(error.error)");
  has(decl(error,"truncateErrorText"),"ownedSlice(text,0,maxChars)");
  has(decl(pi("ai/src/utils/text.ts"),"ownedSlice"),".slice(0,-1)");
  const trunc=decl(error,"truncateErrorText").body.statements.at(-1).expression;
  const client=sdk("client.ts"),errors=sdk("core/error.ts");
  has(client,"consterrJSON=safeJSON(errText)","consterrMessage=errJSON?undefined:errText","this.makeStatusError(response.status,errJSON,errMessage,response.headers)");
  has(decl(client,"makeStatusError"),".error==null?{error}:error");
  has(decl(errors,"makeMessage"),"typeoferror.message==='string'?error.message:JSON.stringify(error.message)","JSON.stringify(error):message");
  has(decl(errors,"generate"),"?.['error']");
  has(catcher,'formatProviderError(normalizeProviderError(error),',
    'output.errorMessage=errorMessage','stream.push({type:"error",reason:output.stopReason,error:output})');
  const session = pi("coding-agent/src/core/agent-session.ts");
  const handler = only(session,n=>ts.isPropertyDeclaration(n)&&n.name.getText()==="_handleAgentEvent");
  has(handler,'this.sessionManager.appendMessage(event.message)');
  const manager = pi("coding-agent/src/core/session-manager.ts");
  has(decl(manager,"appendMessage"),'type:"message"','message,};','this._appendEntry(entry)');
  has(decl(manager,"_appendEntry"),'this._persist(entry)');
  has(decl(manager,"_persist"),'JSON.stringify(e)','JSON.stringify(entry)');
  const loop=decl(pi("agent/src/agent-loop.ts"),"streamAssistantResponse");
  has(loop,'case"error":{constfinalMessage=awaitresult()','emit({type:"message_end",message:finalMessage})');
  has(pi("ai/src/api/lazy.ts"),'if(event.type==="error")result=event.error');
  has(pi("ai/src/utils/event-stream.ts"),'if(event.type==="error"){returnevent.error;');
  const lit=s=>JSON.stringify(s), f=(n,args,ty,body)=>"function "+n+"("+args+"): "+ty+" { return "+body+"; }";
  assert.deepEqual(format.templateSpans.map(s=>s.expression.getText()),["prefix","norm.status","norm.message"]);
  assert.equal(pre.templateSpans[0].expression.getText(),'model.provider === "openai" ? "OpenAI" : model.provider');
  const templates=[app(hint),app(next)];
  assert.deepEqual(templates.map(t=>t.templateSpans[0].expression.getText()),["errorMessage","errorMessage"]);
  return [
    f("piErrUseMessage","carries: boolean,noStatus: boolean,noBody: boolean","boolean",expr),
    f("piErrReason","aborted: boolean","string","aborted ? "+stop.whenTrue.getText()+" : "+stop.whenFalse.getText()),
    f("piErrLead","provider: string,status: string","string",'(provider === "openai" ? "OpenAI" : provider) + '+lit(pre.templateSpans[0].literal.text+format.templateSpans[0].literal.text)+" + status + "+lit(format.templateSpans[1].literal.text)),
    f("piErrCap","","number",decl(error,"MAX_PROVIDER_ERROR_BODY_CHARS").initializer.getText()),
    f("piErrTruncated","omitted: string","string",lit(trunc.templateSpans[0].literal.text)+" + omitted + "+lit(trunc.templateSpans[1].literal.text)),
    ...[hint,next].map((n,j)=>f("piErrMarker"+(j+1),"","string",n.expression.arguments[0].getText())),
    ...templates.map((t,j)=>f("piErrSuffix"+(j+1),"","string",lit(t.templateSpans[0].literal.text+decl(responses,t.templateSpans[1].expression.getText()).initializer.text)))
  ].join("\n")+"\n";
};
