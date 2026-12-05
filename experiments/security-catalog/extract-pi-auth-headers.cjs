const assert = require("node:assert/strict");
module.exports = ({pi, sdk, ts, only, decl}) => {
  const runtime = pi("coding-agent/src/core/model-runtime.ts");
  const compact = n => n.getText().replace(/\s+/g,"");
  const shape = (n,...parts) => {for (const p of parts) assert.ok(compact(n).includes(p),p);};
  const hook = decl(pi("coding-agent/src/core/sdk.ts"),"buildRequestOptions");
  const cond = only(hook,n=>ts.isConditionalExpression(n) && n.condition.getText().includes("hasHandlers"));
  assert.equal(cond.condition.expression.name.text,"hasHandlers");
  assert.equal(cond.whenTrue.getText(),"headerRunner.emitBeforeProviderHeaders(headers)");
  assert.equal(cond.whenFalse.getText(),"headers");
  shape(hook,"constheaderRunner=extensionRunnerRef.current;");
  shape(decl(runtime,"mergeHeaders"),"constmerged={...base}","existingName.toLowerCase()===lowerName","deletemerged[existingName]","merged[name]=value;");
  shape(decl(runtime,"prepareRequest"),"mergeHeaders(mergeHeaders(getOpenCodeSessionHeaders(requestModel,sessionId),resolution.auth.headers),providerOptions.headers,)",
    "awaittransformHeaders(headers??{})","apiKey:providerOptions.apiKey??resolution.auth.apiKey");
  const responses = pi("ai/src/api/openai-responses.ts");
  const choose = decl(responses,"getClientApiKey");
  const branches = choose.body.statements;
  const calls=[];
  function scan(n){if(ts.isCallExpression(n)) calls.push(n);ts.forEachChild(n,scan);}
  scan(branches[1].expression);
  assert.equal(calls.length,2);
  assert.ok(calls.every(c=>c.expression.getText()==="hasHeader" && c.arguments[0].getText()==="headers"));
  assert.equal(branches[1].expression.operatorToken.kind,ts.SyntaxKind.BarBarToken);
  shape(decl(responses,"hasHeader"),"key.toLowerCase()===expected&&value!==null&&value.trim().length>0");
  shape(decl(responses,"createClient"),"...getIdentityHeaders(model,identity),...model.headers","Object.assign(headers,optionsHeaders)","defaultHeaders:headers");
  const client=sdk("client.ts");
  const validate=decl(client,"validateHeaders");
  const [values,nulls]=validate.body.statements;
  const guard=(stmt,member,names,args)=> {
    const left=stmt.expression.left,right=stmt.expression.right;
    assert.equal(stmt.expression.operatorToken.kind,ts.SyntaxKind.BarBarToken);
    assert.deepEqual([left,right].map(c=>c.expression.getText()),[member,member]);
    assert.deepEqual([left,right].map(c=>c.arguments[0].text),names);
    assert.ok(ts.isReturnStatement(stmt.thenStatement.statements[0]));
    return stmt.expression.getText().replace(left.getText(),args[0]).replace(right.getText(),args[1]);
  };
  const hasValue=guard(values,"values.get",["authorization","api-key"],["authValue","otherValue"]);
  const hasNull=guard(nulls,"nulls.has",["authorization","api-key"],["authNull","otherNull"]);
  shape(decl(client,"buildHeaders"),":authenticationHeaders,x509Headers?.defaultHeaders??this._options.defaultHeaders,bodyHeaders,x509Headers?.requestHeaders??options.headers");
  shape(client,"options.defaultHeaders=buildHeaders([parsed,options.defaultHeaders])");
  shape(decl(client,"bearerAuth"),'Authorization:`Bearer${apiKey}`');
  shape(sdk("internal/headers.ts"),"yield[name,null]","targetHeaders.delete(lowerName)","targetHeaders.append(lowerName,value)","nullHeaders.add(lowerName)");
  const bearer=only(decl(client,"bearerAuth"),n=>ts.isTemplateExpression(n) &&
    n.templateSpans.length===1 && n.templateSpans[0].expression.getText()==="apiKey");
  shape(client,"customHeadersEnv.split('\\n')","constcolon=line.indexOf(':')",
    "parsed[line.substring(0,colon).trim()]=line.substring(colon+1).trim()");
  shape(decl(client,"_callApiKey"),"typeofapiKey!=='function'","capture?.(this.apiKey)");
  const token = q=>JSON.stringify(q);
  return [
    "function piHeaderBearer(key: string): string {return "+token(bearer.head.text)+" + key + "+token(bearer.templateSpans[0].literal.text)+";}",
    "function piHeaderEvent(): string {return "+token(cond.condition.arguments[0].text)+";}",
    "function piHeaderPrimary(): string {return "+token(calls[0].arguments[1].text)+";}",
    "function piHeaderGateway(): string {return "+token(calls[1].arguments[1].text)+";}",
    "function piHeaderFallback(): string {return "+branches[1].thenStatement.expression.getText()+";}",
    "function piHeaderAccept(authValue: boolean,otherValue: boolean,authNull: boolean,otherNull: boolean): boolean { return ("+hasValue+") || ("+hasNull+"); }"
  ].join("\n")+"\n";
};
