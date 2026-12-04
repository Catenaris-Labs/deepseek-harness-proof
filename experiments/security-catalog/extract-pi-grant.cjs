// Project the response guards and exact error strings. The corresponding
// providers, storage, runtime and dialog source files are pinned by digest.
const assert = require("node:assert/strict");
module.exports = function grant({ts, pi, decl, only, write}) {
  const token = pi("ai/src/auth/oauth/openai-chatgpt.ts");
  const models = pi("ai/src/models.ts"), runtime = pi("coding-agent/src/core/model-runtime.ts");
  const ui = pi("coding-agent/src/modes/interactive/interactive-mode.ts");
  const auth = pi("coding-agent/src/core/auth-storage.ts");
  const cls = (tree, name) => only(tree, n => ts.isClassDeclaration(n) && n.name?.text === name);
  const flat = n => n.getText().replace(/\s+/g, "");
  const has = (n, ...parts) => {for (const part of parts) assert.ok(flat(n).includes(part), part);};
  const out = [];
  const emit = (name, params, type, expr) => out.push("function "+name+"("+params+"): "+type+" {return "+expr+";}");
  function stringExpr(node, vars) {
    if (ts.isStringLiteral(node)) return JSON.stringify(node.text);
    assert.ok(ts.isTemplateExpression(node),node.getText());
    const pieces = [JSON.stringify(node.head.text)];
    for (const span of node.templateSpans) {
      const term = vars[span.expression.getText()];
      assert.ok(term,span.expression.getText());
      pieces.push(term,JSON.stringify(span.literal.text));
    }
    return pieces.join(" + ");
  }
  const arg = s => only(s,ts.isThrowStatement).expression.arguments[0];
  const text = (name, node, params="", vars={}) => emit(name,params,"string",stringExpr(node,vars));
  const req = decl(token,"requestToken").body.statements;
  has(req[1],"if(!response.ok)",'response.text().catch(()=>"")');
  text("pgHttp",arg(req[1]),"status: string, detail: string",{"response.status":"status","responseBody || response.statusText":"detail"});
  has(req[2],"awaitresponse.json()"); has(req[3],'typeofdata!=="object"||data===null||Array.isArray(data)');
  text("pgObject",arg(req[3]));
  const required = decl(token,"requireTokenString").body.statements[0];
  const valid = flat(required.expression);
  assert.equal(valid,'typeofvalue!=="string"||value.trim().length===0');
  emit("pgInvalid","isString: boolean, blank: boolean","boolean",
    valid.replace('typeofvalue!=="string"',"!isString").replace("value.trim().length===0","blank"));
  text("pgField",arg(required),"field: string",{field:"field"});
  const unpack = decl(token,"credentialFromTokenResponse").body.statements;
  assert.deepEqual(unpack.slice(0,3).map(s=>flat(s.declarationList.declarations[0].initializer)),
    ['requireTokenString(token.access_token,"access_token")','requireTokenString(token.refresh_token,"refresh_token")','requireTokenString(token.scope,"scope")']);
  const expiry=flat(unpack[3].expression);
  assert.equal(expiry,'typeoftoken.expires_in!=="number"||!Number.isFinite(token.expires_in)||token.expires_in<=0');
  emit("pgBadExpiry","isNumber: boolean, finite: boolean, nonpositive: boolean","boolean",
    expiry.replace('typeoftoken.expires_in!=="number"',"!isNumber").replace("Number.isFinite(token.expires_in)","finite").replace("token.expires_in<=0","nonpositive"));
  text("pgExpiry",arg(unpack[3]));
  has(unpack[4],"scope.trim().split(/\\s+/).filter(Boolean)"); has(unpack[5],"!scopes.includes(DIRECT_TOKEN_SCOPE)");
  text("pgScope",decl(token,"DIRECT_TOKEN_SCOPE").initializer);
  text("pgMissingScope",arg(unpack[5]),"",{DIRECT_TOKEN_SCOPE:"pgScope()"});
  const result=unpack[6].expression.properties;
  assert.deepEqual(result.map(n=>n.name.text),["type","access","refresh","expires","clientId","scopes"]);
  assert.equal(flat(result[3].initializer),"Date.now()+token.expires_in*1000-EXPIRY_MARGIN_MS");
  const margin=decl(token,"EXPIRY_MARGIN_MS").initializer;
  assert.match(flat(margin),/^\d+\*\d+\*\d+$/);
  emit("pgMargin","","number",margin.getText());
  const exchange=decl(token,"exchangeAuthorizationCode").body.statements;
  has(exchange[1],'typeoftoken.id_token!=="string"||token.id_token.trim().length===0');
  text("pgId",arg(exchange[1]));
  has(decl(token,"loginOpenAIChatGPT"),"returnawaitexchangeAuthorizationCode(result.code,verifier,result.clientId,interaction.signal)",
    'if(interaction.signal.aborted)thrownewError("Logincancelled")');
  const store = decl(cls(auth,"AuthStorage"),"modify"), fs=decl(cls(auth,"FileAuthStorageBackend"),"withLockAsync");
  has(store,"this.storage.withLockAsync(async(content)=>","constnext=awaitfn(currentData[provider])",
    "constmerged:AuthStorageData={...currentData,[provider]:next}","JSON.stringify(merged,null,2)");
  has(fs,"const{result,next}=awaitfn(current);throwIfCompromised();options?.signal?.throwIfAborted();if(next!==undefined){writeFileSync(this.authPath,next,AUTH_FILE_WRITE_OPTIONS);}",
    "throwIfCompromised();returnresult");
  has(decl(auth,"AUTH_FILE_WRITE_OPTIONS"),'encoding:"utf-8",mode:0o600');
  has(decl(pi("coding-agent/src/core/runtime-credentials.ts"),"modify"),"this.store.modify(providerId,fn,options)");
  has(decl(cls(auth,"AuthStorage"),"create"),"newAuthStorage(newFileAuthStorageBackend(normalizedAuthPath),normalizedAuthPath)");
  has(cls(runtime,"ModelRuntime"),"newRuntimeCredentials(options.credentials??DefaultAuthStorage.create(options.authPath))",
    "this.models=createModels({credentials,modelsStore})");
  const login=decl(cls(models,"ModelsImpl"),"login");
  has(login,"awaitraceWithAbortSignal(loginOperation,signal)","this.credentials.modify(providerId,",
    "markMutationStarted?.();returncredential;","awaitmutation;","signal.throwIfAborted();thrownewModelsError");
  const storeErr=only(login,n=>ts.isNewExpression(n)&&n.expression.getText()==="ModelsError"&&n.arguments[0].text==="auth"&&n.arguments.length===3);
  text("pgStore",storeErr.arguments[1],"id: string",{providerId:"id"});
  const modelsError=pi("ai/src/utils/models-error.ts");
  has(decl(modelsError,"withCauseDetail"),"formatThrownValue(cause).trim()","!detail||message.includes(detail)");
  has(decl(pi("ai/src/utils/diagnostics.ts"),"formatThrownValue"),"returnvalue.message||value.name");
  const sync=cls(runtime,"CredentialSynchronizationError");
  const superCall=only(sync,n=>ts.isCallExpression(n)&&n.expression.kind===ts.SyntaxKind.SuperKeyword);
  text("pgSync",superCall.arguments[0],"id: string",{operation:'"login"',providerId:"id"});
  has(decl(runtime,"synchronizeCredentialState"),"thrownewCredentialSynchronizationError(providerId,operation,credential,{cause})");
  has(decl(runtime,"login"),'awaitthis.synchronizeCredentialState(providerId,"login",credential,signal)');
  const dialog=decl(ui,"showLoginDialog");
  const calls=[]; function visit(n){if(ts.isCallExpression(n)&&n.expression.getText()==="this.showError")calls.push(n);ts.forEachChild(n,visit);}
  visit(dialog); assert.equal(calls.length,2);
  has(dialog,'errorinstanceofError?error.message:String(error)','errorinstanceofCredentialSynchronizationError','errorMsg==="Logincancelled"');
  for (const [i,name] of ["pgSyncDialog","pgDialog"].entries())
    text(name,calls[i].arguments[0],"provider: string, message: string",{providerName:"provider",errorMsg:"message"});
  const errorLine=only(decl(ui,"showError"),ts.isTemplateExpression);
  text("pgErrorLine",errorLine,"message: string",{errorMessage:"message"});
  has(decl(ui,"showError"),'this.chatContainer.addChild(newThemedText(()=>theme.fg("error",');
  const provider=decl(pi("ai/src/providers/openai.ts"),"openaiProvider");
  const config=only(provider,n=>ts.isCallExpression(n)&&n.expression.getText()==="createProvider").arguments[0];
  const prop=(obj,k)=>obj.properties.find(p=>p.name?.text===k).initializer;
  text("pgProvider",prop(config,"id")); text("pgName",prop(config,"name"));
  has(prop(prop(config,"auth"),"oauth"),"lazyOAuth({","load:loadOpenAIChatGPTOAuth");
  has(pi("ai/src/providers/all.ts"),"openaiProvider()");
  has(decl(pi("ai/src/auth/oauth/load.ts"),"loadOpenAIChatGPTOAuth"),'importOAuthModule("./openai-chatgpt.ts")');
  has(decl(pi("ai/src/auth/helpers.ts"),"lazyOAuth"),"(awaitloaded()).login(interaction,options)");
  has(decl(token,"openaiChatGPTOAuth"),"login:loginOpenAIChatGPT","refresh:refreshAccessToken");
  write(out.join("\n")+"\n");
};
