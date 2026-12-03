// Specialize the adapter and SDK to stock DeepSeek chat with plain API-key
// authentication, default headers, an ordinary JSON body and SDK retries off.
const assert = require("node:assert/strict");
module.exports = ({pi,sdk,ts,decl,only,field,call,write}) => {
  const compact = n=>n.getText().replace(/\s+/g,"");
  const check = (n,...pieces)=>{for(const v of pieces)assert.ok(compact(n).includes(v),v);};
  const factory = decl(pi("ai/src/providers/deepseek.ts"),"deepseekProvider");
  const descriptor = call(factory,"createProvider").arguments[0];
  const provider = field(descriptor,"id").text, base = field(descriptor,"baseUrl").text;
  const vars = call(descriptor,"envApiKeyAuth").arguments[1].elements.map(n=>n.text);
  assert.ok(!descriptor.properties.some(p=>p.name?.text==="headers"));
  assert.deepEqual(vars,["DEEPSEEK_API_KEY"]);
  const models = decl(pi("ai/catalog/providers/deepseek.ts"),"MODELS").initializer.elements;
  const names=models.map(m=>{
    assert.equal(field(m,"baseUrl").text,base);
    assert.equal(field(m,"provider").text,provider);
    assert.equal(field(m,"api").text,"openai-completions");
    assert.ok(!m.properties.some(p=>p.name?.text==="headers"));
    return field(m,"id").text;
  });
  const registry=pi("ai/src/models.ts"), auth=pi("ai/src/auth/resolve.ts");
  const getAuth=only(registry,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="getAuth"&&n.body);
  check(getAuth,"this.providers.get(providerId)","resolveProviderAuth(provider,this.credentials,this.authContext,");
  const core=name=>pi("coding-agent/src/core/"+name+".ts");
  const runtime=core("model-runtime"), cli=core("sdk");
  const method=(tree,name)=>only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name&&n.body);
  check(method(runtime,"prepareRequest"),"this.models.getProvider(model.provider)","awaitthis.getAuth(model,",
    "resolution.auth.baseUrl?{...model,baseUrl:resolution.auth.baseUrl}:model","apiKey:providerOptions.apiKey??resolution.auth.apiKey");
  check(method(runtime,"getAuth"),"awaitthis.models.getAuth(providerOrModel,overrides)","resolveConfiguredModelHeaders(");
  check(method(runtime,"streamSimple"),"awaitthis.prepareRequest(model,options)","prepared.provider.streamSimple(prepared.model,transcript,prepared.options");
  check(cli,"returnmodelRuntime.streamSimple(model,context,requestOptions)","onPayload:transformProviderPayload");
  check(decl(cli,"transformProviderPayload"),'if(!runner?.hasHandlers("before_provider_request"))returnpayload');
  check(decl(cli,"buildRequestOptions"),'headerRunner?.hasHandlers("before_provider_headers")?headerRunner.emitBeforeProviderHeaders(headers):headers');
  check(decl(core("resolve-config-value"),"resolveHeadersOrThrow"),"if(!headers)returnundefined");
  check(decl(core("provider-composer"),"resolveConfiguredModelHeaders"),"rawModelHeaders(model,config,extension)");
  const catalog=core("remote-catalog-provider");
  check(runtime,"returnwithRemoteCatalog(provider,options.catalogBaseUrl,builtinModelDataGeneratedAt)");
  check(decl(catalog,"withRemoteCatalog"),'mergeModels(provider.getModels(),dynamicModels.filter((model)=>isModelType(model,"chat")),)');
  check(decl(catalog,"mergeModels"),'for(constmodelof[...baseline,...dynamic])merged.set(', 'getModelType(model)', 'model.id');
  check(decl(auth,"resolveProviderAuthWithSignal"),"readCredential(credentials,provider.id,signal)",
    'stored.type==="api_key"&&provider.auth.apiKey',"returnundefined;","resolveApiKey(requestAuthContext,provider.auth.apiKey,provider.id,undefined,signal)");
  check(decl(auth,"readCredential"),"credentials.read(providerId,{signal})");
  const helper=decl(pi("ai/src/auth/helpers.ts"),"envApiKeyAuth");
  check(helper,"if(credential?.key)","apiKey:credential.key","for(constenvVarofenvVars)","awaitctx.env(envVar)","if(value)return{auth:{apiKey:value},source:envVar}");
  check(decl(catalog,"remoteModels"),"entry&&isNewer(entry.lastModified,localGeneratedAt)?entry.models:[]");
  const newer=decl(catalog,"isNewer").body.statements[0].expression;
  assert.equal(compact(newer),"localGeneratedAt===undefined||(lastModified!==undefined&&lastModified>localGeneratedAt)");
  check(decl(catalog,"withRemoteCatalog"),
    "remoteModels(stored,localGeneratedAt).filter((model)=>model.provider===provider.id)",
    "dynamicModels=restored","if(!context.allowNetwork||context.signal.aborted)return");
  const adapter=pi("ai/src/api/openai-completions.ts");
  check(decl(adapter,"createClient"),"apiKey,baseURL:model.baseUrl,","defaultHeaders:headers");
  check(decl(adapter,"getClientApiKey"),"if(apiKey)returnapiKey;");
  assert.equal(compact(call(adapter,"client.chat.completions.create")),"client.chat.completions.create(params,requestOptions)");
  check(decl(adapter,"requestOptions"),"maxRetries:0");
  // Certify how the prepared JSON builder can observe the request options.
  // All formal arguments are supplied at this call site, so parameter defaults do not run.
  assert.equal(call(adapter,"buildParams").arguments.length,6);
  const forwards=new Set(["resolveClampedThinkingBudget","buildChatTemplateValues","resolveChatTemplateKwargValue"]);
  const visited=new Set(), reads=new Set();
  function recordReads(name) {
    if(visited.has(name))return;
    visited.add(name);
    function visit(n) {
      if(ts.isIdentifier(n)&&n.text==="options") {
        const use=n.parent;
        if(ts.isPropertyAccessExpression(use)&&use.expression===n) reads.add(use.name.text);
        else {
          assert.ok(ts.isCallExpression(use)&&use.arguments[1]===n&&forwards.has(use.expression.getText()),use.getText());
          recordReads(use.expression.getText());
        }
      }
      ts.forEachChild(n,visit);
    }
    visit(decl(adapter,name).body);
  }
  recordReads("buildParams");
  assert.ok(!reads.has("apiKey")&&!reads.has("headers"));
  const retryCall=call(adapter,"retryProviderRequest");
  check(retryCall,"()=>client.chat.completions.create(params,requestOptions).withResponse()","maxRetries:options?.maxRetries");
  const retry=pi("ai/src/utils/provider-retry.ts"), run=decl(retry,"retryProviderRequest");
  check(run,"options.maxRetries??0","returnawaitrequest()","retriesRemaining<=0||!isProviderError(error)||!isRetryableProviderError(error)","retriesRemaining--;","awaitabortableSleep(");
  const status=decl(retry,"isRetryableProviderError").body.statements;
  assert.equal(compact(status[1]),'if(shouldRetry==="true")returntrue;');
  assert.equal(compact(status[2]),'if(shouldRetry==="false")returnfalse;');
  assert.equal(compact(status[3]),'if(error.status===undefined)returntrue;');
  const condition=status[4].expression.getText().replaceAll("error.status","status").replace('typeof status === "number" && ','');
  const chat=sdk("resources/chat/completions/completions.ts");
  const post=only(chat,n=>ts.isCallExpression(n)&&ts.isPropertyAccessExpression(n.expression)&&n.expression.name.text==="post"&&n.expression.expression.getText()==="this._client"&&n.arguments[0]?.text==="/chat/completions");
  check(post,"body,...options,stream:body.stream??false,__security:{bearerAuth:true}");
  const client=sdk("client.ts");
  check(decl(client,"buildURL"),"newURL(baseURL+(baseURL.endsWith('/')&&path.startsWith('/')?path.slice(1):path))");
  const verb=call(decl(client,"post"),"this.methodRequest").arguments[0].text.toUpperCase();
  check(decl(client,"_callApiKey"),"if(typeofapiKey!=='function'){capture?.(this.apiKey);returnfalse;}");
  check(decl(sdk("internal/realtime-credentials.ts"),"resolveRealtimeAPIKey"),"apiKey:apiKey===undefined?client.apiKey:apiKey");
  const bearer=decl(client,"bearerAuth").body.statements.at(-1);
  const authEntry=only(bearer,ts.isPropertyAssignment);
  assert.equal(authEntry.name.getText(),"Authorization");
  assert.equal(authEntry.initializer.templateSpans[0].expression.getText(),"apiKey");
  check(decl(client,"buildRequest"),"this.buildURL(path!,queryasRecord<string,unknown>,defaultBaseURL)",
    "this.authHeaders(inputOptions,inputOptions.__security??{bearerAuth:true})","encodedBody=this.buildBody({options})","method,headers:reqHeaders,","...(body&&{body})");
  check(only(client,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="fetchWithTimeout"),"fetchOptions.method=method.toUpperCase()","(this.#x509Fetch??this.fetch).call(undefined,url,fetchOptions)");
  const enc=decl(sdk("internal/request-options.ts"),"FallbackEncoder");
  check(enc,"encoded=JSON.stringify(body);","body:encoded");
  const contentType=only(enc,n=>ts.isPropertyAssignment(n)&&n.name.text==="content-type").initializer.text;
  const line=(name,args,type,expr)=>'function '+name+'('+args+'): '+type+' {return '+expr+';}';
  const target=new URL(base+post.arguments[0].text);
  assert.equal(target.search,"");
  assert.equal(target.hash,"");
  write([line("piDsScheme","","string",JSON.stringify(target.protocol)),
    line("piDsHostname","","string",JSON.stringify(target.hostname)),line("piDsPort","","string",JSON.stringify(target.port)),
    line("piDsResource","","string",JSON.stringify(target.pathname)),line("piDsModels","","string[]",JSON.stringify(names)),line("piDsProvider","","string",JSON.stringify(provider)),
    line("piDsBase","","string",JSON.stringify(base)),
    line("piDsCatalogIsNewer","hasLocal: boolean, builtinStamp: number, hasStamp: boolean, stamp: number","boolean",
      newer.getText().replace("localGeneratedAt === undefined","!hasLocal")
        .replace("lastModified !== undefined","hasStamp").replace("lastModified > localGeneratedAt","stamp > builtinStamp")),
    line("piDsBodyOptions","","string[]",JSON.stringify([...reads].sort())),
    line("piDsEnv","","string",JSON.stringify(vars[0])),line("piDsUrl","","string",JSON.stringify(base)+' + '+post.arguments[0].getText()),
    line("piDsVerb","","string",JSON.stringify(verb)),line("piDsContentType","","string",JSON.stringify(contentType)),
    line("piDsBearer","key: string","string",JSON.stringify(authEntry.initializer.head.text)+" + key"),
    line("piDsRetry","header: string, knownStatus: boolean, status: number","boolean",
      'header === "true" ? true : header === "false" ? false : !knownStatus || '+condition)
  ].join("\n")+"\n");
};
