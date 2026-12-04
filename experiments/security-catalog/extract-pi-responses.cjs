// Split the two credential-dependent decisions out of the real body builder.
// All other options reads must be named public properties. The executable
// projection is also used to compare fully serialized SDK request bodies.
const assert = require("node:assert/strict");

function publicBuilder(ts,tree,decl,only) {
  const names = ["getConfigurationUpdateEffort","buildParams"];
  const reads = new Set();
  const functions = names.map(name => {
    const f=decl(tree,name);
    const select=only(f.body,n=>ts.isCallExpression(n)&&n.expression.getText()==="isChatGPTSignIn");
    assert.deepEqual(select.arguments.map(n=>n.getText().replace(/\?\./g,".")),["model","options.apiKey"]);
    function visit(n) {
      if(n===select)return;
      if(ts.isIdentifier(n)&&n.text==="options"){
        const p=n.parent;
        assert.ok(ts.isPropertyAccessExpression(p)&&p.expression===n,p.getText());
        assert.ok(!["apiKey","headers","fetch","envAuth"].includes(p.name.text),p.name.text);
        reads.add(p.name.text);
      }
      ts.forEachChild(n,visit);
    }
    visit(f.body);
    const source=f.getText();
    const at=select.getStart()-f.getStart();
    const argsEnd=f.parameters.at(-1).end-f.getStart();
    return source.slice(0,argsEnd)+", signedIn: boolean"+source.slice(argsEnd,at)+
      "signedIn"+source.slice(at+select.getWidth());
  });
  return {reads:[...reads].sort(),functions};
}
module.exports={publicBuilder,extract({pi,sdk,ts,decl,only,write}){
  const tree=pi("ai/src/api/openai-responses.ts"), provider=pi("ai/src/providers/openai.ts");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const has=(n,...terms)=>{for(const t of terms)assert.ok(compact(n).includes(t),t);};
  const base=decl(pi("ai/catalog/providers/openai.ts"),"BASE_URL").initializer.text;
  has(provider,'id:"openai"', 'baseUrl:'+JSON.stringify(base), 'api:openAIResponsesApi()');
  has(pi("ai/src/api/openai-responses.lazy.ts"),'lazyApi(()=>import("./openai-responses.ts"))');
  const classified=decl(tree,"isChatGPTSignIn");
  const branch=only(classified,ts.isReturnStatement).expression;
  const condition=compact(branch).replaceAll("model.provider","provider").replaceAll("model.baseUrl","base")
    .replace("apiKey!==undefined","present").replace('apiKey.startsWith("sk-")',"keyPrefix");
  assert.equal(condition,'(provider==="openai"&&base==="https://api.openai.com/v1"&&present&&!keyPrefix)');
  const prefix=only(branch,ts.isCallExpression).arguments[0].text;
  const builder=publicBuilder(ts,tree,decl,only);
  const simple=decl(tree,"streamSimple");
  has(simple,"...buildBaseOptions(model,context,options,options?.apiKey)","returnstream(model,context,{...base,reasoningEffort,}");
  has(decl(pi("ai/src/api/simple-options.ts"),"buildBaseOptions"),"apiKey:apiKey||options?.apiKey","headers:options?.headers","fetch:options?.fetch");
  const create=decl(tree,"createClient");
  has(create,"...getIdentityHeaders(model,identity),...model.headers","Object.assign(headers,optionsHeaders)",
    "newOpenAI({apiKey,baseURL:model.baseUrl,dangerouslyAllowBrowser:true,fetch,defaultHeaders:headers,})");
  has(decl(tree,"getClientApiKey"),"if(apiKey)returnapiKey;");
  const stream=only(tree,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="stream"&&ts.isArrowFunction(n.initializer));
  has(stream,"getConfigurationUpdateEffort(model,options,compat)","getClientApiKey(model.provider,options?.apiKey,options?.headers)",
    "constclient=createClient(model,normalizedContext,apiKey,options?.headers,options?.identity,options?.fetch,cacheSessionId,)",
    "maxRetries:0,","()=>client.responses.create(params,requestOptions).withResponse()","maxRetries:options?.maxRetries");
  const api=sdk("resources/responses/responses.ts");
  const post=only(api,n=>ts.isCallExpression(n)&&n.expression.getText()==="this._client.post"&&n.arguments[0]?.text==="/responses");
  has(post,"{body,...options,stream:body.stream??false,__security:{bearerAuth:true}}","{streamFromBody:true}");
  const body=decl(tree,"buildParams");
  has(body,"store:false","Object.assign(params,samplingParams)");
  const target=new URL(base+post.arguments[0].text);
  const str=(name,value)=>"function "+name+"(): string {return "+JSON.stringify(value)+";}";
  write([str("responseBase",base),str("responseUrl",target.href),str("responseHost",target.hostname),
    str("responseScheme",target.protocol),str("responsePort",target.port),str("responseResource",target.pathname),
    str("responseKeyPrefix",prefix),
    "function responseClass(provider: string,base: string,present: boolean,keyPrefix: boolean): boolean {return "+condition+";}",
    "function responseBodyReads(): string[] {return "+JSON.stringify(builder.reads)+";}"].join("\n")+"\n");
}};
