// Read the form fields, secret roles, notification guard and public envelope from pinned DSH.
const assert=require("node:assert/strict");
module.exports=({ts,dsh,decl,field,only,base,webProfile,pinnedText,write})=>{
  const compact=n=>n.getText().replace(/\s+/g,"");
  const check=(n,...pieces)=>pieces.forEach(piece=>assert.ok(compact(n).includes(piece),piece));
  const stock=name=>{
    const match=base.match(new RegExp("    - id: ([^\\n]+)\\n      name: '@deepseek-ai/dsh-"+name+"'"));
    assert.ok(match,name);
    return match[1];
  };
  function fields(tree) {
    const object=decl(tree,"Config").initializer;
    assert.match(object.expression.getText(),/^(?:z|Schema)\.object$/);
    return object.arguments[0].properties.map(prop=>{
      assert.ok(ts.isPropertyAssignment(prop));
      // These two stock object schemas contain scalar leaves, lists of constants
      // and dictionary elements. Nested volatility would require another projection.
      const calls=[];
      let expr=prop.initializer;
      while(ts.isCallExpression(expr)&&ts.isPropertyAccessExpression(expr.expression)) {
        calls.push([expr.expression.name.text,expr.arguments[0]?.text]);
        expr=expr.expression.expression;
      }
      const roles=calls.filter(([name])=>name==="role");
      const live=calls.some(([name])=>name==="volatile");
      if(!live)assert.ok(!compact(prop).includes(".volatile("));
      return {name:prop.name.getText(),live,secret:roles.some(([,tag])=>tag==="secret")};
    });
  }
  const search=fields(dsh("web/web-search-deepseek/src/index.ts")), account=fields(dsh("account/deepseek-account/src/index.ts"));
  assert.deepEqual(search.filter(x=>x.secret).map(x=>x.name),["apiKey"]);
  assert.ok(search.every(x=>x.live));
  // Compile the seven leaf constructors and public metadata. Only the static schema
  // expressions and fixed provider constants may supply a value here.
  const source=dsh("web/web-search-deepseek/src/index.ts"), provider=dsh("web/web-search-deepseek/src/provider.ts");
  const leaves=decl(source,"Config").initializer.arguments[0].properties.map(p=>{
    const meta={},chain=[];
    let expr=p.initializer;
    while(ts.isCallExpression(expr)) {
      const member=expr.expression;
      assert.ok(ts.isPropertyAccessExpression(member));
      chain.unshift({name:member.name.text,args:expr.arguments});
      expr=member.expression;
    }
    assert.equal(expr.getText(),"z");
    const type=chain.shift().name;
    assert.ok(["number","string"].includes(type));
    for(const {name,args} of chain) {
      if(name==="volatile")continue;
      assert.ok(["step","min","role","default"].includes(name),name);
      let val=args[0];
      if(ts.isIdentifier(val))val=decl(val.text==="DEFAULT_API_KEY_ENV"?source:provider,val.text).initializer;
      assert.ok(ts.isNumericLiteral(val)||ts.isStringLiteral(val));
      meta[name]=ts.isNumericLiteral(val)?Number(val.text):val.text;
    }
    if(meta.role==="secret"){delete meta.default;delete meta.required;}
    return [type,JSON.stringify(meta)];
  });
  const schemaImpl=pinnedText("dsh:vendor/schemastery/src/index.ts").replace(/\s+/g,"");
  for(const code of ["value:globalThis.__schemastery_index__++","if(options.refs)","returnrefs[options.uid!]","schema.meta.default={}","constresult={uid:this.uid,refs:globalThis.__schemastery_refs__}"])
    assert.ok(schemaImpl.includes(code),code);
  const settings=dsh("settings/settings/src/index.ts"), desc=decl(settings,"describe");
  check(desc,"if(form===undefined)return[]","constraw=JSON.stringify([entry.fiber.uid,schema.toJSON(),entry.options.config??{}])",
    "value:options?.redactSecrets?redacted.value:value","base:options?.redactSecrets?redactSecrets(formasz<never>,base).value:base",
    "user:options?.redactSecrets?redactSecrets(formasz<never>,user).value:user","{secrets:redacted.secrets}",
    "if(active.has(id)||previous.raw===undefined)continue","raw:undefined,revision",
    "previous===undefined?0:previous.revision+Number(previous.raw!==raw)");
  const updated=only(desc,n=>ts.isIfStatement(n)&&n.expression.getText().includes("previous.autoGenerate !== autoGenerate"));
  assert.equal(compact(updated.expression),"previous?.raw!==raw||previous.autoGenerate!==autoGenerate");
  const notification=only(updated,ts.isCallExpression);
  assert.deepEqual(notification.arguments.map(n=>compact(n)),["'settings/document-updated'","entry.options.idasSettingsNamespace","revision"]);
  const writable=only(settings,n=>ts.isGetAccessorDeclaration(n)&&n.name.getText()==="writable");
  assert.equal(compact(writable.body),"{returntrue}");
  const visible=only(desc,n=>ts.isReturnStatement(n)&&n.expression?.getText().startsWith("[{"));
  check(visible,"applies:'live'asconst","schema:form.toJSON()");
  const eventName=notification.arguments[0].text;
  const remotes=dsh("api/remotes/src/index.ts"), registry=dsh("api/remotes/src/remote-events.ts");
  const registered=only(registry,n=>ts.isObjectLiteralExpression(n)&&n.properties.some(p=>p.name.getText()==="event"&&p.initializer.text===eventName));
  assert.deepEqual(registered.properties.map(p=>p.name.getText()),["event","mode"]);
  assert.equal(field(registered,"mode").text,"emit");
  assert.ok(webProfile.includes("name: '@deepseek-ai/dsh-api-remotes'"));
  check(decl(remotes,"remoteEventSource"),"queue.push({event,args:assertJsonArgs(event,args),...resources===undefined?{}:{resources}})");
  check(decl(dsh("api/gateway/src/index.ts"),"consumeRemoteEvents"),"elsethis.broadcastRemoteEvent(dispatch)");
  dsh("util/values/src/index.ts");
  const schema=dsh("settings/settings/src/schema.ts");
  check(decl(schema,"volatileForm"),"if(schema.meta.volatile)returnplainSchema(schema)","Object.keys(dict).length===0?undefined:z.object(dict)");
  check(decl(schema,"projectForm"),"Object.entries(schema.dict??{})","field===undefined?[]:[[key,projectForm(child,field)]]");
  const redact=dsh("settings/settings/src/redact.ts");
  check(decl(redact,"walk"),"if(node.meta?.role==='secret'){secrets.push({path,set:value!==undefined})","returnundefined",
    "if(stripped!==undefined)rebuilt[key]=stripped");
  const rpc=dsh("api/settings-controller/src/index.ts");
  const view=decl(rpc,"namespaceView");
  check(view,"ns:String(descriptor.ns)","autoGenerate:descriptor.autoGenerate","schema:descriptor.schema","value:descriptor.value",
    "base:descriptor.base","user:descriptor.user","applies:descriptor.applies","path:[...secret.path],set:secret.set","revision:descriptor.revision");
  check(decl(rpc,"describe"),"namespaces:settings.describe({redactSecrets:true}).map(namespaceView)","hasDocument:true","writable:settings.writable");
  check(decl(rpc,"write"),"settings.describe({redactSecrets:true}).find(candidate=>candidate.ns===namespace)","returnnamespaceView(descriptor)");
  dsh("web/web-search-deepseek/src/provider.ts");
  for(const file of ["cordis/src/fiber","schemastery/src/index","cosmokit/src/volatile","cosmokit/src/types","cosmokit/src/misc"])
    pinnedText("dsh:vendor/"+file+".ts");
  const fn=(name,args,type,value)=>"function "+name+"("+args+"): "+type+" {return "+value+";}";
  write([fn("settingsSearchNs","","string",JSON.stringify(stock("web-search-deepseek"))),
    fn("settingsEventName","","string",JSON.stringify(eventName)),
    fn("settingsSchemaNames","","string[]",JSON.stringify(search.map(x=>x.name))),
    fn("settingsSchemaTypes","","string[]",JSON.stringify(leaves.map(x=>x[0]))),
    fn("settingsSchemaMetadata","","string[]",JSON.stringify(leaves.map(x=>x[1]))),
    fn("settingsAccountHasForm","","boolean",String(account.some(x=>x.live))),
    fn("settingsPublicFields","","string[]",JSON.stringify(search.filter(x=>x.live&&!x.secret).map(x=>x.name))),
    fn("settingsSecretField","","string",JSON.stringify(search.find(x=>x.secret).name)),
    fn("settingsChangedNotice","sameRaw: boolean, sameAuto: boolean","boolean",
      updated.expression.getText().replace("previous?.raw !== raw","!sameRaw").replace("previous.autoGenerate !== autoGenerate","!sameAuto"))
  ].join("\n")+"\n");
};
