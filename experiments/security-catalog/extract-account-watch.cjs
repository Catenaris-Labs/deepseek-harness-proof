const assert = require("node:assert/strict");

module.exports = function ({ts,dsh,only,decl,field,call,lower,write}) {
  const account = dsh("account/deepseek-account/src/index.ts");
  const proto = dsh("typert/protocol/src/index.ts");
  const gateway = dsh("api/gateway/src/index.ts");
  const cls = only(account,n=>ts.isClassDeclaration(n)&&n.name?.text==="DeepSeekAccount");
  const method = n=>decl(cls,n);
  const compact = n=>n.getText().replace(/\s+/g,"");
  const lines = [];
  const fn = (name,args,type,expr)=>lines.push("function "+name+"("+args+"): "+type+" { return "+expr+"; }");
  const ctor = cls.members.find(ts.isConstructorDeclaration);
  const binding = call(ctor,"super");
  const ns = field(binding.arguments[2],"namespace").text;
  assert.equal(binding.arguments[1].text,"deepseekAccount");
  const imported = account.statements.find(s=>s.moduleSpecifier?.text==="@deepseek-ai/dsh-typert-protocol");
  assert.ok(imported.importClause.namedBindings.elements.some(s=>s.name.text==="Remote"&&!s.propertyName));
  const rows = [];
  for(const m of cls.members){
    const ds = ts.canHaveDecorators(m)?ts.getDecorators(m)??[]:[];
    for(const annotation of ds) {
      assert.ok(ts.isMethodDeclaration(m));
      const e=annotation.expression;
      const props=ts.isCallExpression(e)?e.arguments[0].properties:[];
      assert.equal((ts.isCallExpression(e)?e.expression:e).getText(),"Remote");
      const options=Object.fromEntries(props.map(p=>[p.name.getText(),p.initializer.text]));
      assert.ok(Object.keys(options).every(k=>["name","mode"].includes(k)));
      const name=m.name.getText(),wire=options.name??name;
      rows.push({ep:ns+"/"+wire,member:name,stream:options.mode==="stream",arity:m.parameters.filter(p=>p.name.getText()!=="signal").length,signal:m.parameters.some(p=>p.name.getText()==="signal")});
    }
  }
  assert.equal(new Set(rows.map(r=>r.ep)).size,rows.length);
  const bindingTable=(name,key,type,fallback)=>fn(name,"ep: string",type,
    rows.map(r=>"ep === "+JSON.stringify(r.ep)+" ? "+JSON.stringify(r[key])+" : ").join("")+fallback);
  bindingTable("awMember","member","string",'""');
  bindingTable("awStream","stream","boolean","false");
  bindingTable("awArity","arity","number","0");
  bindingTable("awSignal","signal","boolean","false");
  assert.equal(compact(call(decl(gateway,"resolveSrcDescriptor"),"remoteMethods(original).find").arguments[0]),
    "candidate=>(candidate.exportName??candidate.method)===method");
  assert.ok(compact(decl(gateway,"srcDescriptor")).includes("...(marker.method===method?{}:{implementation:marker.method})"));
  assert.ok(compact(decl(proto,"mark")).includes("methods:Object.freeze([...(descriptor?.methods??[]),marker])"));
  const state=method("getState").body.statements;
  assert.equal(state.length,4);
  assert.equal(compact(state[0]),"constrecord=awaitthis.ctx.credentials.readRecord(KEY)");
  assert.equal(compact(state[1].thenStatement),"{thrownewPlatformAuthError('storage')}");
  fn("awBadRecord","present: boolean, kind: string, valid: boolean","boolean",
    lower(state[1].expression,{"record !== undefined":"present","record.kind":"kind","grant.safeParse(record.payload).success":"valid"}));
  assert.equal(compact(state[2]),"constattempt=this.attempt?.view??null");
  const view=state[3].expression;
  assert.deepEqual(view.properties.map(p=>p.name.text),["status","attempt","links"]);
  fn("awStatus","missing: boolean","string",lower(field(view,"status"),{"record === undefined":"missing"}));
  fn("awHide","missing: boolean, phase: string","boolean",
    lower(field(view,"attempt").condition,{"record === undefined":"missing","attempt?.phase":"phase"}));
  assert.equal(compact(field(view,"attempt").whenFalse),"attempt");
  assert.equal(compact(field(view,"attempt").whenTrue),"null");
  const links=field(view,"links").properties;
  assert.deepEqual(links.map(p=>p.name.text),["usageUrl","topUpUrl"]);
  for(const p of links){
    const url=p.initializer.expression;
    assert.equal(compact(p.initializer.name),"href");assert.equal(url.expression.getText(),"URL");
    assert.equal(url.arguments[1].getText(),"this.origin");
    fn("aw"+p.name.text,"","string",url.arguments[0].getText());
  }
  const init=decl(method("startSignIn"),"attempt").initializer;
  assert.equal(compact(field(init,"view")),"{id:randomUUID()asSignInAttemptId,phase:'initializing'}");
  const update=method("update").body.statements;
  assert.deepEqual(update.map(compact),["const{authorizeUrl:_url,...rest}=attempt.view",
    "attempt.view={...rest,...value}","this.changed('snapshot')"]);
  const deltas=[];
  function collect(n){
    if(ts.isCallExpression(n)&&n.expression.getText()==="this.update"){
      assert.equal(n.arguments[0].getText(),"attempt");
      deltas.push(n.arguments[1].properties.map(p=>p.name.text).join(","));
    }
    ts.forEachChild(n,collect);
  }
  collect(cls);
  assert.deepEqual(deltas,["phase","phase,errorCode","phase,authorizeUrl,expiresAt","phase","phase"]);
  const wrapper=call(method("watchState"),"this.observeUpdates");
  assert.equal(compact(wrapper.arguments[0]),"signal");
  fn("awIdentity","","boolean",wrapper.arguments[1].getText());
  const observe=method("observeUpdates"), changed=decl(observe,"changed").initializer.body.statements;
  const drop=changed[0], assign=changed[1];
  assert.equal(compact(drop.thenStatement),"return");
  assert.equal(compact(assign.thenStatement.statements[0].expression.left),"pending");
  const replacements={"kind === 'credentials-changed'":"kind === 'credentials-changed'","pending === undefined":'pending === ""'};
  const tag=assign.thenStatement.statements[0].expression.right.getText();
  fn("awPending","kind: string, includeIdentityChanges: boolean, pending: string","string",
    "("+drop.expression.getText()+") ? pending : ("+lower(assign.expression,replacements)+") ? ("+tag+") : pending");
  fn("awInitial","","string",decl(observe,"pending").initializer.getText());
  const loop=only(observe,ts.isWhileStatement);
  fn("awOpen","closed: boolean, aborted: boolean","boolean",lower(loop.expression,{"this.closed":"closed","signal.aborted":"aborted"}));
  const block=loop.statement.statements[0].thenStatement.statements;
  assert.deepEqual(block.slice(0,4).map(compact),["consttype=pending","pending=undefined","constlifetime=this.detailsLifetime","conststate=awaitthis.getState()"]);
  assert.equal(compact(block[4].thenStatement),"continue");
  fn("awDiscard","changed: boolean, aborted: boolean, closed: boolean","boolean",lower(block[4].expression,{
    "lifetime !== this.detailsLifetime":"changed","signal.aborted":"aborted","this.closed":"closed"}));
  assert.equal(compact(block[5]),"yield{type,state}");
  assert.equal(compact(decl(observe,"wake").name),"wake");
  write(lines.join("\n")+"\n");
};
