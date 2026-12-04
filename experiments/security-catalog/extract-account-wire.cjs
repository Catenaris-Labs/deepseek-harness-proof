const assert=require("node:assert/strict");

module.exports=function({ts,dsh,decl,only,call,field,lower,write,layout}){
  const acct=dsh("account/deepseek-account/src/index.ts"),host=dsh("api/gateway/src/index.ts");
  const mux=dsh("api/gateway/src/stream-server.ts"),client=dsh("api/gateway/src/client/index.ts");
  const cls=(f,name)=>only(f,n=>ts.isClassDeclaration(n)&&n.name?.text===name);
  const compact=n=>n.getText().replace(/\s+/g,"");
  const state=decl(acct,"getState").body.statements.at(-1).expression;
  const attempt=decl(decl(acct,"startSignIn"),"attempt").initializer;
  const loop=only(decl(acct,"observeUpdates"),ts.isYieldExpression).expression;
  const pump=decl(cls(mux,"RemoteStreamMuxConnection"),"pump");
  const item=only(pump,n=>ts.isObjectLiteralExpression(n)&&n.properties.length===3&&n.properties[2].getText()==="value"&&n.properties[0].initializer?.text==="item");
  const end=only(pump,n=>ts.isObjectLiteralExpression(n)&&n.properties[0]?.initializer?.text==="end");
  const error=call(decl(cls(mux,"RemoteStreamMuxConnection"),"sendFailure"),"this.send").arguments[0];
  const failure=decl(host,"rpcFailure").body.statements.at(-1).expression;
  const encode=decl(cls(mux,"RemoteStreamMuxConnection"),"send");
  assert.equal(call(encode,"JSON.stringify").arguments[0].getText(),"message");
  assert.equal(call(encode,"this.socket.send").arguments[0].getText(),"text");
  const loopSource=only(pump,n=>ts.isForOfStatement(n)&&n.awaitModifier);
  assert.equal(compact(loopSource.expression),"source");
  assert.equal(compact(loopSource.initializer),"constvalue");
  assert.equal(compact(call(loopSource,"this.send").arguments[0]),compact(item));
  const open=decl(host,"openStream");
  assert.deepEqual(call(open,"Reflect.apply").arguments.map(compact),["prepared.method","prepared.receiver","prepared.args"]);
  const clientStream=decl(client,"invokeStream");
  assert.equal(compact(call(clientStream,"this.openRemoteStream").arguments[1]),"{args:prepared.args}");
  const lists=[];
  function keys(name,obj,expected){
    const names=obj.properties.map(p=>p.name.text);assert.deepEqual(names,expected);
    lists.push("def "+name+" : List String := ["+names.map(s=>JSON.stringify(s)).join(",")+"]");
  }
  keys("attemptKeys",field(attempt,"view"),["id","phase"]);
  // Lower the actual ordered key/value pairs. Each nonliteral leaf must be
  // accounted for by the calling stage; an unsupported expression stops extraction.
  function literal(name,root,bindings){
    const used=new Set();
    let hasString=false;
    function emit(n){
      if(ts.isStringLiteral(n)){hasString=true;return "str "+JSON.stringify(n.text);}
      if(ts.isObjectLiteralExpression(n)){
        const pairs=n.properties.map(p=>{
          assert.ok(ts.isShorthandPropertyAssignment(p)||ts.isPropertyAssignment(p),p.getText());
          assert.ok(ts.isIdentifier(p.name)||ts.isStringLiteral(p.name),p.name.getText());
          return "("+JSON.stringify(p.name.text)+","+emit(p.initializer??p.name)+")";
        });
        return "obj ["+pairs.join(",")+"]";
      }
      const key=n.getText(),arg=bindings.get(key);
      assert.ok(arg,"unmodeled leaf in "+name+": "+key);
      used.add(arg);
      return arg;
    }
    const body=emit(root),params=[...bindings.values()];
    assert.equal(used.size,params.length,name+" has an unreferenced input");
    lists.push("def "+name+" {α : Type} ("+ (hasString?"str":"_str")+" : String → α) (obj : List (String × α) → α) "+
      (params.length?"("+params.join(" ")+" : α) ":"")+": α := "+body);
  }
  const bindings=(...xs)=>new Map(xs);
  // AccountWatch lowers these individual RHS computations to awStatus,
  // awHide and the URL leaves. Here they are plugged back into the object AST.
  const links=field(state,"links");
  literal("stateLiteral",state,bindings([field(state,"status").getText(),"status"],
    [field(state,"attempt").getText(),"attempt"],[field(links,"usageUrl").getText(),"usage"],
    [field(links,"topUpUrl").getText(),"topUp"]));
  literal("updateLiteral",loop,bindings(["type","tag"],["state","state"]));
  literal("itemLiteral",item,bindings(["streamId","id"],["value","value"]));
  literal("endLiteral",end,bindings(["streamId","id"]));
  literal("failureLiteral",error,bindings(["streamId","id"],["this.failure(error)","reason"]));
  const rpc=decl(host,"rpcFailure");
  const remoteReturn=only(rpc,n=>ts.isReturnStatement(n)&&n.expression!==failure);
  literal("remoteReason",field(remoteReturn.expression,"error"),bindings(["remote.code","code"],["remote.message","message"],
    ["remote.details","details"]));
  literal("ordinaryReason",field(failure,"error"),bindings([field(field(failure,"error"),"message").getText(),"message"]));
  const updates=[];
  function scan(n){if(ts.isCallExpression(n)&&n.expression.getText()==="this.update")updates.push(n.arguments[1]);ts.forEachChild(n,scan);}
  scan(cls(acct,"DeepSeekAccount"));
  keys("waitingKeys",updates.find(x=>x.properties.some(p=>p.name.text==="authorizeUrl")),["phase","authorizeUrl","expiresAt"]);
  keys("failedKeys",updates.find(x=>x.properties.some(p=>p.name.text==="errorCode")),["phase","errorCode"]);
  assert.equal(compact(call(decl(host,"openWireStream"),"this.openStream").arguments[1]),"control");
  assert.equal(compact(call(decl(host,"openStream"),"cancellableStream").arguments[0]),"source");
  assert.equal(compact(only(decl(host,"cancellableStream"),ts.isYieldExpression).expression),"next.value");
  const iter=decl(cls(client,"ClientStreamHandle"),"iterate");
  assert.equal(compact(only(iter,ts.isYieldExpression).expression),"next.value");
  const stop=only(iter,n=>ts.isIfStatement(n)&&n.expression.getText().includes("next.done"));
  const dead=only(iter,n=>ts.isIfStatement(n)&&n.expression.getText().includes("mountActive"));
  assert.ok(stop.end<=dead.getStart()&&dead.end<=only(iter,ts.isYieldExpression).getStart());
  const fail=field(failure,"error");
  assert.equal(compact(field(fail,"message")),"errorinstanceofError?error.message:String(error)");
  assert.equal(compact(field(fail,"details")),"{}");
  const errClass=cls(dsh("account/deepseek-account/src/protocol.ts"),"PlatformAuthError");
  assert.equal(compact(call(errClass,"super").arguments[0]),"`account:${code}`");
  const code=field(fail,"code").getText();
  write("function cwHandle(disposed: boolean, done: boolean, mounted: boolean): string { return ("+
    lower(stop.expression,{"this.disposed":"disposed","next.done === true":"done"})+
    ') ? "end" : ('+lower(dead.expression,{"mountActive(this.token)":"mounted"})+') ? "withdrawn" : "yield"; }\n'+
    "function cwInternal(): string { return "+code+"; }\n");
  layout("namespace HarnessSecurity.AccountWireLayout\n"+lists.join("\n")+"\nend HarnessSecurity.AccountWireLayout\n");
};
