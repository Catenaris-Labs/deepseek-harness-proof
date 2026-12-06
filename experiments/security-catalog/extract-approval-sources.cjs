module.exports = function extract({ts, dshRoot, dsh, source, decl, only}) {
  const assert = require("node:assert/strict");
  const inventory = require("./approval-subscription-sites.cjs")(ts,dshRoot);
  console.log("Approval subscription inventory:",inventory.files,"source files,",inventory.calls,
    "named calls,",inventory.indirect,"nonliteral first arguments,",inventory.plain.length,"ordinary literal keys");
  // Resolve the ordinary Node once helper by its import and argument
  // position. For finite loop-driven reporters check the actual iterable.
  for (const [file,expected] of [["fs/fs-local/src/index.ts","ready"],["boot/plugin-manager/src/operations.ts","exit"]]) {
    const tree=dsh(file);
    const imp=only(tree,n=>ts.isImportDeclaration(n) && n.moduleSpecifier.text === "node:events" &&
      n.importClause?.namedBindings?.elements?.some(e=>e.name.text === "once" && !e.propertyName));
    assert.ok(imp);
    const invoke=only(tree,n=>ts.isCallExpression(n) && ts.isIdentifier(n.expression) && n.expression.text === "once");
    assert.equal(invoke.arguments[1].text,expected);
  }
  for(const [file,member,expected] of [
    ["skill/skill-filesystem/src/index.ts","watcher.on",["add","addDir","change","unlink","unlinkDir"]],
    ["ssh/ssh/src/helper-entry.ts","process.once",["SIGTERM","SIGHUP","SIGINT"]],
    ["ssh/subprocess-ssh/src/index.ts","stream.once",["end","close","error"]],
  ]) {
    const invoke=only(dsh(file),n=>ts.isCallExpression(n) && n.expression.getText() === member &&
      ts.isIdentifier(n.arguments[0]));
    let loop=invoke.parent;
    while(loop && !ts.isForOfStatement(loop)) loop=loop.parent;
    assert.ok(loop);
    assert.equal(loop.initializer.declarations[0].name.text,invoke.arguments[0].text);
    const iterable=ts.isAsExpression(loop.expression)?loop.expression.expression:loop.expression;
    assert.deepEqual(iterable.elements.map(e=>e.text),expected);
  }
  const processAdapter=dsh("subagent/subagent-claude-code/src/process.ts");
  only(processAdapter,n=>ts.isImportDeclaration(n) && n.moduleSpecifier.text === "node:events" &&
    n.importClause.namedBindings.elements.some(e=>e.name.text === "EventEmitter" && !e.propertyName));
  const events=only(processAdapter,n=>ts.isPropertyDeclaration(n) && n.name.getText() === "events");
  assert.equal(events.initializer.getText(),"new EventEmitter()");
  for (const [file,cls,field] of [["events","EventEmitter","registry"],["http","FakeServer","listeners"]]) {
    const implementation=dsh("experimental/webworker-runtime/src/node/builtin_modules/implemented/"+file+".ts");
    const owner=only(implementation,n=>ts.isClassDeclaration(n) && n.name?.text === cls);
    const method=only(owner,n=>ts.isMethodDeclaration(n) && n.name.getText() === "on");
    only(method,n=>ts.isCallExpression(n) && n.expression.getText() === "this."+field+".set");
  }
  const client = dsh("api/gateway/src/client/remote-events.ts");
  const prefix = only(client,n=>ts.isPropertyDeclaration(n) && n.name.getText() === "eventPrefix").initializer;
  assert.ok(ts.isTemplateExpression(prefix));
  assert.deepEqual(prefix.templateSpans.map(s=>s.expression.getText()),["randomUUID()"]);
  const template = decl(client,"eventKey").body.statements[0].expression;
  assert.deepEqual(template.templateSpans.map(s=>[s.expression.getText(),s.literal.text]),[["this.eventPrefix",""],["event",""]]);
  assert.equal(template.head.text,"");
  assert.equal(decl(client,"privateEvents").body.statements[0].getText(),"return ctx.events");
  const subscription = decl(client,"subscribe");
  const bind = only(subscription,n=>ts.isCallExpression(n) && n.expression.getText()==="privateEvents(callerCtx).on");
  assert.equal(bind.arguments[0].getText(),"this.eventKey(event)");
  const entry = decl(dsh("api/gateway/src/client/index.ts"),"$on").body.statements;
  assert.equal(entry.at(-1).getText(),"return this.events.subscribe(this.ctx, event, listener)");
  const dispatch=decl(client,"dispatchWaterfall");
  const keyRead=only(dispatch,n=>ts.isCallExpression(n)&&n.expression.getText()==="privateEvents(target).waterfall");
  assert.equal(keyRead.arguments[0].getText(),"target");
  assert.equal(keyRead.arguments[1].getText(),"this.eventKey(frame.event)");
  const forward = decl(dsh("api/remotes/src/index.ts"),"remoteEventSource");
  const map = only(forward,n=>ts.isCallExpression(n) && n.expression.getText()==="API_REMOTE_FORWARDED_EVENTS.map");
  const compact = n=>n.getText().replace(/\s/g,"");
  const [fields,emit,waterfall] = map.arguments[0].body.statements;
  assert.equal(compact(fields),"const{event,mode}=entry");
  assert.equal(compact(emit.expression),"mode==='emit'");
  for(const arm of [emit.thenStatement,waterfall]) {
    const sub = only(arm,n=>ts.isCallExpression(n) && n.expression.getText()==="ctx.on");
    assert.equal(compact(sub.arguments[0]),"eventasnever");
  }
  const cleanup = only(forward,n=>ts.isForOfStatement(n));
  assert.equal(compact(cleanup),"for(constdisposeofdisposers)dispose()");
  const core = source("dsh:vendor/cordis/src/events.ts");
  const once = only(core,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="once");
  const onceOn = only(once,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.on");
  assert.equal(onceOn.arguments[0].getText(),once.parameters[0].name.getText());
  // The constructor installs a special handler for registrations. Translate its
  // condition only after checking both the diversion and the fall-through.
  const constructor = only(core, ts.isConstructorDeclaration);
  const install = only(constructor,n => ts.isCallExpression(n) && n.expression.getText() === "this.on" &&
    n.arguments[0]?.text === "internal/listener");
  assert.equal(install.arguments.length,2);
  const handler = install.arguments[1];
  assert.ok(ts.isFunctionExpression(handler));
  assert.deepEqual(handler.parameters.map(p=>p.name.getText()),["this","name","listener","options"]);
  assert.equal(handler.body.statements.length,1);
  const branch = handler.body.statements[0];
  assert.ok(ts.isIfStatement(branch) && !branch.elseStatement);
  const guard = branch.expression;
  assert.ok(ts.isBinaryExpression(guard) && guard.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken);
  const nameTest = guard.left;
  assert.ok(ts.isBinaryExpression(nameTest) && nameTest.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken &&
    nameTest.left.getText() === "name" && ts.isStringLiteral(nameTest.right));
  assert.equal(compact(guard.right),"!options.global");
  assert.deepEqual(branch.thenStatement.statements.map(compact),[
    "consthooks=this.fiber._hooks['internal/update']??=newDisposableList()",
    "constmethod=options.prepend?'unshift':'push'",
    "returnthis.fiber.effect(()=>hooks[method](listener),'ctx.on(\"internal/update\")')",
  ]);
  const bail = decl(core,"bail");
  assert.deepEqual(bail.body.statements.map(compact),[
    "const[thisArg,callbacks]=this._resolve('bail',args)",
    "for(constcallbackofcallbacks){constresult=Reflect.apply(callback,thisArg,args)if(isBailed(result))returnresult}",
  ]);
  assert.equal(compact(decl(core,"isBailed").body.statements[0]),"returnvalue!==null&&value!==false&&value!==undefined");
  const on = decl(core,"on");
  assert.deepEqual(on.body.statements.slice(-4).map(compact),[
    "constresult=this.bail(this.ctx,'internal/listener',name,listener,options)",
    "if(result)returnresult",
    "constlabel=`ctx.on(${typeofname==='string'?JSON.stringify(name):name.toString()})`",
    "returnthis.register(label,name,listener,options)",
  ]);
  const resolve = decl(core,"_resolve");
  const cbs = decl(resolve,"callbacks").initializer;
  assert.equal(compact(cbs),"(this._hooks[name]||[]).filter(hook=>hook.global||!filter||filter.call(thisArg,hook.ctx)).map(hook=>hook.callback)");
  const waterfallMethod = decl(core,"waterfall");
  const dispatchBody = decl(waterfallMethod,"dispatch").initializer.body;
  assert.equal(compact(dispatchBody.statements[0]),"constcallback=callbacks.shift()");
  assert.equal(compact(waterfallMethod.body.statements[0]),"const[thisArg,callbacks]=this._resolve('waterfall',args)");
  const remotes = dsh("api/remotes/src/index.ts");
  const queue = only(remotes,n=>ts.isClassDeclaration(n) && n.name?.text==="RemoteEventQueue");
  const push = decl(queue,"push").body.statements;
  assert.equal(compact(push[0].expression),"this.done");
  assert.deepEqual(push.map(compact),["if(this.done)returnfalse","this.buffer.pushBack(frame)","this.waiter?.()","returntrue"]);
  const end = decl(queue,"end").body.statements;
  assert.equal(compact(end[1]),"this.done=true");
  assert.equal(compact(end[2]),"while(this.buffer.size>0){constdispatch=this.buffer.popFront()asTypertRemoteEventDispatchif('context'indispatch)dispatch.reject(reason)}");
  const gateway = dsh("api/gateway/src/index.ts");
  const remove = decl(gateway,"registerRemoteEvents").body.statements.at(-1).expression.body;
  assert.equal(compact(remove.statements[0].expression),"this.remoteEvents===registration");
  assert.deepEqual(remove.statements[0].thenStatement.statements.slice(-2).map(compact),
    ["registration.lifetime.abort(error)","this.closeRemoteEvents(error)"]);
  const iterate = decl(queue,"iterate");
  assert.equal(compact(decl(iterate,"abort").initializer.body),"{this.end(remoteEventSourceEndReason(signal))}");
  const hook = only(iterate,n=>ts.isCallExpression(n) && n.expression.getText()==="signal.addEventListener");
  assert.equal(compact(hook),"signal.addEventListener('abort',abort,{once:true})");
  const cleanupBlock = only(iterate,ts.isTryStatement).finallyBlock;
  assert.deepEqual(cleanupBlock.statements.map(compact),["signal.removeEventListener('abort',abort)",
    "this.end(remoteEventSourceEndReason(signal))","cleanup()"]);
  const consume = decl(gateway,"consumeRemoteEvents");
  const delivery = only(consume,ts.isForOfStatement);
  assert.ok(delivery.awaitModifier);
  assert.deepEqual(delivery.statement.statements.map(compact),[
    "if(signal.aborted){if('context'indispatch)dispatch.reject(signal.reason)return}",
    "if('context'indispatch)this.startRemoteEvent(dispatch)elsethis.broadcastRemoteEvent(dispatch)",
  ]);
  const close = decl(gateway,"closeRemoteEvents").body.statements[0];
  assert.equal(compact(close),"for(constpendingof[...this.pendingRemoteEvents.values()]){this.cancelRemoteEvent(pending,reason)}");
  const cancel = decl(gateway,"cancelRemoteEvent").body.statements;
  assert.deepEqual(cancel.map(compact),["if(this.pendingRemoteEvents.get(pending.id)!==pending)return",
    "this.finishRemoteEvent(pending)","pending.source.reject(reason)"]);
  const q = JSON.stringify;
  return "function flightAccepts(done: boolean): boolean { if (done) return "+push[0].thenStatement.expression.getText()+
    "; return "+push.at(-1).expression.getText()+"; }\n"+
    "function stockDiverts(name: string, globalHook: boolean): boolean { return name === "+
    q(nameTest.right.text)+" && !globalHook; }\n"+
    "function subscriptionPrivateKey(draw: string, event: string): string { return "+
    q(prefix.head.text)+" + draw + "+q(prefix.templateSpans[0].literal.text)+" + event; }\n"+
    "function subscriptionLiteralNames(): string[] { return "+q(inventory.plain)+"; }\n";
};
