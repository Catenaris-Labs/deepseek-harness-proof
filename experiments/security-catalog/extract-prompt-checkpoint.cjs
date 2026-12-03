const assert = require("node:assert/strict");
module.exports = function ({ts,dsh,only,call,lower,write}) {
  const agent = dsh("core/agent-loop/src/agent.ts");
  const inbox = dsh("core/agent-loop/src/inbox.ts");
  const session = dsh("core/session/src/index.ts");
  const storage = dsh("session/session-persistence-jsonl/src/storage.ts");
  const method = (tree,name) => only(tree,n=>ts.isMethodDeclaration(n) && n.name.getText()===name && n.body);
  const compact = n=>n.getText().replace(/\s+/g,"");
  function args(node) {return node.arguments.map(n=>n.getText());}
  const message = dsh("llm/llm/src/message.ts");
  const make = only(message,n=>ts.isFunctionDeclaration(n) && n.name?.text==="createUserMessage");
  assert.equal(compact(call(make,"createMessage").arguments[0]),"{...input,role:'user',}");
  const send = method(agent,"send");
  const [classify, select, insert, wake] = send.body.statements;
  const init = stmt => stmt.declarationList.declarations[0].initializer;
  assert.equal(compact(insert),"this.inbox.splice(resolvedTarget,Infinity,0,[message])");
  assert.equal(compact(wake),"if(wakeup)this.wakeDriver(wakingAfterAbort)");
  const target = name => {
    const [message,lane,waking] = args(call(method(agent,name),"this.send"));
    assert.equal(message,"input");assert.equal(waking,"true");return lane;
  };
  assert.equal(compact(method(inbox,"splice").body),"{returnthis.mutate(target,start,deleteCount,inserted,true)}");
  const mutate = method(inbox,"mutate");
  const publish = call(mutate,"this.session.append");
  const unique = call(mutate,"ids.has");
  assert.equal(compact(unique.parent.thenStatement).startsWith("thrownewError("),true);
  assert.ok(unique.end < publish.getStart());
  assert.deepEqual(args(publish),["'agent/inbox/spliced'","splice"]);
  assert.equal(compact(call(mutate,"inbox.toSpliced")),"inbox.toSpliced(actualStart,actualDeleteCount,...inserted)");
  const commit = method(session,"commit");
  assert.ok(call(commit,"this.log.push").end < call(commit,"invokeContainedSessionObservers").getStart());
  const install = method(storage,"install");
  const listener = only(install,n=>ts.isCallExpression(n) && n.arguments[0]?.getText()==="'session/event'");
  assert.equal(compact(call(listener,"writers.get(session.id)?.enqueueLive").arguments[0]),"event");
  write([
    "function pcAborted(wake: boolean, phase: string, aborted: boolean): boolean { return "+
      lower(init(classify),{"wakeup":"wake","this.phase.kind":"phase","this.phase.abort.signal.aborted":"aborted"})+"; }",
    "function pcTarget(after: boolean, target: string): string { return "+
      lower(init(select),{"wakingAfterAbort":"after"})+"; }",
    "function pcRequested(steer: boolean): string { return steer ? "+target("steer")+" : "+target("followup")+"; }",
    "function pcSpliceTag(): string { return "+args(publish)[0]+"; }"
  ].join("\n")+"\n");
};
