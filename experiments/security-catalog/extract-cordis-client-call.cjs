// Compose the actual formal/actual arguments of the three Client callbacks.
// The reusable object-literal emitter supplies the payload and RPC envelope.
const assert = require("node:assert/strict");
const objectLiteral = require("./object-literal.cjs");
module.exports = function extract({ts,dsh,decl,only,call,field,lower,write,layout}) {
  const base = "extensions/cordis-client-runner/src/client/";
  const mount = decl(dsh(base+"runtime.ts"),"mount");
  const evaluate = decl(dsh(base+"evaluator.ts"),"evaluateClientHalf");
  const facade = field(decl(evaluate,"host").initializer,"call");
  assert.deepEqual(facade.parameters.map(p=>p.name.text),["method","args"]);
  assert.equal(facade.parameters[1].initializer.kind,ts.SyntaxKind.NullKeyword);
  assert.equal(call(evaluate,"closure").arguments[3].getText(),"host");
  assert.equal(decl(evaluate,"parameters").initializer.elements[3].text,"host");
  const env = call(mount,"evaluateClientHalf").arguments;
  assert.equal(env[0].getText(),"half.pluginId");
  assert.equal(env[1].getText(),"half.code");
  const forward = field(env[2],"invoke");
  const runner = only(dsh(base+"index.ts"),n=>ts.isNewExpression(n)&&n.expression.getText()==="DynamicCordisPackageRunner");
  const bridge = field(runner.arguments[0],"invoke");
  const values = (fn,callee,bindings) => call(fn,callee).arguments.map(arg=>{
    const expr=ts.isAsExpression(arg)?arg.expression:arg;
    assert.ok(bindings.has(expr.getText()),expr.getText());
    return bindings.get(expr.getText());
  });
  const bind = (fn,args) => {
    assert.equal(fn.parameters.length,args.length);
    return new Map(fn.parameters.map((p,i)=>[p.name.text,args[i]]));
  };
  const local = values(facade,"env.invoke",bind(facade,["verb","payload"]));
  const captured = bind(forward,local);
  captured.set("half.pluginId","plugin"); captured.set("half.pluginRunId","runId");
  const rpcArgs = values(bridge,"ctx.remote.dynamicCordisRunner.invoke",bind(bridge,values(forward,"this.env.invoke",captured)));
  const compact = n=>n.getText().replace(/\s+/gu,"");
  const ui = dsh("api/gateway/src/client/index.ts");
  const prepare = decl(ui,"prepareInvocation");
  const iteration = call(prepare,"descriptor.parameters.forEach").arguments[0];
  assert.deepEqual(iteration.body.statements.map(compact),["if(parameterIndex===projection?.parameterIndex)return",
    "constvalue=values[valueIndex]","if(value!==undefined)args[parameter.wire]=value","valueIndex+=1"]);
  assert.equal(compact(decl(prepare,"valueIndex").initializer),"0");
  const invoke = decl(ui,"invoke"), send = call(invoke,"connection.rpc.call");
  assert.deepEqual(send.arguments.map(compact),["'/api'","endpoint","{args:prepared.args}","prepared.signal"]);
  assert.equal(compact(decl(invoke,"endpoint").initializer),"endpointOf(descriptor)");
  const rpc=decl(dsh("client/connection/src/client/rpc.ts"),"createWebConnectionRpc");
  assert.equal(compact(decl(rpc,"route").initializer),'`${channel}/${endpoint}`.slice(1)');
  const transport = call(rpc,"send").arguments;
  assert.equal(compact(transport[0]),"route");
  const init = transport[1];
  const headers = field(init,"headers").properties;
  assert.deepEqual(headers.map(p=>p.name.text),["content-type"]);
  assert.equal(compact(field(init,"body")),"JSON.stringify(message)");
  layout(["import Lean.Data.Json","namespace HarnessSecurity.ClientCallLayout",
    "def positional {α : Type} (plugin runId verb payload : α) := ["+rpcArgs.join(",")+"]",
    "def channel := "+JSON.stringify(send.arguments[0].text),
    "def verb := "+JSON.stringify(field(init,"method").text),
    "def media := "+JSON.stringify(headers[0].initializer.text),
    objectLiteral(ts,"payloadOf",send.arguments[2],new Map([["prepared.args","fields"]])),
    objectLiteral(ts,"message",decl(rpc,"message").initializer,new Map([["rpcId","id"],["endpoint","action"],["payload","body"]])),
    "end HarnessSecurity.ClientCallLayout",""].join("\n"));
  const runtime=dsh(base+"runtime.ts");
  const load=decl(runtime,"load"),retract=decl(runtime,"retract");
  assert.equal(compact(call(load,"this.mount")),"this.mount(half)");
  for(const node of [load,retract]) assert.equal(compact(decl(node,"current").initializer),"this.live.get("+ (node===load?"half.pluginId":"pluginId") +")");
  const reuse=only(load,n=>ts.isIfStatement(n)&&n.expression.getText().includes("current.pkg.pluginRunId"));
  assert.equal(compact(reuse.thenStatement),"returnsettled(current)");
  const skip=only(retract,ts.isIfStatement);
  assert.equal(compact(skip.thenStatement),"return");
  const statements = block => block.statements.map(compact);
  const queued = node => call(node,"this.enqueue").arguments;
  assert.equal(compact(queued(load)[0]),"half.pluginId");
  assert.equal(compact(queued(retract)[0]),"pluginId");
  const loadSteps = queued(load)[1].body.statements;
  assert.equal(loadSteps.length,5);
  assert.equal(compact(loadSteps[1].expression),"current!==undefined");
  assert.deepEqual([...loadSteps[1].thenStatement.statements],[reuse,call(load,"this.teardown").parent.parent]);
  assert.equal(compact(loadSteps[1].thenStatement.statements[1]),"awaitthis.teardown(current.pkg.pluginId,current.entryId,current.styles)");
  assert.deepEqual(loadSteps.slice(2).map(compact),["constresult=awaitthis.mount(half)","this.notify()","returnresult"]);
  const retractSteps = queued(retract)[1].body.statements;
  assert.equal(retractSteps.length,4);
  assert.equal(retractSteps[1],skip);
  assert.deepEqual(retractSteps.slice(2).map(compact),["awaitthis.teardown(pluginId,current.entryId,current.styles)","this.notify()"]);
  assert.equal(compact(decl(runtime,"teardown").body.statements[0]),"this.live.delete(id)");
  assert.deepEqual(statements(mount.body).slice(-3),["this.live.set(half.pluginId,record)","this.failures.delete(half.pluginId)","returnsettled(record)"]);
  const pkg = decl(mount,"pkg").initializer;
  assert.equal(compact(field(pkg,"pluginId")),"half.pluginId");
  assert.equal(compact(field(pkg,"pluginRunId")),"half.pluginRunId");
  const good=lower(reuse.expression,{"current.pkg.pluginRunId":"active","half.pluginRunId":"requested"});
  const stale=lower(skip.expression,{"current === undefined":"!present","current.pkg.pluginRunId":"active","pluginRunId":"requested"});
  write("function cbReuse(active:string, requested:string):boolean { return "+good+"; }\n"+
    "function cbSkipRetract(present:boolean, active:string, requested:string):boolean { return "+stale+"; }\n");
};
