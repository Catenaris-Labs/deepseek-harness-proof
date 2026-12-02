// Bind the Web submission, typed agent lookup, registry identity checks and
// command body to the preset mutation used in the Lean model.
const assert=require("node:assert/strict");
module.exports=function extract({ts,dsh,decl,only,call,field,write,writeData}){
  const ui=dsh("client/ui-commands/src/client/service.ts");
  const submit=call(ui,"this.ctx.remote.commands.execute");
  assert.deepEqual(submit.arguments.map(n=>n.getText()),["session.sessionId","line","attachments"]);
  const agents=dsh("core/agent/src/index.ts");
  const lookup=call(agents,"typeCtx.typert.lookups.register").arguments[1];
  assert.equal(field(lookup,"wire").text,"agentId");
  assert.equal(field(lookup,"resource").text,"session");
  assert.equal(field(lookup,"resolve").getText(),"sessionId => this.get(sessionId)");
  const enter=decl(agents,"enter");
  assert.equal(decl(enter,"id").initializer.getText(),"agent.id");
  assert.equal(enter.body.statements[1].expression.getText(),"id !== agent.session.id");
  assert.ok(ts.isThrowStatement(enter.body.statements[1].thenStatement.statements[0]));
  const commands=dsh("interaction/commands/src/index.ts");
  const execute=decl(commands,"execute"), parse=decl(commands,"parseCommand");
  assert.equal(decl(parse,"match").initializer.expression.expression.getText(),String.raw`/^\/([a-z][a-z0-9_-]*)(?=$|[\t\n\r ])/u`);
  assert.equal(call(parse,"line.slice").arguments[0].getText(),"match[0].length");
  assert.equal(decl(execute,"command").initializer.getText(),"this.view(agent).get(parsed.name)");
  assert.equal(decl(execute,"invocation").initializer.getText(),"Object.freeze({ commandId, agent, rawInput: parsed.rawInput, attachments, signal })");
  const begin=only(execute,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.appendLifecycle"&&n.arguments[1].text==="command/run");
  assert.equal(begin.arguments[0].getText(),"agent.session");
  assert.equal(field(begin.arguments[2],"source").getText(),"{ kind: 'user' }");
  assert.ok(begin.end<=call(execute,"command.definition.handler").getStart());
  const preset=dsh("interaction/permission-presets/src/index.ts");
  const def=call(preset,"commandCtx.commands.register").arguments[0], handler=field(def,"handler");
  assert.equal(field(def,"name").text,"permission");
  assert.equal(field(def,"input").getText(),"{ hint: '<preset>' }");
  assert.equal(decl(handler,"name").initializer.getText(),"rawInput.trim()");
  assert.deepEqual(handler.body.statements.filter(ts.isIfStatement).map(n=>n.expression.getText()),["name === ''","!this.names.includes(name)"]);
  assert.equal(call(handler,"this.apply").arguments.map(a=>a.getText()).join("|"),"agent.session|name|(policy) => { this.ctx.approval.setPolicy(agent, policy) }");
  const setter=decl(dsh("interaction/user-approval/src/index.ts"),"setPolicy");
  assert.equal(decl(setter,"previous").initializer.getText(),"this.effectivePolicy(agent.session)");
  assert.equal(setter.body.statements[1].expression.getText(),"previous === policy");
  assert.ok(call(setter,"setApprovalPolicy").end<=call(setter,"agent.inject").getStart());
  // Erase result formatting and retain the actual two early returns before apply.
  const stmts=handler.body.statements;
  assert.equal(stmts.length,5);
  const guardCode=stmts.slice(1,3).map(st=>{
    assert.ok(ts.isIfStatement(st)&&st.thenStatement.statements.length===1);
    const ret=st.thenStatement.statements[0];
    assert.ok(ts.isReturnStatement(ret));
    const outcome=field(ret.expression,"kind").text;
    assert.ok(["success","error"].includes(outcome));
    return "if ("+st.expression.getText().replace("this.names","names")+") return "+JSON.stringify(outcome)+";";
  });
  assert.equal(stmts[3].expression.expression.getText(),"this.apply");
  const defFields=def.properties.map(p=>p.name.text);
  assert.ok(!defFields.includes("recordInput"));
  assert.equal(call(enter,"this.store.set").arguments.map(v=>v.getText()).join(","),"id,entry");
  assert.equal(enter.body.statements.find(st=>ts.isIfStatement(st)&&st.expression.getText()==="this.store.has(id)").thenStatement.kind,ts.SyntaxKind.ThrowStatement);
  const get=only(agents,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="get"&&n.body.getText().includes("this.store.get(id)?.agent"));
  assert.equal(get.body.statements[0].expression.getText(),"this.store.get(id)?.agent");

  // Lower the entire command/run data object at the stock registration, for
  // which recordInput is undefined. Fail closed on an unfamiliar expression.
  function json(node){
    const vars={commandId:"id","parsed.name":"name","parsed.rawInput":"tail"};
    if(Object.hasOwn(vars,node.getText()))return "(toJson "+vars[node.getText()]+")";
    if(ts.isStringLiteral(node))return "(toJson "+JSON.stringify(node.text)+")";
    assert.ok(ts.isObjectLiteralExpression(node),"unhandled journal value "+node.getText());
    const fields=node.properties.flatMap(p=>{
      if(ts.isSpreadAssignment(p)){
        const cond=p.expression;
        assert.ok(ts.isConditionalExpression(cond)&&cond.condition.getText()==="command.definition.recordInput === false");
        assert.equal(cond.whenTrue.getText(),"{}");
        assert.ok(ts.isObjectLiteralExpression(cond.whenFalse));
        return cond.whenFalse.properties.map(k=>[k.name.text,k.initializer??k.name]);
      }
      assert.ok(ts.isPropertyAssignment(p)||ts.isShorthandPropertyAssignment(p));
      return [[p.name.text,p.initializer??p.name]];
    });
    return "(Json.mkObj ["+fields.map(([key,val])=>"("+JSON.stringify(key)+","+json(val)+")").join(",")+"])";
  }
  writeData("import Lean.Data.Json\nnamespace HarnessSecurity.WebPermissionData\nopen Lean\n"+
    "def start (id name tail : String) : Json := "+json(begin.arguments[2])+"\nend HarnessSecurity.WebPermissionData\n");
  const out=['function permissionCommandName(): string { return '+JSON.stringify(field(def,"name").text)+'; }',
    'function commandSwitchesApproval(previous: string, policy: string): boolean { return !('+setter.body.statements[1].expression.getText()+'); }'];
  out.push("function permissionCommandRoute(name: string, names: string[]): string {",
    ...guardCode,"return 'apply';","}");
  write(out.join("\n")+"\n");
};
