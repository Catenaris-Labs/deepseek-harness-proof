// Extract the four registered stock definitions and their host recipients.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
module.exports = function extract(compiler,root,out) {
  const {ts,decl,only,parse} = require("../lemmascript-catalog/source.cjs")(compiler);
  const pins = require("./sources.json");
  function source(rel) {
    const bytes=fs.readFileSync(path.join(root,"packages",rel));
    assert.equal(createHash("sha256").update(bytes).digest("hex"),pins["dsh:packages/"+rel],rel);
    return parse(bytes.toString());
  }
  const tool=source("schedule/tool-schedule/src/index.ts");
  const store=source("schedule/schedule/src/index.ts");
  const depth=source("subagent/subagent/src/depth.ts");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const call=(n,name)=>only(n,x=>ts.isCallExpression(x)&&x.expression.getText()===name);
  const depthFn=decl(depth,"delegationDepthOf").body.statements;
  assert.equal(compact(depthFn[0]),"construntime=agent.options.subagentDepth");
  assert.equal(compact(depthFn[1].expression),"runtime!==undefined&&(!Number.isSafeInteger(runtime)||runtime<0||Object.is(runtime,-0))");
  assert.equal(compact(depthFn[2]),"returnMath.max(agent.session.header.delegationDepth??0,runtime??0)");
  const caller=decl(tool,"runForCaller").body.statements;
  assert.equal(compact(caller[0]),"constagent=exec.agent");
  assert.equal(compact(caller[1].expression),"agent===undefined");
  assert.equal(compact(caller[2].expression),"delegationDepthOf(agent)>0");
  assert.equal(compact(caller[3].tryBlock),"{returnawaitoperation(agent)}");
  const regs=decl(tool,"registerScheduleTools").body.statements.filter(x=>ts.isExpressionStatement(x)&&
    ts.isCallExpression(x.expression)&&x.expression.expression.getText()==="ctx.tools.register");
  const ops=regs.map(r=>{
    const obj=call(r,"defineTool").arguments[0];
    const name=obj.properties.find(x=>x.name.getText()==="name").initializer.text;
    const execute=obj.properties.find(x=>x.name.getText()==="execute");
    const wrap=call(execute,"runForCaller");
    assert.equal(execute.body.statements.length,1);
    assert.equal(wrap.arguments[0].getText(),"exec");
    const recipient=only(wrap.arguments[2],x=>ts.isCallExpression(x)&&/^ctx\.schedule\.\w+$/.test(x.expression.getText()));
    const k=recipient.expression.name.text;
    assert.equal(name,"schedule_"+k);
    if(k==="create"||k==="edit")assert.deepEqual(recipient.arguments.slice(1).map(compact),["agent.session.id","exec.signal"]);
    else assert.equal(recipient.arguments.length,1);
    return [k,name];
  });
  assert.deepEqual(ops.map(([k])=>k),["create","list","view","edit"]);
  const edit=only(store,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="edit"&&n.body);
  for(const k of ["tasks.get","tasks.delete","tasks.put"])assert.equal(call(edit,k).arguments[0].getText(),"request.id");
  // Lower the Boolean trees from the two decisions around the actual table
  // call. Leaves denote source comparisons after reading the row or patch.
  function predicate(expr,atoms){
    if(ts.isParenthesizedExpression(expr))return predicate(expr.expression,atoms);
    const atom=atoms[compact(expr)];
    if(atom)return atom;
    const op=ts.isBinaryExpression(expr)&&({"&&":"&&","||":"||"})[expr.operatorToken.getText()];
    assert.ok(op,"unmapped Schedule predicate: "+expr.getText());
    return "("+predicate(expr.left,atoms)+" "+op+" "+predicate(expr.right,atoms)+")";
  }
  const when=k=>only(edit,n=>ts.isIfStatement(n)&&compact(n.expression).includes(k)).expression;
  const conflict=predicate(when("current.updatedAt"),{
    "request.expectedUpdatedAt!==undefined":"provided","request.expectedUpdatedAt!==(current.updatedAt??null)":"differs"
  });
  const targetCheck=predicate(when("request.patch.active===true"),{
    "target!==undefined":"hasTarget","request.patch.timing!==undefined":"hasTiming","request.patch.active===true":"activeTrue"
  });
  fs.writeFileSync(path.join(out,"ScheduleSource.lean"),[
    "namespace HarnessSecurity.ScheduleSource","inductive Operation",
    ...ops.map(([k])=>"  | "+k),"  deriving DecidableEq, Repr, BEq","def toolName : Operation → String",
    ...ops.map(([k,n])=>"  | ."+k+" => "+JSON.stringify(n)),
    "def conflict (provided differs : Bool) := "+conflict,
    "def requiresTarget (hasTarget hasTiming activeTrue : Bool) := "+targetCheck,
    "end HarnessSecurity.ScheduleSource"
  ].join("\n")+"\n");
};
