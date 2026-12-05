// Convert the actual tools/result callback's early returns and mutations to
// an effect sequence. Map keys and token equality are interpreted by Lean.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,parse,only,decl} = require("../lemmascript-catalog/source.cjs")(compiler);
function pinned(name) {
  const p = "packages/subagent/subagent/src/"+name+".ts";
  const src = fs.readFileSync(path.join(dsh,p));
  assert.equal(createHash("sha256").update(src).digest("hex"),require("./sources.json")["dsh:"+p]);
  return parse(src.toString());
}
const source = pinned("structured"), manager = pinned("manager");
const compact = n => n.getText().replace(/\s+/gu,"");
const call = (tree,name) => only(tree,n=>ts.isCallExpression(n) && n.expression.getText()===name);
const result = call(source,"childCtx.on").arguments[1].body;
const predicates = new Map([
  ["exec.name===STRUCTURED_OUTPUT_TOOL","structured"],["entry===undefined","!staged"],
  ["result.isError","failed"],["exec.parent===undefined","!nested"],
  ["captured===undefined","!captured"],["captured===undefined&&pending===undefined","!captured && !pending"],
  ["pending?.parent!==exec.token","!sameParent"]
]);
const mutations = new Map([
  ["staged.delete(exec)","drop"],["captured={value:entry.value}","capture"],
  ["pending={parent:exec.parent,value:entry.value}","pend"],["pending=undefined","clear"]
]);
function lower(nodes,effects) {
  const [node,...tail]=nodes;
  if (!node || ts.isReturnStatement(node)) {
    assert.ok(!node || !node.expression);
    return "return "+JSON.stringify(effects.join("+"))+";";
  }
  if (ts.isBlock(node)) return lower([...node.statements,...tail],effects);
  if (ts.isIfStatement(node)) {
    const test=predicates.get(compact(node.expression));
    assert.ok(test,compact(node.expression));
    return "if ("+test+") { "+lower([node.thenStatement,...tail],effects)+" } else { "+
      lower(node.elseStatement ? [node.elseStatement,...tail] : tail,effects)+" }";
  }
  if (ts.isVariableStatement(node)) {
    assert.ok(["constentry=staged.get(exec)","constentry=pending"].includes(compact(node)));
    return lower(tail,effects);
  }
  assert.ok(ts.isExpressionStatement(node));
  const op=mutations.get(compact(node.expression));
  assert.ok(op,compact(node));
  return lower(tail,[...effects,op]);
}
const accept = only(source,n=>ts.isPropertyAssignment(n) && n.name.getText()==="acceptsInput").initializer.body;
const queues = call(manager,"attachStructuredRuntime").arguments[2].body;
function translate(expr, substitutions) {
  let s=compact(expr);
  for (const [from,to] of substitutions) {
    assert.ok(s.includes(from),from);
    s=s.replace(from,to);
  }
  assert.match(s,/^[a-zA-Z0-9!&|()]+$/);
  return s;
}
const accepts=translate(accept,[["staged.size===0","empty"],["pending===undefined","!pending"],["captured===undefined","!captured"]]);
const ready=translate(queues,[["child.inbox.nextStep.length===0","stepEmpty"],["child.inbox.nextTurn.length===0","turnEmpty"]]);
const execute=only(source,n=>ts.isMethodDeclaration(n) && n.name.getText()==="execute");
const [validation,invalid,busy,stage,conclude]=execute.body.statements;
assert.equal(compact(validation),"constviolations=validateJsonSchemaValue(schema,args)");
assert.equal(compact(invalid.expression),"violations.length>0");
assert.ok(ts.isThrowStatement(invalid.thenStatement));
assert.equal(compact(busy.expression),"!canComplete()");
assert.ok(ts.isThrowStatement(busy.thenStatement.statements[0]));
assert.equal(compact(stage),"staged.set(exec,{value:args})");
assert.equal(compact(conclude),"exec.concludeTurn()");
const activation = pinned("activation");
const publish = decl(activation,"captureLocalResult").body.statements;
const structuredBranch = publish.at(-2);
const [read,capturedBranch,missing] = structuredBranch.thenStatement.statements;
assert.equal(compact(read),"constcaptured=structured.captured()");
assert.equal(compact(capturedBranch.thenStatement.expression),"{output,stopReason,structured:captured.value}");
assert.equal(compact(missing.thenStatement.expression),"{output,stopReason:'error'}");
assert.equal(compact(publish.at(-1).expression),"{output,stopReason}");
const hasAttachment = translate(structuredBranch.expression,[["structured!==undefined","attached"]]);
const hasValue = translate(capturedBranch.expression,[["captured!==undefined","captured"]]);
const localDeliver = decl(manager,"deliver").body.statements;
assert.equal(compact(localDeliver[0].expression),"activation.closing!==undefined");
assert.equal(compact(localDeliver[1]),"constlocal=requireLocalActivation(activation)");
assert.equal(compact(localDeliver[2].expression),"local.structured?.acceptsInput()===false");
assert.equal(compact(localDeliver[3].thenStatement),"local.handle.agent.steer(message)");
assert.equal(compact(localDeliver[3].elseStatement),"local.handle.agent.followup(message)");
const done = compact(missing.expression).replace("stopReason","stop");
fs.writeFileSync(path.join(out,"StructuredCaptureProgram.ts"),[
  "function scResult(structured: boolean, staged: boolean, failed: boolean, nested: boolean, captured: boolean, pending: boolean, sameParent: boolean): string { "+lower([...result.statements],[])+" }",
  "function scFinish(attached: boolean, captured: boolean, stop: string): string { if ("+hasAttachment+
    ") { if ("+hasValue+") { return 'captured'; } if ("+done+") { return 'missing'; } } return 'ordinary'; }",
  "function scAccepts(empty: boolean, pending: boolean, captured: boolean): boolean { return "+accepts+"; }",
  "function scReady(stepEmpty: boolean, turnEmpty: boolean): boolean { return "+ready+"; }"
].join("\n")+"\n");
