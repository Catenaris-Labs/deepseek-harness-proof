// Project the fixed walker's successful assignment and stack operations.
// JS descriptor/prototype checks, getters and exceptions supply input observations.
const assert = require("node:assert/strict");

module.exports = ({ts, dsh, decl, only, call}) => {
  const values = dsh("util/values/src/index.ts");
  const walker = decl(values,"walkJsonValue");
  const text = node => node.getText().replace(/\s+/gu,"");
  assert.equal(text(call(decl(values,"snapshotJsonValue"),"walkJsonValue")),"walkJsonValue(value,true)");
  const primitives = walker.body.statements.find(ts.isForStatement).statement.statements[0];
  assert.equal(text(primitives.thenStatement),"{assign(null)}");
  const scalars = primitives.elseStatement;
  assert.equal(text(scalars.expression),"typeofcurrent==='boolean'||typeofcurrent==='string'");
  assert.equal(text(scalars.thenStatement),"{assign(current)}");
  const numeric = scalars.elseStatement;
  assert.equal(text(numeric.thenStatement),"{if(!Number.isFinite(current)||Object.is(current,-0))returnundefinedassign(current)}");
  const [objectCheck,cycle,split,remember] = numeric.elseStatement.statements;
  assert.equal(text(objectCheck),"if(typeofcurrent!=='object')returnundefined");
  assert.equal(text(cycle),"if(ancestors.has(current))returnundefined");
  assert.equal(text(remember),"ancestors.add(current)");
  assert.equal(text(split.expression),"Array.isArray(current)");
  const kinds = [split.thenStatement, split.elseStatement].map((block,i) => {
    let literal = decl(block,"target").initializer;
    assert.equal(text(literal.condition),"detach");
    assert.equal(text(literal.whenFalse),"undefined");
    literal = literal.whenTrue.expression;
    assert.ok(i === 0 ? ts.isArrayLiteralExpression(literal) && literal.elements.length === 0 :
      ts.isObjectLiteralExpression(literal) && literal.properties.length === 0);
    const give = call(block,"assign"), push = call(block,"frames.push");
    assert.equal(text(give.parent.parent),"if(target!==undefined)assign(target)");
    assert.ok(give.end <= push.pos);
    const frame = push.arguments[0];
    assert.match(text(frame),/source:current/);
    assert.equal(frame.properties.at(-1).getText(),"target");
    return frame.properties[0].initializer.getText();
  });
  const set = decl(walker,"assign").initializer.body.statements[0];
  assert.equal(text(set.expression),"parent===undefined");
  assert.equal(text(set.thenStatement),"{if(detach)root=item}");
  assert.equal(text(set.elseStatement.expression),"parent.kind==='array'");
  assert.equal(text(set.elseStatement.thenStatement),"{if(parent.target!==undefined)parent.target[parent.key]=item}");
  assert.equal(text(set.elseStatement.elseStatement),"if(parent.target!==undefined){Object.defineProperty(parent.target,parent.key,{value:item,enumerable:true,configurable:true,writable:true,})}");
  const inner = walker.body.statements.find(ts.isForStatement).statement.statements.at(-1).statement.statements;
  assert.equal(text(inner[0]),"constframe=frames.at(-1)");
  assert.equal(text(inner[1]),"if(frame===undefined)returndetach?root:true");
  assert.equal(text(inner[3]),"if(frame.index>=length){ancestors.delete(frame.source)frames.pop()continue}");
  assert.equal(text(inner[4]),"constindex=frame.index++");
  assert.equal(text(inner[5]),"parent=frame");
  for (const arm of [inner[6].thenStatement,inner[6].elseStatement])
    assert.deepEqual(arm.statements.slice(-2).map(text),["frame.key=key","current=frame.source[key]"]);
  const pipe = decl(dsh("core/tools/src/pipeline.ts"),"createExecution");
  const tr = only(pipe,ts.isTryStatement);
  const [copy,invalid,ready] = tr.tryBlock.statements;
  assert.equal(text(copy),"constdetached=snapshotJsonValue(exec.arguments)");
  assert.ok(text(invalid).startsWith("if(detached===undefined){thrownewTypeError("));
  assert.equal(text(ready),"constexecution:MutableToolRunContext={...base,arguments:deepFreeze(detached)}");
  assert.equal(text(tr.tryBlock.statements.at(-1)),"return{kind:'ready',exec:execution}");
  // A completed freeze on these fresh, own-data containers changes their
  // descriptors. No statement replaces an argument value or its children.
  const freeze = decl(values,"deepFreeze").body.statements;
  assert.equal(freeze.length,4);
  assert.equal(text(freeze[0]),"constseen=newWeakSet<object>()");
  assert.equal(text(decl(freeze[1],"pending").initializer),"[{kind:'visit',node:value}]");
  const loop = freeze[2];
  assert.equal(text(loop.expression),"pending.length>0");
  assert.deepEqual(loop.statement.statements.slice(0,-1).map(text),[
    "consttask=pending.pop()","if(task===undefined)continue",
    "if(task.kind==='property'){pending.push({kind:'visit',node:task.source[task.key]})continue}",
    "constnode=task.node","if(node===null||typeofnode!=='object')continue","if(nodeinstanceofAbortSignal)continue",
    "if(seen.has(node))continue","seen.add(node)","Object.freeze(node)","constkeys=Object.keys(node)",
  ]);
  const children = loop.statement.statements.at(-1);
  assert.deepEqual([children.initializer,children.condition,children.incrementor].map(text),
    ["letindex=keys.length-1","index>=0","index--"]);
  assert.deepEqual(children.statement.statements.map(text),["constkey=keys[index]","if(key===undefined)continue",
    "pending.push({kind:'property',source:nodeasRecord<string,unknown>,key})"]);
  assert.equal(text(freeze.at(-1)),"returnvalue");
  const arg = ready.declarationList.declarations[0].initializer.properties.at(-1);
  assert.equal(arg.initializer.arguments[0].getText(),copy.declarationList.declarations[0].name.getText());
  return [
    "function freezeSkip(signal: boolean, seen: boolean): boolean { return "+
      loop.statement.statements[5].expression.getText().replace("node instanceof AbortSignal","signal")+" || "+
      loop.statement.statements[6].expression.getText().replace("seen.has(node)","seen")+"; }",
    "function snapMintedKey(): string { return "+JSON.stringify(arg.name.getText())+"; }",
    "function snapKind(array: boolean): string { return array ? "+kinds[0]+" : "+kinds[1]+"; }",
    "function snapRejectCycle(active: boolean): boolean { return "+cycle.expression.getText().replace("ancestors.has(current)","active")+"; }",
    "function snapRoot(parentMissing: boolean): boolean { return "+set.expression.getText().replace("parent === undefined","parentMissing")+"; }",
    "function snapInvalidNumber(finite: boolean, negativeZero: boolean): boolean { return "+
      numeric.thenStatement.statements[0].expression.getText().replace("Number.isFinite(current)","finite").replace("Object.is(current, -0)","negativeZero")+"; }",
  ].join("\n")+"\n";
};
