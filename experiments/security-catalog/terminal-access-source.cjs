// Lower the prefix up to and including the first backend handoff. Error
// construction and code run after the call cannot alter this observation.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler, dsh, out] = process.argv.slice(2);
const {ts, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file, methods} = require("./source-fixture.cjs")(compiler, dsh);
const source = "terminal/terminal/src/index.ts";
const bytes = fs.readFileSync(path.join(dsh,"packages",source));
assert.equal(createHash("sha256").update(bytes).digest("hex"),require("./sources.json")["dsh:packages/"+source]);
const tree = file(source);
const method = name => only(tree, n => ts.isMethodDeclaration(n) && n.name.getText() === name);
const param = n => n.getText();
function callIs(node, name, args) {
  assert.ok(ts.isCallExpression(node));
  assert.equal(node.expression.getText(), name);
  assert.deepEqual(node.arguments.map(param),args);
}
function lowerOwner() {
  const [lookup, absent, foreign, result, ...rest] = method("expectOwned").body.statements;
  assert.equal(rest.length,0);
  const record = lookup.declarationList.declarations[0];
  assert.equal(record.name.text,"record");
  callIs(record.initializer, "this.sessions.get", ["id"]);
  assert.equal(absent.expression.getText(),"record === undefined");
  assert.equal(foreign.expression.getText(),"record.owner !== owner");
  for (const stmt of [absent,foreign]) assert.ok(ts.isThrowStatement(stmt.thenStatement) && !stmt.elseStatement);
  assert.equal(result.expression.getText(),"record");
}
lowerOwner();
const ops = {startSend:["startSend","request"],read:["read","request"],signal:["signal","signal"],kill:["close","reason"]};
function lower(name) {
  const [endpoint, arg] = ops[name];
  const guards = [];
  let checked = false;
  for (const stmt of method(name).body.statements) {
    if (ts.isIfStatement(stmt)) {
      assert.ok(checked && !stmt.elseStatement);
      const field = new Map([["record.closing !== undefined",".closing"],["record.active !== undefined",".active"]]).get(stmt.expression.getText());
      assert.ok(field);
      if (!ts.isThrowStatement(stmt.thenStatement)) {
        const [wait, stop, ...rest] = stmt.thenStatement.statements;
        assert.equal(wait.getText(),"await record.closing");
        assert.ok(ts.isReturnStatement(stop) && stop.expression.kind === ts.SyntaxKind.FalseKeyword && !rest.length);
      }
      guards.push(field);
      continue;
    }
    const expr = ts.isReturnStatement(stmt) ? stmt.expression : stmt.declarationList.declarations[0].initializer;
    if (expr.expression.getText()==="this.expectOwned") {
      callIs(expr,"this.expectOwned",["owner","id"]);
      assert.equal(stmt.declarationList.declarations[0].name.text,"record");
      checked=true;
      continue;
    }
    const session = expr.expression.expression;
    assert.equal(session.name.text,"session");
    if (session.expression.getText()==="record") assert.ok(checked);
    else callIs(session.expression,"this.expectOwned",["owner","id"]);
    assert.equal(expr.expression.name.text,endpoint);
    assert.deepEqual(expr.arguments.map(param),[arg]);
    return "["+guards.join(",")+"]";
  }
  throw Error("missing handoff "+name);
}
const sourceLines=["namespace HarnessSecurity.TerminalAccessSource",
  "inductive Op | startSend | read | signal | kill deriving DecidableEq, Repr",
  "inductive Busy | closing | active deriving DecidableEq, Repr", "def guards : Op → List Busy"];
for (const name of Object.keys(ops)) sourceLines.push("  | ."+name+" => "+lower(name));
fs.writeFileSync(path.join(out,"TerminalAccessSource.lean"), sourceLines.concat("end HarnessSecurity.TerminalAccessSource","").join("\n"));

async function compare() {
  const Service=methods(tree,["expectOwned",...Object.keys(ops)],{TerminalError:Error});
  const rows=["import TerminalAccess", "open HarnessSecurity.TerminalAccess HarnessSecurity.TerminalAccessSource"];
  const owner={id:"agent"};
  for(const name of Object.keys(ops)) for(const mode of ["owner","anotherObject","absent","closing","active","both"]){
    const service=new Service(),arg={tag:"argument"},key="terminal-id";
    const trace=[];
    const session={};
    for(const [endpoint] of Object.values(ops)) session[endpoint]=value=>{
      assert.equal(value,arg);
      trace.push(endpoint);
      return endpoint==="startSend"?{done:Promise.resolve()}:undefined;
    };
    const closing=mode==="closing"||mode==="both",active=mode==="active"||mode==="both";
    service.sessions=new Map(mode==="absent"?[]:[[key,{owner,session,
      closing:closing?Promise.resolve():undefined,active:active?{}:undefined}]]);
    try {await service[name](mode==="anotherObject"?{id:owner.id}:owner,key,arg);} catch(error) {
      if (!(error instanceof Error && /unknown PTY|another agent|is closing|active send/.test(error.message))) throw error;
    }
    const row=mode==="absent"?"none":"some ⟨1,42,"+closing+","+active+"⟩";
    const actor=mode==="anotherObject"?2:1;
    const expected=trace.length?'some ⟨42,.'+name+',99⟩':'none';
    assert.deepEqual(trace, trace.length ? [ops[name][0]] : []);
    rows.push('#guard issue (fun _ => '+row+') '+actor+' "terminal-id" .'+name+' 99 == '+expected);
  }
  fs.writeFileSync(path.join(out,"TerminalAccessObservations.lean"),rows.join("\n")+"\n");
  console.log((rows.length-2)+" TerminalService handoff observations");
}
compare().catch(error=>{console.error(error);process.exitCode=1;});
