// Translate the terminal fence's early-return guards, preserving their order.
// Check the path from Session.append through Cordis to the eventual log push.
const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,parse,only,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
function pinned(file) {
  const bytes=fs.readFileSync(path.join(dsh,file));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),require("./sources.json")["dsh:"+file]);
  return parse(bytes.toString());
}
const local=pinned("packages/terminal/terminal-bash/src/index.ts");
const terminal=pinned("packages/terminal/terminal/src/index.ts");
const session=pinned("packages/core/session/src/index.ts");
const events=pinned("vendor/cordis/src/events.ts");
const policy=pinned("packages/sandbox/sandbox-policy/src/session-mode.ts");
const policyService=pinned("packages/sandbox/sandbox-policy/src/index.ts");
const call=(root,name)=>only(root,n=>ts.isCallExpression(n)&&n.expression.getText()===name);
const method=(root,name)=>only(root,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name&&!!n.body);
const fence=decl(local,"ensureSandboxModeFence");
const hook=call(fence,"owner.ctx.on");
assert.equal(hook.arguments[0].text,"internal/dispatch");
assert.equal(hook.arguments[2].getText(),"{ global: true }");
const cb=hook.arguments[1];
const vars=new Map([["eventName","eventName"],["session","session"],["owner.session","ownerSession"],
  ["event.type","eventType"],["event.data.mode","requested"],["currentMode","current"],
  ["state.pty.hasOwnerActivity(owner)","activity"],["state.sandboxPolicy.defaultMode","fallback"],
  ["state.sandboxPolicy.overrideOf(session)","override"],["folded","override"]]);
function lower(n) {
  if(ts.isStringLiteral(n))return JSON.stringify(n.text);
  if(vars.has(n.getText()))return vars.get(n.getText());
  if(ts.isPrefixUnaryExpression(n)&&n.operator===ts.SyntaxKind.ExclamationToken)return "(!"+lower(n.operand)+")";
  if(ts.isBinaryExpression(n)) {
    const op=new Map([["!==","!="],["===","=="],["||","||"]]).get(n.operatorToken.getText());
    if(op)return "("+lower(n.left)+" "+op+" "+lower(n.right)+")";
    if(n.operatorToken.getText()==="??")return n.right.kind===ts.SyntaxKind.NullKeyword?lower(n.left):
      "("+lower(n.left)+".getD "+lower(n.right)+")";
  }
  throw Error("unsupported fence expression "+n.getText());
}
const generated=["namespace HarnessSecurity.PtyModeSource",
  "def veto (eventName : String) (session ownerSession : Nat) (eventType requested : String)",
  "    (override : Option String) (fallback : String) (activity : Bool) : Bool := Id.run do"];
for(const stmt of cb.body.statements) {
  if(ts.isIfStatement(stmt)) {
    assert.ok(ts.isReturnStatement(stmt.thenStatement)&&!stmt.thenStatement.expression&&!stmt.elseStatement);
    generated.push("  if "+lower(stmt.expression)+" then return false");
  } else if(ts.isVariableStatement(stmt)) {
    const v=stmt.declarationList.declarations[0];
    if(ts.isArrayBindingPattern(v.name)) {
      assert.deepEqual(v.name.elements.map(n=>n.getText()),["session","event"]);
      assert.equal(v.initializer.expression.getText(),"args");
    } else if(v.name.text==="folded")assert.equal(lower(v.initializer),"override");
    else {
      assert.equal(v.name.text,"currentMode");
      generated.push("  let current := "+lower(v.initializer));
    }
  } else {
    assert.ok(ts.isThrowStatement(stmt) && stmt===cb.body.statements.at(-1));
    generated.push("  return true");
  }
}
const activity=method(terminal,"hasOwnerActivity").body.statements[0].expression;
assert.equal(activity.left.getText(),"(this.pendingSpawns.get(owner)?.size ?? 0) > 0");
assert.equal(activity.operatorToken.kind,ts.SyntaxKind.BarBarToken);
assert.equal(activity.right.getText(),"[...this.sessions.values()].some(record => record.owner === owner)");
generated.push("def active (count : Nat) (owners : List Nat) (owner : Nat) := count > 0 || owners.any (· == owner)");
assert.equal(call(decl(policy,"setSandboxMode"),"session.append").arguments[0].text,"sandbox/mode");
const resolved=method(policyService,"resolve");
const mode=only(resolved,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="mode").initializer;
assert.equal(mode.getText(),"request.mode ?? (session === undefined ? undefined : this.overrideOf(session)) ?? this.defaultMode");
const commit=method(session,"commit"),batch=method(session,"#appendEvents");
for(const publisher of [commit,batch]) {
  const pre=call(publisher,"collectSessionCallbacks"), push=call(publisher,"this.log.push");
  assert.ok(pre.pos < push.pos);
  assert.ok(pre.arguments[1].getText().includes("'session/event'"));
}
assert.equal(call(decl(session,"collectSessionCallbacks"),"ctx.events.dispatch").arguments[0].text,"emit");
const resolve=method(events,"_resolve");
assert.equal(call(resolve,"this.emit").arguments[0].text,"internal/dispatch");
assert.equal(method(events,"emit").body.statements[1].statement.expression.getText(),"Reflect.apply(callback, thisArg, args)");
const backend=method(local,"spawn");
assert.ok(call(backend,"ensureSandboxModeFence").pos<call(backend,"this.ctx.sandboxPolicy.resolve").pos);
assert.equal(call(backend,"this.ctx.sandboxPolicy.resolve").arguments[0].getText(),"{ session: spec.owner.session }");
generated.push("end HarnessSecurity.PtyModeSource","");
fs.writeFileSync(path.join(out,"PtyModeSource.lean"),generated.join("\n"));
