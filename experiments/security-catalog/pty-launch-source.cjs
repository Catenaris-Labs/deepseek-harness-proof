// Project the stock spawnArgv branch and pin the call chain supplying its
// owner, session, working directory, execution policy and process arguments.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const [compiler, root, out] = process.argv.slice(2);
const {decl, only, ts} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file} = require("./source-fixture.cjs")(compiler,root);
function pinned(key) {
  const source = fs.readFileSync(path.join(root,"packages",key));
  assert.equal(createHash("sha256").update(source).digest("hex"),require("./sources.json")["dsh:packages/"+key]);
  return file(key);
}
const call = (tree,name) => only(tree,n => ts.isCallExpression(n) && n.expression.getText()===name);
const method = (tree,name) => only(tree,n => ts.isMethodDeclaration(n) && n.name.getText()===name && n.body);
for (const name of ["bash","pwsh"]) {
  const tool=pinned("shell/tool-"+name+"-persistent/src/index.ts");
  const ensure=call(tool,"ctx.workingDirectory.ensure");
  const spawn=call(tool,"ctx.terminals.spawn");
  assert.equal(ensure.parent.parent.name.text,"cwd");
  assert.deepEqual(ensure.arguments.map(n=>n.getText()),["owner","combinedSignal"]);
  assert.deepEqual(spawn.arguments.map(n=>n.getText().replace(/\s+/g,"")),["owner","{type:config.backendType,cwd,}","combinedSignal"]);
}
const service=pinned("terminal/terminal/src/index.ts");
const create=method(service,"spawn");
const receiver=call(create,"this.backends.get");
assert.equal(receiver.arguments[0].getText(),"request.type");
const backend=call(create,"backend.spawn");
const props=backend.arguments[0].properties.map(p=>p.getText());
assert.ok(props.includes("owner") && props.includes("signal: backendSignal") &&
  props.includes("...request.cwd !== undefined ? { cwd: request.cwd } : {}"));
assert.ok(call(create,"this.ensureOwnerCleanup").pos < backend.pos && call(create,"this.reserveSpawn").pos < backend.pos);
const owner=method(service,"isLiveOwner");
assert.equal(owner.body.statements[0].expression.getText(),"!this.disposedOwners.has(owner) && this.ctx.get('agents')?.get(owner.id) === owner");
assert.equal(method(service,"ensureOwnerCleanup").body.statements[0].expression.getText(),"!this.isLiveOwner(owner)");
const local=pinned("terminal/terminal-bash/src/index.ts");
const select=decl(local,"spawnArgv");
const [argv,direct,lookup,absent,confined]=select.body.statements;
assert.equal(argv.declarationList.declarations[0].initializer.getText(),"[config.shellPath, ...config.shellArgs]");
assert.equal(direct.expression.left.getText(),"policy.mode");
assert.equal(direct.expression.operatorToken.kind,ts.SyntaxKind.EqualsEqualsEqualsToken);
assert.equal(direct.thenStatement.expression.getText(),"argv");
assert.equal(lookup.declarationList.declarations[0].initializer.getText(),"ctx.get('sandbox')");
assert.equal(absent.expression.getText(),"sandbox === undefined");
assert.ok(ts.isThrowStatement(absent.thenStatement.statements[0]));
assert.equal(confined.expression.getText(),"(await sandbox.confine(argv, { ...policy, mode: policy.mode }, signal)).argv");
const spawn=method(local,"spawn");
assert.equal(call(spawn,"spawnArgv").arguments.map(n=>n.getText()).join(","),"this.ctx,this.config,policy,spec.signal");
const handoff=call(spawn,"this.spawnTerminal");
const args=handoff.arguments[0].properties.map(n=>n.getText());
assert.ok(args.includes("argv") && args.includes("signal: spec.signal") &&
  args.includes("cwd: spec.cwd ?? await this.ctx.workingDirectory.ensure(spec.owner, spec.signal)"));
const empty=only(spawn,n=>ts.isIfStatement(n) && n.expression.getText()==="argv[0] === undefined");
assert.ok(ts.isThrowStatement(empty.thenStatement) && empty.pos<handoff.pos);
const binding=only(local,n=>ts.isParameter(n) && n.name.getText()==="spawnTerminal");
assert.equal(binding.initializer.getText(),"spec => ctx.subprocess.spawnTerminal(spec)");
assert.ok(handoff.arguments[0].properties.every(p=>p.name && p.name.text!=="shellActivity" && !ts.isComputedPropertyName(p.name)));
const activity=decl(pinned("subprocess/subprocess-local/src/shell-activity.ts"),"prepareShellActivity");
assert.ok(activity.body.statements[0].expression.getText().startsWith("spec.shellActivity !== true ||"));
assert.equal(activity.body.statements[0].thenStatement.expression.getText(),"undefined");
const allocation=method(pinned("subprocess/subprocess-local/src/index.ts"),"spawnTerminal");
const native=call(allocation,"loadNodePty().spawn");
assert.deepEqual(native.arguments.map(n=>n.getText()),["scope?.command ?? file","scope?.args ?? [...launch.argv.slice(1)]","options"]);
assert.equal(allocation.body.statements[0].declarationList.declarations[0].initializer.getText(),"spec.argv[0]");
assert.equal(allocation.body.statements[1].expression.getText(),"file === undefined || file.length === 0");
assert.equal(call(allocation,"prepareShellActivity").arguments[0].getText(),"spec");
assert.equal(only(allocation,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="launch").initializer.whenTrue.getText(),"spec");
assert.equal(only(allocation,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="options").initializer.properties.find(p=>p.name?.text==="cwd").initializer.getText(),"spec.cwd");
assert.ok(only(allocation,n=>ts.isIfStatement(n)&&n.expression.getText()==="scope !== undefined").thenStatement.getText().includes("options.cwd = scope.cwd"));
const scopeFile=pinned("subprocess/subprocess-local/src/linux-scope.ts");
const scopeFn=decl(scopeFile,"prepareLinuxTerminalScope");
const saved=call(scopeFn,"createLinuxLaunchFiles").arguments[0].properties;
assert.deepEqual(saved.map(n=>n.getText()),["cwd: spec.cwd","env: targetEnv"]);
const scopeSpec=scopeFn.body.statements.at(-1).expression.properties;
assert.equal(scopeSpec.find(n=>n.name.text==="cwd").initializer.getText(),"process.cwd()");
const systemd=scopeSpec.find(n=>n.name.text==="command").initializer;
assert.equal(systemd.left.getText(),"internals.systemdRun");
const shape=decl(scopeFile,"scopeArgs").body.statements[0].expression.elements.map(n=>{
  if(ts.isStringLiteral(n))return "["+JSON.stringify(n.text)+"]";
  if(ts.isSpreadElement(n) && ["literalArgv","invocation","argv"].includes(n.expression.text))return n.expression.text;
  assert.ok(ts.isTemplateExpression(n) && n.templateSpans.length===1 && n.templateSpans[0].expression.text==="unitBase");
  return "["+JSON.stringify(n.head.text)+" ++ unitBase ++ "+JSON.stringify(n.templateSpans[0].literal.text)+"]";
});
assert.equal(scopeSpec.find(n=>n.name.text==="args").initializer.getText(),"scopeArgs(unitBase, literalArgv, invocation, spec.argv)");
const raw=JSON.stringify(direct.expression.right.text);
assert.equal(typeof direct.expression.right.text,"string");
fs.writeFileSync(path.join(out,"PtyLaunchSource.lean"),[
  "namespace HarnessSecurity.PtyLaunchSource",
  "structure Policy where","  mode : String","  fields : Nat","  deriving DecidableEq, Repr",
  "def unrestricted := "+raw,
  "def arguments (p : Policy) (exe : String) (args : List String) (signal : Nat)",
  "    (confine : Option (List String → Policy → Nat → Option (List String))) := do",
  "  let argv := exe :: args",
  "  if p.mode == unrestricted then return argv",
  "  let sandbox ← confine","  sandbox argv p signal",
  "def systemd : String := "+JSON.stringify(systemd.right.text),
  "def scopeArgs (unitBase : String) (literalArgv invocation argv : List String) := "+shape.join(" ++ "),
  "end HarnessSecurity.PtyLaunchSource",""
].join("\n"));

// Translate every statement of the pinned function. Unsupported statements,
// expressions, property shapes and declaration binders fail extraction.
function instruction(n) {
  if(ts.isVariableStatement(n)) {
    assert.equal(n.declarationList.declarations.length,1);
    const item=n.declarationList.declarations[0];
    switch(item.name.text) {
      case "argv": assert.equal(item.initializer.getText(),"[config.shellPath, ...config.shellArgs]");return ".shellVector";
      case "sandbox": {
        assert.equal(item.initializer.expression.getText(),"ctx.get");
        const [key]=item.initializer.arguments;
        assert.equal(item.initializer.arguments.length,1);
        assert.ok(ts.isStringLiteral(key));
        return ".lookupSandbox "+JSON.stringify(key.text);
      }
    }
  }
  if(ts.isBlock(n)) {
    assert.equal(n.statements.length,1);return instruction(n.statements[0]);
  }
  if(ts.isIfStatement(n)){
    assert.ok(!n.elseStatement);
    assert.equal(n.expression.operatorToken.kind,ts.SyntaxKind.EqualsEqualsEqualsToken);
    const yes=" ("+instruction(n.thenStatement)+")";
    if(n.expression.left.getText()==="policy.mode"){
      assert.ok(ts.isStringLiteral(n.expression.right));return ".ifMode "+JSON.stringify(n.expression.right.text)+yes;
    }
    assert.equal(n.expression.getText(),"sandbox === undefined");return ".ifMissing"+yes;
  }
  if(ts.isReturnStatement(n)) {
    if(n.expression.getText()==="argv")return ".returnVector";
    assert.equal(n.expression.getText(),"(await sandbox.confine(argv, { ...policy, mode: policy.mode }, signal)).argv");
    return ".awaitConfinement";
  }
  if(ts.isThrowStatement(n)){
    const err=n.expression;
    assert.ok(ts.isNewExpression(err) && err.expression.getText()==="TerminalError" && err.arguments.length===2);
    assert.ok(ts.isStringLiteral(err.arguments[1]));
    return ".fail "+JSON.stringify(err.arguments[1].text);
  }
  throw Error("Unsupported spawnArgv statement: "+n.getText());
}
fs.writeFileSync(path.join(out,"PtyArgProgram.lean"),[
  "import PtyArgSemantics","namespace HarnessSecurity.PtyArgSemantics",
  "def program : List Stmt := ["+select.body.statements.map(instruction).join(",")+"]","end HarnessSecurity.PtyArgSemantics",""
].join("\n"));
