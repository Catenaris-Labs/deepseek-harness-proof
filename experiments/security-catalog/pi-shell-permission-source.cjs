// Read the stock tool and local executor. Keep command and cwd values;
// represent host calls that may throw by their completion outcomes.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const [compiler, root, out] = process.argv.slice(2);
const {ts, decl, only, pinned} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file} = require("./source-fixture.cjs")(compiler, root);
const tree = file("coding-agent/src/core/tools/bash.ts");
const definition = pinned(decl(tree, "createShellToolDefinition"), "d3a68e9a5c4115331466ae057b7543aa7138b0b051e32627799e5f8657882642");
const backend = pinned(decl(tree, "createLocalShellOperations"), "d8eb92fc5d49c12af889fa4845108405c8fb6c09de18bed518c164883ea3add6");
const context = pinned(decl(tree, "resolveSpawnContext"), "96bf136dd84443ea8b0f752616ace4f6a874d07d1916494a2603b28713317d2c");
const compact = n => n.getText().replace(/\s+/gu, "");
const call = (n,s) => only(n, x => ts.isCallExpression(x) && x.expression.getText() === s);
assert.equal(compact(decl(definition,"ops").initializer), "options?.operations??createLocalBashOperations({shellPath:options?.shellPath})");
assert.equal(compact(decl(context,"baseContext").initializer), "{command,cwd,env}");
assert.equal(compact(context.body.statements.at(-1)), "returnspawnHook?spawnHook(baseContext):baseContext;");
const local = pinned(decl(tree,"createLocalBashOperations"), "82aea9fcfaf12be96806ac26b451dab8c566a10c7ffe3a2ec1bef5877d3048ee");
assert.equal(compact(local.body), '{returncreateLocalShellOperations("bash",()=>getShellConfig(options?.shellPath));}');
const setup = call(definition,"resolveSpawnContext");
assert.deepEqual(setup.arguments.map(compact), ["resolvedCommand","ctx?.cwd||cwd","spawnHook","exposeSessionEnvironment","ctx"]);
const cmd = decl(definition,"resolvedCommand").initializer;
assert.equal(cmd.condition.getText(),"commandPrefix");
assert.equal(cmd.whenFalse.getText(),"command");
assert.deepEqual(cmd.whenTrue.templateSpans.map(s => s.expression.getText()), ["commandPrefix","command"]);
const submit = call(definition,"ops.exec");
assert.deepEqual(submit.arguments.map(compact),["spawnContext.command","spawnContext.cwd","{onData:handleData,signal,timeout,env:spawnContext.env,}"]);
const spawn = call(backend,"spawn");
const steps = spawn.parent.parent.parent.parent.statements;
const untilSpawn = steps.slice(0, steps.findIndex(s => s.pos <= spawn.pos && spawn.end <= s.end));
assert.deepEqual(untilSpawn.map(s => ts.isVariableStatement(s) ? s.declarationList.declarations[0].name.text : ts.SyntaxKind[s.kind]),
  ["timeoutMs","IfStatement","shellConfig","TryStatement","transport","commandFromStdin","shellEnv"]);
assert.equal(compact(untilSpawn[0]), "consttimeoutMs=resolveTimeoutMs(timeout);");
assert.equal(compact(untilSpawn[1]), 'if(signal?.aborted){thrownewError("aborted");}');
assert.equal(compact(untilSpawn[2]), "constshellConfig=resolveShellConfig();");
assert.equal(compact(untilSpawn[3].tryBlock), "{awaitfsAccess(cwd,constants.F_OK);}");
assert.ok(ts.isThrowStatement(untilSpawn[3].catchClause.block.statements[0]));
assert.equal(compact(decl(backend,"transport").initializer), 'shellConfig.commandTransport??"argv"');
assert.equal(compact(decl(backend,"shellEnv").initializer), 'env??getShellEnv()');
assert.equal(spawn.arguments[0].getText(),"shellConfig.shell");
const args = spawn.arguments[1];
assert.equal(compact(args.whenTrue),"[...shellConfig.args,command]");
assert.equal(compact(args.whenFalse),"shellConfig.args");
const field = key => spawn.arguments[2].properties.find(p => p.name.text === key);
assert.ok(ts.isShorthandPropertyAssignment(field("cwd")));
assert.equal(compact(field("stdio").initializer),'[commandFromStdin?"pipe":"ignore","pipe","pipe"]');
assert.equal(compact(field("env").initializer),'transport==="env"?{...shellEnv,[SHELL_COMMAND_ENV_VAR]:command}:shellEnv');
const stdin = call(backend,"child.stdin?.end");
assert.deepEqual(stdin.arguments.map(compact), ["command"]);
const pipeBranch = only(backend,n=>ts.isIfStatement(n) && n.thenStatement.pos <= stdin.pos && stdin.end <= n.thenStatement.end);
assert.equal(pipeBranch.expression.getText(),"commandFromStdin");
assert.deepEqual(pipeBranch.thenStatement.statements.map(compact), ['child.stdin?.on("error",()=>{});','child.stdin?.end(command);']);
const config = decl(file("coding-agent/src/core/agent-session.ts"),"_buildRuntime");
const opts = call(config,"createAllToolDefinitions");
assert.equal(opts.arguments[0].getText(),"this._cwd");
assert.equal(compact(opts.arguments[1].properties.find(p => p.name.text === "bash").initializer),"{commandPrefix:shellCommandPrefix,shellPath}");
const session = file("coding-agent/src/core/agent-session.ts");
const runner = file("coding-agent/src/core/extensions/runner.ts");
function assignment(tree, lhs) {
  return only(tree, n => ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken && n.left.getText() === lhs);
}
assert.equal(assignment(session,"this._cwd").right.getText(),"config.cwd");
const makeRunner = only(config,n=>ts.isNewExpression(n) && n.expression.getText()==="ExtensionRunner");
assert.equal(makeRunner.arguments[2].getText(),"this._cwd");
const ctor = only(runner,n=>ts.isConstructorDeclaration(n) && n.parent.name?.text==="ExtensionRunner");
assert.equal(assignment(runner,"this.cwd").right.getText(),ctor.parameters[2].name.text);
const getCtx = decl(runner,"createContext");
const getter = only(getCtx,n=>ts.isGetAccessorDeclaration(n) && n.name.text==="cwd");
assert.deepEqual(getter.body.statements.map(compact),["runner.assertActive();","returnrunner.cwd;"]);
assert.equal(decl(getCtx,"runner").initializer.getText(),"this");
const attach = call(decl(runner,"createToolContext"),"Object.defineProperties");
assert.equal(compact(attach.arguments[0]),"this.createContext()asExtensionToolContext");
assert.deepEqual(attach.arguments[1].properties.map(p=>p.name.text),["tools","executeTool"]);
const guard = decl(runner,"assertActive").body.statements;
assert.equal(guard.length,1);
assert.equal(guard[0].expression.getText(),"this.staleMessage");
assert.deepEqual(guard[0].thenStatement.statements.map(compact),["thrownewError(this.staleMessage);"]);
const vars = file("coding-agent/src/utils/shell.ts");
const envKey = decl(vars,"SHELL_COMMAND_ENV_VAR").initializer;
assert.ok(ts.isStringLiteral(envKey));
const code = [
  "function bashBoundCommand(commandPrefix: string, command: string): string { return commandPrefix !== \"\" ? "+cmd.whenTrue.getText()+" : "+cmd.whenFalse.getText()+"; }",
  "function bashBoundCwd(contextCwd: string, cwd: string): string { return contextCwd !== \"\" ? contextCwd : cwd; }",
  "function bashUsesArgv(transport: string): boolean { return "+args.condition.getText()+"; }",
  "function bashUsesStdin(transport: string): boolean { return "+decl(backend,"commandFromStdin").initializer.getText()+"; }",
];
fs.writeFileSync(path.join(out,"PiShellAuthorityProgram.ts"),code.join("\n")+"\n");

// Lower every statement before the native call. The final three bindings
// compute total operands on the stock string-valued environment.
const opName = s => ts.isVariableStatement(s) ? s.declarationList.declarations[0].name.text : ts.SyntaxKind[s.kind];
const gates = {timeoutMs:"timeout", IfStatement:"signal", shellConfig:"config", TryStatement:"directory",
  transport:null, commandFromStdin:null, shellEnv:null};
const order = untilSpawn.flatMap(s => {
  const name = opName(s);
  assert.ok(Object.hasOwn(gates,name));
  return gates[name] === null ? [] : ["." + gates[name]];
});
fs.writeFileSync(path.join(out,"PiShellPrefix.lean"),[
  "namespace HarnessSecurity.PiShellAuthority",
  "inductive Check | timeout | signal | config | directory deriving DecidableEq, Repr",
  "def admissionPath : List Check := [" + order.join(",") + "]",
  "end HarnessSecurity.PiShellAuthority", "",
].join("\n"));
