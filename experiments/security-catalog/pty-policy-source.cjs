const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const [compiler,root,out] = process.argv.slice(2);
const {decl,only,ts} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file} = require("./source-fixture.cjs")(compiler,root);
const key="sandbox/sandbox-policy/src/index.ts";
const bytes=fs.readFileSync(path.join(root,"packages",key));
assert.equal(createHash("sha256").update(bytes).digest("hex"),require("./sources.json")["dsh:packages/"+key]);
const bundleKey = "bundle/base/cordis.patch.yml";
const bundle = fs.readFileSync(path.join(root,"packages",bundleKey),"utf8");
const hashes = require("./sources.json");
assert.equal(createHash("sha256").update(bundle).digest("hex"),hashes["dsh:packages/"+bundleKey]);
const pluginBlock = id => {
  const start = "    - id: " + id + "\n";
  assert.equal(bundle.split(start).length,2);
  return bundle.split(start)[1].split(/\n\s*\n/)[0].trim();
};
assert.equal(pluginBlock("sandbox"),"name: '@deepseek-ai/dsh-sandbox-local'");
const policyBlock = pluginBlock("sandbox-policy").split("\n").map(x=>x.trim());
assert.equal(policyBlock.length,4);
assert.deepEqual(policyBlock.slice(0,2),["name: '@deepseek-ai/dsh-sandbox-policy'","config:"]);
assert.equal(policyBlock[3],"workspaceRoot: !!js process.cwd()");
const defaultMode = /^mode: !!js process\.env\.DSH_PERMISSION_MODE \?\? '([^']+)'$/.exec(policyBlock[2])[1];
const providerKey = "sandbox/sandbox-local/src/index.ts";
assert.equal(createHash("sha256").update(fs.readFileSync(path.join(root,"packages",providerKey))).digest("hex"),
  hashes["dsh:packages/"+providerKey]);
const provider = file(providerKey);
const command = only(provider,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="runnerCommand"&&n.initializer.getText().includes(".default("));
assert.equal(command.initializer.getText(),"z.array(z.string()).default([])");
const ctor = only(provider,n=>ts.isConstructorDeclaration(n)&&n.body?.getText().includes("this.runnerCommand ="));
assert.equal(decl(ctor,"runner").initializer.getText(),"config.runnerCommand as string[]");
only(ctor,n=>ts.isBinaryExpression(n)&&n.getText()==="this.runnerCommand = runner.length > 0 ? runner : undefined");
const tree=file(key);
const method=name=>only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name);
const compact=n=>n.getText().replace(/\s+/g,"");
const r=method("resolve");
assert.equal(compact(decl(r,"registrations").initializer),"session===undefined?undefined:this.writableRootRegistrations.get(session)");
assert.equal(compact(decl(r,"additionalWritableRoots").initializer),
  "registrations===undefined?this.additionalWritableRoots:resolveAdditionalWritableRoots([...(this.additionalWritableRoots??[]),...registrations.values()])");
assert.deepEqual(r.body.statements.at(-1).expression.properties.map(compact),[
  "mode:request.mode??(session===undefined?undefined:this.overrideOf(session))??this.defaultMode",
  "workspaceRoot:this.sessionWorkspaceRoot(session)","...additionalWritableRoots===undefined?{}:{additionalWritableRoots}",
  "...session===undefined?{}:{sessionId:session.id}"]);
const cwd=decl(method("sessionWorkspaceRoot"),"cwd").initializer;
assert.equal(cwd.operatorToken.kind,ts.SyntaxKind.QuestionQuestionToken);
const names=new Map([["this.ctx.get('workingDirectory')?.get(session)","working"],["session.header.cwd","header"]]);
assert.ok(names.has(cwd.left.getText())&&names.has(cwd.right.getText()));
const valid=decl(tree,"isExecutionWorldPath").body.statements[0].expression;
assert.equal(valid.left.getText(),"isAbsolute(path)");
assert.equal(valid.operatorToken.kind,ts.SyntaxKind.AmpersandAmpersandToken);
assert.equal(valid.right.operand.expression.getText(),"path.includes");
assert.equal(valid.right.operand.arguments[0].text,"\0");
const workspace=method("sessionWorkspaceRoot").body.statements.map(compact);
assert.equal(workspace[2],"if(cwd===undefined)returnthis.workspaceRoot");
assert.ok(workspace[3].startsWith("if(!isExecutionWorldPath(cwd)){thrownewSandboxInvalidRootError("));
assert.equal(workspace[4],"returncwd");
const roots=decl(tree,"resolveAdditionalWritableRoots").body.statements;
assert.equal(compact(roots[0]),"if(roots===undefined||roots.length===0)returnundefined");
assert.equal(compact(roots[1].expression),"roots");
assert.equal(compact(roots[1].statement.statements[0].expression),"!isAbsolute(root)||root.includes('\\0')");
assert.equal(compact(roots.at(-1)),"returnObject.freeze([...newSet(roots)])");
fs.writeFileSync(path.join(out,"PtyPolicySource.lean"),[
  "namespace HarnessSecurity.PtyPolicySource",
  "def baseMode := "+JSON.stringify(defaultMode),
  "def valid (absolute : String → Bool) (path : String) := absolute path && !path.toList.contains (Char.ofNat 0)",
  "def root (absolute : String → Bool) (fallback : String) (working header : Option String) : Option String :=",
  "  match "+names.get(cwd.left.getText())+".or "+names.get(cwd.right.getText())+" with",
  "  | none => some fallback","  | some path => if valid absolute path then some path else none",
  "def extras (absolute : String → Bool) (configured registered : Option (List String)) : Option (Option (List String)) :=",
  "  match registered with","  | none => some configured","  | some xs =>",
  "    let all := configured.getD [] ++ xs","    if all.isEmpty then some none else",
  "    if all.all (valid absolute) then some (some all.eraseDups) else none",
  "end HarnessSecurity.PtyPolicySource",""].join("\n"));
