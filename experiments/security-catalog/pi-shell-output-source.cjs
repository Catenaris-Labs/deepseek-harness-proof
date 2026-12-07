const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler, pi, out] = process.argv.slice(2);
const {ts, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file} = require("./source-fixture.cjs")(compiler, pi);
const quote = JSON.stringify;
function pinned(name) {
  const key = "coding-agent/src/" + name + ".ts";
  const bytes = fs.readFileSync(path.join(pi, "packages", key));
  assert.equal(createHash("sha256").update(bytes).digest("hex"), require("./sources.json")["pi:packages/"+key]);
  return file(key);
}
const compact = node => node.getText().replace(/\s+/g, "");
const call = (tree, name) => only(tree,n => ts.isCallExpression(n) && n.expression.getText() === name);
const method = (tree,name) => only(tree,n => ts.isMethodDeclaration(n) && n.name.getText() === name);
const prop = (obj,key) => obj.properties.find(p => p.name?.text === key).initializer;
const bash = pinned("core/tools/bash"), powershell = pinned("core/tools/powershell");
const files = pinned("utils/output-files"), accum = pinned("core/tools/output-accumulator");
const ls = ["namespace HarnessSecurity.PiShellOutputSource"];
for (const [dialect,tree] of [["bash",bash],["powershell",powershell]]) {
  const config = decl(tree,dialect+"ToolConfig").initializer;
  ls.push("def "+dialect+"Prefix := "+quote(prop(config,"tempFilePrefix").text));
}
const entry = method(decl(bash,"createShellToolDefinition"),"execute");
assert.equal(compact(decl(entry,"output").initializer),"newOutputAccumulator({tempFilePrefix:config.tempFilePrefix})");
assert.equal(call(entry,"ops.exec").arguments[2].properties[0].getText(),"onData: handleData");
assert.equal(compact(decl(entry,"handleData").initializer.body.statements[1]),"output.append(data);");
assert.equal(compact(call(entry,"output.readFullOutput").arguments[0]),"STRUCTURED_OUTPUT_MAX_BYTES");
const limit = method(accum,"shouldUseTempFile").body.statements[0].expression;
const tests = compact(limit).replace(/^\(|\)$/g,"").split("||");
const columns = new Map([["this.totalRawBytes>this.maxBytes","raw > bytes"],["this.totalDecodedBytes>this.maxBytes","decoded > bytes"],
  ["this.totalLines>this.maxLines","lines > limit"]]);
assert.ok(tests.every(t=>columns.has(t)));
ls.push("def over (raw decoded lines bytes limit : Nat) : Bool := "+tests.map(t=>columns.get(t)).join(" || "));
const ensure = method(accum,"ensureTempFile");
assert.equal(compact(ensure.body.statements[0]),"if(this.tempFile){returnthis.tempFile;}");
const create = call(ensure,"createOutputFileStream");
assert.equal(create.arguments[0].getText(),"this.tempFilePrefix");
assert.equal(compact(ensure.body.statements[2]),"this.tempFile=tempFile;");
const full = method(accum,"readFullOutput");
const open = call(full,"open");
assert.equal(open.arguments[0].getText(),"fullOutputFile.path");
assert.equal(compact(full.body.statements[0]),"constfullOutputFile=this.tempFile?.result;");
assert.equal(compact(full.body.statements[1].expression),"!fullOutputFile");
assert.equal(compact(full.body.statements[2].expression),'fullOutputFile.kind==="failed"');
const readBody = full.body.statements[4];
assert.equal(compact(readBody.finallyBlock),"{awaitfile.close();}");
const reads = readBody.tryBlock.statements.filter(n=>ts.isExpressionStatement(n)).map(compact);
assert.deepEqual(reads,["awaitfile.read(head,0,headBytes,0);","awaitfile.read(tail,0,tailBytes,size-tailBytes);"]);
const output = decl(files,"createOutputFileStream");
const alloc = call(output,"createWriteStream");
assert.equal(alloc.arguments[0].text,"path");
assert.equal(prop(alloc.arguments[1],"mode").text,"OUTPUT_FILE_MODE");
assert.equal(compact(decl(output,"path").initializer),"createOutputFilePath(prefix,extension)");
const join = call(decl(files,"createOutputFilePath"),"join");
assert.equal(join.arguments[0].getText(),"tmpdir()");
const template = join.arguments[1];
assert.deepEqual(template.templateSpans.map(s=>s.expression.getText()),["prefix",'randomBytes(8).toString("hex")',"extension"]);
assert.deepEqual([template.head.text,...template.templateSpans.map(s=>s.literal.text)],["","-","",""]);
const erase = call(output,"rm");
assert.equal(compact(erase),'rm(path,{force:true})');
assert.equal(compact(erase.parent.parent.parent.parent),'removed??=rm(path,{force:true}).catch(()=>{});');
assert.ok(compact(output).includes('stream.once("open",()=>{opened=true;});'));
assert.ok(compact(output).includes('if(opened)removed??=rm(path,{force:true}).catch(()=>{});'));
assert.ok(compact(output).includes('if(result.kind==="saved")result={kind:"failed",error:cause.message};'));
// Lower the complete statement sequence of both stream listeners. Reject any
// unrecognized expression, branch, callback registration or cleanup operand.
const handlers = output.body.statements.filter(n=>ts.isExpressionStatement(n) &&
  ts.isCallExpression(n.expression) && ["open","error"].includes(n.expression.arguments[0]?.text));
assert.equal(handlers.length,2);
ls.push("inductive Cmd | markOpen | markFailed | removeOnce | whenOpened (cmd : Cmd) | whenSaved (cmd : Cmd) deriving Repr");
function lower(node) {
  if (ts.isIfStatement(node)) {
    assert.equal(node.elseStatement,undefined);
    const test = new Map([["opened",".whenOpened"],['result.kind==="saved"',".whenSaved"]]).get(compact(node.expression));
    assert.ok(test,"unknown stream callback guard");
    return test+" ("+lower(node.thenStatement)+")";
  }
  assert.ok(ts.isExpressionStatement(node));
  const op = new Map([["opened=true",".markOpen"],['result={kind:"failed",error:cause.message}',".markFailed"],
    ["removed??=rm(path,{force:true}).catch(()=>{})",".removeOnce"]]).get(compact(node.expression));
  assert.ok(op,"unknown stream callback action");
  return op;
}
for(const row of handlers){
  const [event,fn] = row.expression.arguments;
  assert.equal(row.expression.expression.getText(),event.text==="open"?"stream.once":"stream.on");
  assert.ok(ts.isArrowFunction(fn) && ts.isBlock(fn.body));
  ls.push("def "+event.text+"Handler : List Cmd := ["+fn.body.statements.map(lower).join(",")+"]");
}
const thresholdFile = pinned("core/tools/truncate");
function nat(node) {
  if(ts.isNumericLiteral(node))return Number(node.text);
  assert.ok(ts.isBinaryExpression(node)&&node.operatorToken.kind===ts.SyntaxKind.AsteriskToken);
  return nat(node.left)*nat(node.right);
}
for(const [variable,source] of [["byteLimit","DEFAULT_MAX_BYTES"],["lineLimit","DEFAULT_MAX_LINES"]]){
  ls.push("def "+variable+" : Nat := "+nat(decl(thresholdFile,source).initializer));
}
const snap = method(accum,"snapshot");
assert.equal(compact(decl(snap,"truncated").initializer),"this.totalLines>this.maxLines||this.totalDecodedBytes>this.maxBytes");
assert.equal(compact(call(snap,"this.ensureTempFile").parent.parent.parent.expression),"options.persistIfTruncated&&truncation.truncated");
ls.push("def basename (stem hex : String) := stem ++ "+quote(template.templateSpans[0].literal.text)+" ++ hex ++ "+quote(create.arguments[1].text),
  "def flags := "+quote(prop(alloc.arguments[1],"flags").text),"def mode : Nat := "+Number(decl(files,"OUTPUT_FILE_MODE").initializer.getText()),
  "def readMode := "+quote(open.arguments[1].text),"end HarnessSecurity.PiShellOutputSource","");
fs.writeFileSync(path.join(out,"PiShellOutputSource.lean"),ls.join("\n"));
