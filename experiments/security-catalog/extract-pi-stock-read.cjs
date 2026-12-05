const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");

module.exports = function extract(compiler, pi, out) {
  const {ts,parse,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const pins = require("./sources.json");
  function source(name) {
    const key = "packages/coding-agent/src/" + name + ".ts";
    const bytes = fs.readFileSync(path.join(pi,key));
    assert.equal(createHash("sha256").update(bytes).digest("hex"),pins["pi:"+key]);
    return parse(bytes.toString());
  }
  const read = source("core/tools/read"), paths = source("core/tools/path-utils"), mime = source("utils/mime");
  const text = n => n.getText();
  const call = (node,name) => only(node,n=>ts.isCallExpression(n) && text(n.expression)===name);
  const args = n => n.arguments.map(text);
  const resolver = decl(paths,"resolveReadPathAsync");
  const candidates = new Map([["resolved","base"]]);
  const functions = new Map([["tryMacOSScreenshotPath","timeName"],["tryNFDVariant","nfd"],["tryCurlyQuoteVariant","curly"]]);
  const ordered = [];
  for(const stmt of resolver.body.statements) {
    if(ts.isVariableStatement(stmt)){
      const d=stmt.declarationList.declarations[0], fn=text(d.initializer.expression);
      if(d.name.text==="resolved"){
        assert.equal(fn,"resolveToCwd");assert.deepEqual(args(d.initializer),["filePath","cwd"]);
      }else{
        const operand=text(d.initializer.arguments[0]);assert.ok(functions.has(fn) && candidates.has(operand));
        candidates.set(d.name.text,"("+functions.get(fn)+" "+candidates.get(operand)+")");
      }
    }else if(ts.isIfStatement(stmt)){
      const input=args(call(stmt.expression,"pathExists"))[0];
      assert.equal(text(stmt.thenStatement.statements[0].expression),input);
      if(ordered.length)assert.equal(text(stmt.expression.left),input+" !== resolved");
      else assert.equal(input,"resolved");
      ordered.push(candidates.get(input));
    }else{
      assert.ok(ts.isReturnStatement(stmt));assert.equal(text(stmt.expression),"resolved");
    }
  }
  const factory = decl(read,"createReadToolDefinition");
  assert.equal(text(decl(factory,"ops").initializer),"options?.operations ?? defaultReadOperations");
  const builtins = decl(source("core/tools/index"),"createAllToolDefinitions");
  assert.deepEqual(args(call(builtins,"createReadToolDefinition")),["cwd","options?.read"]);
  const options=call(source("core/agent-session"),"createAllToolDefinitions").arguments[1];
  assert.equal(text(options.properties.find(p=>p.name?.text==="read").initializer),"{ autoResizeImages }");
  const ops = decl(read,"defaultReadOperations").initializer;
  assert.deepEqual(args(call(ops,"fsAccess")),["path","constants.R_OK"]);
  assert.deepEqual(args(call(ops,"fsReadFile")),["path"]);
  assert.equal(text(ops.properties.find(p=>p.name.text==="createReadStream").initializer),"readLocalFileChunks");
  assert.equal(text(ops.properties.find(p=>p.name.text==="detectImageMimeType").initializer),"detectSupportedImageMimeTypeFromFile");
  const scoped = decl(factory,"absolutePath").initializer;
  assert.equal(text(scoped),"await resolveReadPathAsync(path, ctx?.cwd || cwd)");
  const access=call(factory,"ops.access"), sniff=call(factory,"ops.detectImageMimeType");
  assert.ok(scoped.end < access.pos && access.end < sniff.pos);
  const props = factory.body.statements.at(-1).expression.properties;
  const execute = props.find(p=>p.name?.text==="execute");
  const body=only(execute,n=>ts.isTryStatement(n) && n.tryBlock.statements.some(x=>x.pos<=scoped.pos && x.end>=scoped.end)).tryBlock.statements;
  assert.equal(text(body[1]),"if (aborted) return;");
  assert.equal(text(body[3]),"if (aborted) return;");
  assert.deepEqual(args(access),["absolutePath"]);assert.deepEqual(args(sniff),["absolutePath"]);
  const branch=only(execute,n=>ts.isIfStatement(n)&&text(n.expression)==="mimeType");
  assert.deepEqual(args(call(branch.thenStatement,"ops.readFile")),["absolutePath"]);
  assert.deepEqual(args(call(branch.elseStatement,"ops.readFile")),["absolutePath"]);
  assert.deepEqual(args(call(branch.elseStatement,"ops.createReadStream")),["absolutePath","{ signal }"]);
  const range=text(decl(read,"isStreamableRange").body.statements[0].expression)
    .replace("offset === undefined","offsetAbsent").replace("limit === undefined","limitAbsent")
    .replace("Number.isInteger(offset)","offsetInteger").replace("Number.isInteger(limit)","limitInteger")
    .replace("limit >= 0","limitNonnegative");
  const chunks=decl(read,"readLocalFileChunks"), sniffFile=decl(mime,"detectSupportedImageMimeTypeFromFile");
  assert.deepEqual(args(call(chunks,"fsOpen")),["path",'"r"']);assert.deepEqual(args(call(sniffFile,"open")),["filePath",'"r"']);
  const end=decl(chunks,"end").initializer;
  assert.equal(text(end.whenTrue),"stats.size - 1");assert.equal(text(end.whenFalse),"undefined");
  assert.equal(text(call(chunks,"handle.createReadStream").arguments[0]),"{ end, autoClose: false }");
  assert.ok(call(only(chunks,ts.isTryStatement).finallyBlock,"handle.close"));
  assert.ok(call(only(sniffFile,ts.isTryStatement).finallyBlock,"fileHandle.close"));
  assert.deepEqual(args(call(sniffFile,"fileHandle.read")),["buffer","0","IMAGE_TYPE_SNIFF_BYTES","0"]);
  assert.deepEqual(args(call(sniffFile,"buffer.subarray")),["0","bytesRead"]);
  const data=["namespace HarnessSecurity.PiStockReadData",
    "def names (timeName nfd curly : String → String) (base : String) := ["+ordered.join(",")+"]",
    "def headerSize : Nat := "+text(decl(mime,"IMAGE_TYPE_SNIFF_BYTES").initializer),
    "end HarnessSecurity.PiStockReadData"];
  const prog=["function piReadStream(offsetAbsent: boolean, offsetInteger: boolean, limitAbsent: boolean, limitInteger: boolean, limitNonnegative: boolean): boolean { return "+range+"; }",
    "function piReadBounded(regular: boolean, size: number): boolean { return "+text(end.condition).replace("stats.isFile()","regular").replace("stats.size","size")+"; }"];
  fs.writeFileSync(path.join(out,"PiStockReadData.lean"),data.join("\n")+"\n");
  fs.writeFileSync(path.join(out,"PiStockReadProgram.ts"),prog.join("\n")+"\n");
};
