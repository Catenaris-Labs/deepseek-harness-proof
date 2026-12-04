const assert = require("node:assert/strict");
module.exports = function ({ts,dsh,decl,only,call,write}) {
  const api = dsh("api/workspace-files/src/index.ts"), io = dsh("fs/fs-local/src/fsio.ts");
  const local = dsh("fs/fs-local/src/index.ts");
  const body = decl(api,"readBytes"), whole = decl(io,"readWholeBytes"), window = decl(io,"readByteWindow");
  const compact = n => n.getText().replace(/\s+/g,"");
  const args = (fn,name,wanted) => assert.deepEqual(call(fn,name).arguments.map(compact),wanted);
  args(body,"this.ctx.fs.readByteRange",["target","window","signal"]);
  args(body,"this.ctx.fs.readBytes",["target","signal","limit"]);
  args(decl(local,"readByteRange"),"readByteWindow",["{displayPath:target.displayPath,targetKey:target.targetKey}","range","signal"]);
  args(decl(local,"readBytes"),"readWholeBytes",["{displayPath:target.displayPath,targetKey:target.targetKey}","signal","maxBytes","this.internals"]);
  args(decl(api,"locateFile"),"this.ctx.fs.stat",["target","signal"]);
  args(decl(api,"inspect"),"this.ctx.fs.lstat",["path","{cwd:workspaceRoot}","signal"]);
  const integer = only(decl(api,"integerAtLeast"),ts.isIfStatement);
  assert.equal(compact(integer.expression),"!Number.isSafeInteger(value)||value<min");
  const kind = (fn,condition) => only(fn,n=>ts.isIfStatement(n)&&compact(n.expression)===condition);
  kind(decl(api,"locateFile"),"entry.type!=='file'");
  kind(decl(api,"locateFile"),"info.type!=='file'");
  assert.deepEqual(decl(api,"statOf").body.statements[0].expression.properties.map(compact),
    ["absolutePath:this.ctx.fs.processPath(target)","version:info.version","...info.size===undefined?{}:{bytes:info.size}"]);
  const rpc = decl(dsh("client/connection/src/rpc-host.ts"),"fullResponse");
  const partCallback = call(rpc,"attachments.map").arguments[0];
  assert.deepEqual(partCallback.body.statements.map(compact),[
    "constpart=`bytes-${index}`","parts.set(part,newBlob([newUint8Array(attachment.bytes)]))",
    "return{path:[...attachment.path],codec:'bytes'asconst,part}"]);
  const writeBytes = decl(decl(dsh("api/gateway/src/index.ts"),"encodeRpcResult"),"writeBytes").initializer;
  assert.equal(compact(writeBytes.body.statements[0]),"attachments.push({path:[...path],bytes})");
  const open = fn => call(fn,"createReadStream").arguments;
  assert.equal(compact(open(whole)[0]),"target.targetKey");
  assert.equal(compact(open(window)[0]),"target.targetKey");
  assert.equal(compact(open(whole)[1].properties[0]),"end:maxBytes");
  assert.equal(compact(open(window)[1].properties[0]),"start:range.offset");
  const end = open(window)[1].properties[1].initializer.getText().replaceAll("range.","");
  const select = (fn,fragment) => only(fn,n=>ts.isIfStatement(n) && compact(n.expression)===fragment).expression;
  const stat = select(whole,"info.size>maxBytes");
  const sum = select(whole,"bytes>maxBytes");
  const loop = only(whole,ts.isForOfStatement).statement.statements;
  assert.equal(compact(loop[0]),"bytes+=chunk.length");
  assert.equal(loop[1].expression,sum);
  assert.equal(compact(loop[2]),"chunks.push(chunk)");
  const budget = decl(api,"resolveWindow");
  const safe = select(budget,"offset+length>Number.MAX_SAFE_INTEGER");
  const cap = select(budget,"length>this.config.maxBytes");
  const eof = decl(body,"eof").initializer;
  assert.ok(ts.isConditionalExpression(eof));
  assert.equal(compact(eof.condition),"info.size===undefined");
  const substitute = x=>x.getText().replaceAll("data.length","received").replaceAll("info.size","size");
  write([
    "function bpOver(bytes: number, maxBytes: number): boolean { return "+sum.getText()+"; }",
    "function bpStatOver(size: number, maxBytes: number): boolean { return "+stat.getText().replace("info.size","size")+"; }",
    "function bpBadSum(offset: number, length: number): boolean { return "+safe.getText().replace("Number.MAX_SAFE_INTEGER","9007199254740991")+"; }",
    "function bpBadLength(length: number, cap: number): boolean { return "+cap.getText().replace("this.config.maxBytes","cap")+"; }",
    "function bpEnd(offset: number,length: number): number { return "+end+"; }",
    "function bpShort(received: number,length: number): boolean { return "+substitute(eof.whenTrue)+"; }",
    "function bpAtEnd(offset: number,received: number,size: number): boolean { return "+substitute(eof.whenFalse)+"; }",
  ].join("\n"));
};
