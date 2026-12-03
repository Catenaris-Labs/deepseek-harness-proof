const assert=require("node:assert/strict");
module.exports=function({ts,dsh,only,lower,write}) {
  const format=dsh("session/session-persistence-jsonl/src/format.ts");
  const backend=dsh("session/session-persistence-jsonl/src/index.ts");
  const method=(tree,name)=>only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name&&n.body);
  const compact=n=>n.getText().replace(/\s+/g,"");
  const scanner=method(format,"write");
  const newline=only(scanner,n=>ts.isForStatement(n));
  const calls=newline.initializer.declarations[0].initializer;
  assert.equal(compact(calls.expression),"chunk.indexOf");
  assert.equal(compact(newline.incrementor),"newline=chunk.indexOf(0x0A,lineStart)");
  const consume=only(newline,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.consumeEventLine");
  assert.equal(compact(consume.arguments[1]),"chunkStart+newline+1");
  const line=method(format,"consumeEventLine");
  const exprs=[];
  function visit(n){if(ts.isIfStatement(n))exprs.push(n.expression);ts.forEachChild(n,visit);}
  visit(line);
  const strict=exprs.find(n=>n.getText().includes("this.recovery === 'strict'"));
  const turn=exprs.find(n=>n.getText().includes("=== 'turn/end'"));
  const zstd=method(backend,"readZstdPrefix");
  const cut=only(zstd,n=>ts.isIfStatement(n)&&compact(n.expression)==="complete.committedBytes!==complete.inputBytes");
  const tail=only(zstd,n=>ts.isCallExpression(n)&&n.expression.getText()==="prefix.events.slice");
  assert.equal(compact(tail.arguments[0]),"complete.eventCount");
  assert.ok(cut.end<tail.getStart());
  const core=dsh("core/session/src/index.ts");
  const session=only(core,n=>ts.isClassDeclaration(n)&&n.name?.text==="Session");
  const ctor=only(session,ts.isConstructorDeclaration);
  const resume=only(ctor,n=>ts.isIfStatement(n)&&n.expression.getText().includes("this.log.at(-1)?.type"));
  assert.equal(compact(resume.expression),"seed!==undefined&&!(mode==='snapshot'&&this.header.isSeeded)&&this.log.at(-1)?.type!=='session/end-seed'");
  assert.equal(compact(resume.thenStatement),"{this.append('session/end-seed',{})}");
  assert.equal(compact(only(ctor,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.log.push").arguments[0]),
    "mode==='snapshot'?deepFreeze(snapshot):snapshot");
  const binary=turn.right;
  assert.equal(compact(binary.left),"(decodedas{type?:unknown}).type");
  const def=(name,args,type,expr)=>"function "+name+"("+args+"): "+type+" { return "+expr+"; }";
  const codec=dsh("session/session-format-v1-to-v2/src/codec.ts");
  const wrap=dsh("session/session-format-v3-to-v4/src/codec.ts");
  assert.ok(wrap.getText().includes("releasedV2SessionFormatCodec.createDecoder(physicalV2(value), recovery)"));
  const marker=only(codec,n=>ts.isIfStatement(n)&&compact(n.expression)==="event.type==='session/end-seed'");
  const marked=only(marker,n=>ts.isIfStatement(n)&&compact(n.expression)==="data['inherited']===true");
  assert.equal(compact(marked.thenStatement),"inheritedEventCount=event.seq");
  write([def("lsResume","lastTag: string","boolean","lastTag !== "+resume.expression.right.right.getText()),
    def("lsMarker","tag: string, marked: boolean","boolean",
    lower(marker.expression,{"event.type":"tag"})+" && "+lower(marked.expression,{"data['inherited']":"marked"})),
    def("lsDelimiter","","number",String(Number(calls.arguments[0].getText()))),
    def("lsStrict","mode: string","boolean",lower(strict,{"this.recovery":"mode"})),
    def("lsTurnEnd","tag: string","boolean","tag === "+binary.right.getText()),
    def("lsIncomplete","committed: number, total: number","boolean",
      lower(cut.expression,{"complete.committedBytes":"committed","complete.inputBytes":"total"}))].join("\n")+"\n");
};
