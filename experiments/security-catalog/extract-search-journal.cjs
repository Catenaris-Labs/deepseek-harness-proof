// Preserve source property insertion order. The older Json projection erases it.
const assert=require("node:assert/strict");
const fs=require("node:fs"),path=require("node:path");
module.exports=function extract(compiler,root,out){
  const {ts,decl,only,pinned}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {file}=require("./source-fixture.cjs")(compiler,root);
  const engine=file("session/session-persistence-jsonl/src/index.ts");
  const format=file("session/session-persistence-jsonl/src/format.ts");
  const session=file("core/session/src/index.ts");
  const check=(tree,name,hash)=>pinned(decl(tree,name),hash);
  check(session,"snapshotAppend","a2242f6a5cbde5bfd9f20d84591af1c45e25ac31b3041712764c4f28404b404f");
  const creation=check(session,"createAppendEvent","ab587e1b797c8051807100132bea3f747742054c6a8139984747834a35830d13");
  const materialize=check(engine,"encodeMaterialization","a2f4e1e75628dc80818f15a2332047914199f9155402fbfdbdf37c5693168729");
  const encode=check(engine,"encodeEventBatch","ec2a1ed4e5f6597d5626542359b5de16843c2f24020fbf320536042105294b68");
  check(engine,"persistBatch","74b694b3615afd3b9c002000eb6f5a428cf678484cd090e652ddf0d478741bcc");
  check(engine,"materialize","445a4c49e1c2f30776b7eab6b3228328a26bddcbce5dbd787879dec4b5da2b9d");
  check(engine,"appendLines","8c08357bf23f2e4bef31b3d8a634c494063503db426aa5af0d78cf786d748fea");
  check(engine,"writeSyncedTempFile","f7d953b0f3ca49d0ca90fe3d09dc5321951954e1727899c0920307f2870f6c3c");
  check(format,"eventLine","e2da3d1da0c4b9d0d34906b2a2f916440d4d651e5dd958bcedb463feee79a31a");
  check(format,"eventLines","5f84ba73fe2d9b8386dbf7a881c2904df2ee6d51470397ce5477fd1b6c1779ca");
  check(file("session/session-format-v1-to-v2/src/codec.ts"),"encodeSourceEventRanges","695724973a424573ff2002a277c62461365611144b78d3f7546ef07e714b4a26");
  check(file("session/session-persistence-jsonl/src/zstd.ts"),"compressZstdFrame","ba79eb348411d6bf906a48f5c1bd3d68e266e406d684e21e4548432fceb9dab0");
  const q=JSON.stringify;
  const defs=["namespace HarnessSecurity.SearchJournalData",
    "structure Ops (α : Type) where","  text : List Nat → α","  nat : Nat → α","  array : List α → α",
    "  object : List (String × α) → α","def units (s : String) := s.toList.map Char.toNat"];
  function emit(node,env){
    if(Object.hasOwn(env,node.getText()))return env[node.getText()];
    if(ts.isStringLiteral(node))return "(ops.text (units "+q(node.text)+"))";
    if(ts.isArrayLiteralExpression(node))return "(ops.array ["+node.elements.map(n=>emit(n,env)).join(",")+"])";
    if(ts.isObjectLiteralExpression(node)){
      const fields=[];
      for(const p of node.properties){
        if(ts.isSpreadAssignment(p)){assert.equal(p.expression.getText(),"surface");assert.equal(env.surface,"empty");continue;}
        const k=p.name.text;
        assert.equal(typeof k,"string");assert.ok(!/^\d+$/.test(k)&&!fields.some(f=>f.key===k));
        fields.push({key:k,expr:emit(p.initializer??p.name,env)});
      }
      return "(ops.object ["+fields.map(f=>"("+q(f.key)+","+f.expr+")").join(",")+"])";
    }
    assert.ok(ts.isTemplateExpression(node)&&node.templateSpans.length===1&&node.templateSpans[0].expression.getText()==="request.query");
    return "(ops.text (units "+q(node.head.text)+" ++ query ++ units "+q(node.templateSpans[0].literal.text)+"))";
  }
  const search=decl(file("web/web-search-deepseek/src/provider.ts"),"search");
  const record=only(search,n=>ts.isCallExpression(n)&&n.expression.getText()==="options.recordRequest");
  const object=decl(creation,"event").initializer.arguments[0].expression;
  assert.ok(ts.isObjectLiteralExpression(object));
  defs.push("def payload (ops : Ops α) (model query : List Nat) (tokens uses : Nat) : α := "+emit(decl(search,"body").initializer,
    {"options.model":"(ops.text model)","options.maxTokens":"(ops.nat tokens)","options.maxUses":"(ops.nat uses)"}));
  defs.push("def record (ops : Ops α) (endpoint version : List Nat) (body : α) : α := "+emit(record.arguments[0],
    {endpoint:"(ops.text endpoint)","options.apiVersion":"(ops.text version)",body:"body"}));
  defs.push("def event (ops : Ops α) (tag : List Nat) (seq time : Nat) (data : α) : α := "+emit(object,
    {type:"(ops.text tag)",seq:"(ops.nat seq)","Date.now()":"(ops.nat time)",data:"data",surface:"empty"}));
  defs.push("def defaultMode := "+q(decl(engine,"DEFAULT_COMPRESSION").initializer.text),"end HarnessSecurity.SearchJournalData","");
  fs.writeFileSync(path.join(out,"SearchJournalData.lean"),defs.join("\n"));
  const mode=only(encode,ts.isConditionalExpression).condition, empty=only(materialize,n=>ts.isIfStatement(n)&&n.expression.getText().includes("events.length")).expression;
  assert.equal(mode.left.getText(),"this.compression");assert.equal(empty.left.getText(),"events.length");
  fs.writeFileSync(path.join(out,"SearchJournalProgram.ts"),[
    "function journalCompressed(mode: string): boolean { return mode "+mode.operatorToken.getText()+" "+mode.right.getText()+"; }",
    "function journalHeaderOnly(count: number): boolean { return count "+empty.operatorToken.getText()+" "+empty.right.getText()+"; }",""].join("\n"));
};
