const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {createHash}=require("node:crypto");
module.exports=function extract(compiler,pi,out){
  const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const file=name=>{
    const rel="packages/coding-agent/src/core/tools/"+name+".ts";
    const src=fs.readFileSync(path.join(pi,rel));
    assert.equal(createHash("sha256").update(src).digest("hex"),require("./sources.json")["pi:"+rel]);
    return parse(src.toString());
  };
  const diff=file("edit-diff"),edit=file("edit"), splice=decl(diff,"applyReplacementsToOriginal");
  const text=n=>n.getText(),compact=n=>text(n).replace(/\s+/g,"");
  const call=(n,s)=>only(n,x=>ts.isCallExpression(x)&&text(x.expression)===s);
  const mapper=decl(splice,"toOriginal").initializer;
  const loop=only(mapper,ts.isWhileStatement);
  assert.equal(text(loop.expression),"nextCrlf !== -1 && nextCrlf - crlfBefore < offset");
  assert.equal(text(mapper.body.statements.at(-1).expression),"offset + crlfBefore");
  const push=decl(splice,"push").initializer;
  const seam=only(push,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith("endsWithCr &&"));
  assert.equal(seam.thenStatement.expression.arguments[0].text,"\n");
  const steps=only(splice,ts.isForOfStatement).statement.statements;
  assert.equal(compact(steps[1]),"push(originalContent.slice(position,start));");
  assert.equal(compact(steps[2].declarationList.declarations[0].initializer),"getLineEndingAt(originalContent,start)");
  assert.equal(text(steps[3].expression.arguments[0]),'ending === "\\n" ? replacement.newText : replacement.newText.replaceAll("\\n", ending)');
  assert.equal(text(steps[4].expression.right),"toOriginal(replacement.matchIndex + replacement.matchLength)");
  const body=decl(edit,"createEditToolDefinition");
  assert.equal(compact(decl(body,"finalContent").initializer),"bom+(content===normalizedContent?newContent:applyReplacementsToOriginal(content,replacements))");
  assert.equal(compact(call(body,"ops.writeFile")),"ops.writeFile(absolutePath,finalContent)");
  const queue=call(body,"withFileMutationQueue").arguments[1],stmts=queue.body.statements;
  const execute=only(body,n=>ts.isMethodDeclaration(n)&&text(n.name)==="execute");
  const entry=execute.body.statements;
  assert.equal(entry.length,3);
  assert.equal(compact(entry[0]),"const{path,edits}=validateEditInput(input);");
  assert.equal(compact(entry[1]),"constabsolutePath=resolveToCwd(path,ctx?.cwd||cwd);");
  assert.equal(entry[2].expression.expression.getText(),"withFileMutationQueue");
  assert.equal(entry[2].expression.arguments[0].getText(),"absolutePath");
  const validation=decl(edit,"validateEditInput").body.statements;
  assert.equal(validation.length,2);
  assert.equal(compact(validation[0].expression),"!Array.isArray(input.edits)||input.edits.length===0");
  assert.ok(ts.isThrowStatement(validation[0].thenStatement.statements[0]));
  assert.equal(compact(validation[1]),"return{path:input.path,edits:input.edits};");
  const prologue=stmts.slice(0,-5);
  assert.equal(prologue.length,11);
  const abort=decl(queue,"throwIfAborted").initializer.body.statements;
  assert.equal(abort.length,1);
  assert.equal(text(abort[0].expression),"signal?.aborted");
  assert.ok(ts.isThrowStatement(abort[0].thenStatement));
  assert.equal(compact(prologue[1]),"throwIfAborted();");
  assert.equal(compact(prologue[2].tryBlock),"{awaitops.access(absolutePath);}");
  const failure=prologue[2].catchClause.block.statements;
  assert.equal(compact(failure[0]),"throwIfAborted();");
  assert.ok(ts.isThrowStatement(failure.at(-1)));
  assert.deepEqual(prologue.slice(3).map(compact),[
    "throwIfAborted();","constbuffer=awaitops.readFile(absolutePath);",'constrawContent=buffer.toString("utf-8");',
    "throwIfAborted();","const{bom,text:content}=splitBom(rawContent);",
    "constnormalizedContent=normalizeToLF(content);",
    "const{baseContent,newContent,replacements}=applyEditsToNormalizedContent(normalizedContent,edits,path,);",
    "consteditDiff=generateEditDiff(path,baseContent,newContent,replacements);"
  ]);
  const tail=stmts.slice(-5);
  assert.deepEqual(tail.map(n=>ts.SyntaxKind[n.kind]),["ExpressionStatement","FirstStatement","ExpressionStatement","ExpressionStatement","ReturnStatement"]);
  assert.equal(compact(tail[0]),"throwIfAborted();");assert.equal(compact(tail[3]),"throwIfAborted();");
  assert.ok(tail[2].expression.kind===ts.SyntaxKind.AwaitExpression);
  const notice=only(tail[4],n=>ts.isTemplateExpression(n));
  assert.deepEqual(notice.templateSpans.map(s=>s.expression.getText()),["edits.length","path"]);
  const vars=[notice.head.text,...notice.templateSpans.map(x=>x.literal.text)];
  fs.writeFileSync(path.join(out,"PiEditSpliceData.lean"),["namespace HarnessSecurity.PiEditSpliceData",
    ...vars.map((v,i)=>"def msg"+i+" := "+JSON.stringify(v)),"end HarnessSecurity.PiEditSpliceData"].join("\n")+"\n");
  // Resolve the stock operation adapters to the actual Node imports. Unknown
  // APIs, operands or extra operations require a fresh lowering rule.
  const imports = new Map();
  for (const stmt of edit.statements.filter(ts.isImportDeclaration)) {
    for (const spec of stmt.importClause?.namedBindings?.elements ?? []) {
      imports.set(spec.name.text,[stmt.moduleSpecifier.text,(spec.propertyName ?? spec.name).text]);
    }
  }
  assert.equal(compact(decl(body,"ops").initializer),"options?.operations??defaultEditOperations");
  const adapters = decl(edit,"defaultEditOperations").initializer.properties;
  const alternatives = adapters.map(prop => {
    const {name,initializer:fn} = prop;
    assert.ok(ts.isArrowFunction(fn) && ts.isCallExpression(fn.body));
    const call = fn.body;
    const binding = imports.get(text(call.expression));
    assert.equal(binding?.[0],"fs/promises");
    const local = fn.parameters.map(param => text(param.name));
    const args = call.arguments.map(text);
    switch (binding[1]) {
      case "access": {
        assert.equal(name.text,"access");
        assert.deepEqual(local,["path"]);
        assert.equal(args.length,2);
        assert.equal(args[0],local[0]);
        const flags = call.arguments[1];
        assert.equal(flags.operatorToken.kind,ts.SyntaxKind.BarToken);
        const modes = [flags.left,flags.right].map(flag => {
          assert.deepEqual(imports.get(text(flag.expression)),["fs","constants"]);
          assert.ok(["R_OK","W_OK"].includes(flag.name.text));
          return JSON.stringify(flag.name.text);
        });
        return "  | .access p => .access p ["+modes.join(",")+"]";
      }
      case "readFile":
        assert.equal(name.text,"readFile");
        assert.deepEqual(local,["path"]);
        assert.deepEqual(args,local);
        return "  | .read p => .readFile p";
      case "writeFile":
        assert.equal(name.text,"writeFile");
        assert.deepEqual(local,["path","content"]);
        assert.deepEqual(args.slice(0,2),local);
        assert.equal(args.length,3);
        assert.ok(ts.isStringLiteral(call.arguments[2]));
        return "  | .write p data => .writeFile p data "+JSON.stringify(call.arguments[2].text);
      default: throw Error("unsupported stock edit adapter "+binding[1]);
    }
  });
  fs.writeFileSync(path.join(out,"PiEditNodeAdapters.lean"),[
    "import PiEditAuthority","namespace HarnessSecurity.PiEditNodeAdapters",
    "inductive Event", "  | realpath (p : String)", "  | access (p : String) (flags : List String)",
    "  | readFile (p : String)", "  | writeFile (p : String) (data : PiEditSplice.Units) (encoding : String)",
    "  deriving DecidableEq, BEq, Repr",
    "def lower : PiEditAuthority.Request → Event",...alternatives,"end HarnessSecurity.PiEditNodeAdapters"
  ].join("\n")+"\n");
  const overlap=only(decl(diff,"applyEditsToNormalizedContent"),n=>ts.isIfStatement(n)&&text(n.expression).startsWith("previous.matchIndex +"));
  const projection=[
    "function peOverlap(start: number, size: number, next: number): boolean { return "+text(overlap.expression)
      .replace("previous.matchIndex","start").replace("previous.matchLength","size").replace("current.matchIndex","next")+"; }",
    "function peSeam(endsWithCr: boolean, startsWithLf: boolean): boolean { return "+text(seam.expression).replace('part[0] === "\\n"',"startsWithLf")+"; }"
  ];
  fs.writeFileSync(path.join(out,"PiEditSpliceProgram.ts"),projection.join("\n")+"\n");
};
