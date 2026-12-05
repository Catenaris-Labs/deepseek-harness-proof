const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
module.exports=function extract(compiler,pi,out){
  const {ts,parse,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const file="packages/coding-agent/src/core/tools/edit-diff.ts";
  const bytes=fs.readFileSync(path.join(pi,file));
  assert.equal(require("node:crypto").createHash("sha256").update(bytes).digest("hex"),require("./sources.json")["pi:"+file]);
  const src=parse(bytes.toString()),plan=decl(src,"applyEditsToNormalizedContent");
  const text=n=>n.getText(),compact=n=>text(n).replace(/\s+/g,"");
  const call=(n,name)=>only(n,s=>ts.isCallExpression(s)&&s.expression.getText()===name);
  const first=decl(src,"fuzzyFindText");
  assert.deepEqual(["exactIndex","fuzzyIndex"].map(k=>text(decl(first,k).initializer)),["content.indexOf(oldText)","fuzzyContent.indexOf(fuzzyOldText)"]);
  const hits=decl(src,"countOccurrences");
  assert.equal(compact(hits.body.statements.at(-1).expression),"fuzzyContent.split(fuzzyOldText).length-1");
  assert.equal(compact(decl(plan,"replacementBaseContent").initializer),"usedFuzzyMatch?normalizeForFuzzyMatch(normalizedContent):normalizedContent");
  assert.equal(compact(call(plan,"matchedEdits.sort").arguments[0].body),"a.matchIndex-b.matchIndex");
  const wide=decl(src,"widenReplacementsToLines"),check=(node,test)=>only(node,n=>ts.isIfStatement(n)&&test(text(n.expression))).expression;
  const dup=check(plan,s=>s.startsWith("occurrences >"));
  const merge=check(wide,s=>s.startsWith("current &&")).right;
  const range=decl(src,"getReplacementLineRange"),group=call(wide,"groups.map").arguments[0].body;
  assert.equal(compact(check(range,t=>t.includes("replacementStart >="))),"replacementStart>=line.start&&replacementStart<line.end");
  assert.equal(compact(only(range,ts.isWhileStatement).expression),"endLine<lines.length&&lines[endLine].end<replacementEnd");
  assert.equal(compact(decl(wide,"sortedReplacements").initializer),"[...replacements].sort((a,b)=>a.matchIndex-b.matchIndex)");
  assert.equal(compact(call(wide,"Math.max")),"Math.max(current.endLine,range.endLine)");
  assert.equal(compact(call(group,"applyReplacements")),"applyReplacements(baseContent.slice(groupStartOffset,groupEndOffset),group.replacements,groupStartOffset,)");
  assert.equal(compact(decl(group,"originalStart").initializer),"originalLines[group.startLine].start");
  assert.equal(compact(decl(plan,"newContent").initializer),"applyReplacements(baseContent,replacements)");
  assert.equal(compact(decl(plan,"replacements").initializer),"usedFuzzyMatch?widenReplacementsToLines(normalizedContent,replacementBaseContent,matchedEdits):matchedEdits");
  const norm=decl(src,"normalizeForFuzzyMatch");
  assert.ok(compact(norm).includes('.normalize("NFKC")'));
  assert.ok(compact(norm).includes('.split("\\n").map((line)=>line.trimEnd()).join("\\n")'));
  const mappings=[];
  function walk(n){
    if(ts.isCallExpression(n)&&n.expression.name?.text==="replace"){
      const [regex,to]=n.arguments;
      assert.equal(regex.kind,ts.SyntaxKind.RegularExpressionLiteral);assert.equal(to.text.length,1);
      const re=new RegExp(text(regex).slice(1,-2),"u");
      for(let i=0;i<=65535;i++)if(re.test(String.fromCharCode(i)))mappings.push([i,to.text.charCodeAt(0)]);
    }
    ts.forEachChild(n,walk);
  }
  walk(norm);assert.equal(new Set(mappings.map(([k])=>k)).size,mappings.length);
  fs.writeFileSync(path.join(out,"PiEditMatchData.lean"),"namespace HarnessSecurity.PiEditMatchData\ndef replacements : List (Nat × Nat) := ["+
    mappings.map(([k,v])=>"("+k+","+v+")").join(",")+"]\nend HarnessSecurity.PiEditMatchData\n");
  fs.writeFileSync(path.join(out,"PiEditMatchProgram.ts"),[
    "function emDuplicate(occurrences: number): boolean { return "+text(dup)+"; }",
    "function emMerge(start: number,end: number): boolean { return "+text(merge).replace("range.startLine","start").replace("current.endLine","end")+"; }"
  ].join("\n")+"\n");
};
