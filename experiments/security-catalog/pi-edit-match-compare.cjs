const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
module.exports=function compare(compiler,pi,out,diff){
  require("./extract-pi-edit-match.cjs")(compiler,pi,out);
  const {file,load}=require("./source-fixture.cjs")(compiler,pi);
  const {ts,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
  const tree=file("coding-agent/src/core/tools/edit-diff.ts");
  const fn=decl(tree,"applyEditsToNormalizedContent");
  const point=decl(fn,"baseContent").parent.parent.getStart()-fn.getStart();
  let capture;
  // Observe the actual intermediate array after sorting and overlap checking.
  const body=tree.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>{
    const original=n.getText();
    return n===fn ? original.slice(0,point)+"record(usedFuzzyMatch,matchedEdits);\n"+original.slice(point) : original;
  }).join("\n");
  const instrumented=load(body,"applyEditsToNormalizedContent",{record:(mode,rows)=>{capture={mode,rows};}});
  const defs=["import PiEditMatch","open HarnessSecurity.PiEditSplice HarnessSecurity.PiEditMatch",
    "private def view (r : Replacement) := (r.start,r.size,r.insert)",
    "private def decision (d : Decision) := (d.fuzzyBase,d.matched.map view,d.effective.map view,d.newContent)"];
  const list=xs=>"["+xs.join(",")+"]", units=s=>list(Array.from({length:s.length},(_,i)=>s.charCodeAt(i)));
  const triple=r=>"("+[r.matchIndex,r.matchLength,units(r.newText)].join(",")+")";
  const inputs=es=>list(es.map(e=>"⟨"+units(e.oldText)+","+units(e.newText)+"⟩"));
  const tests=[],unicode=new Map();
  let checks=0;
  function check(term,expected){tests.push("#guard ("+term+") == "+expected);checks++;}
  function include(s){
    // Only ECMAScript String.normalize is supplied to Lean. The other phases
    // (whitespace, punctuation, searching, grouping) run inside the model.
    for(let i=0;i<3;i++){unicode.set(s,s.normalize("NFKC"));s=diff.normalizeForFuzzyMatch(s);}
  }
  function record(raw,edits,result,written,settlement){
    const s=diff.normalizeToLF(raw);include(s);
    const es=edits.map(e=>({oldText:diff.normalizeToLF(e.oldText),newText:diff.normalizeToLF(e.newText)}));
    for(const e of es)include(e.oldText);

    const term="plan f "+units(s)+" "+inputs(edits);
    if(settlement){
      const {rel,bom,mode,actualWrite,message}=settlement,q=JSON.stringify;
      const call="(afterRead nfkc "+units(raw)+" "+units(bom)+" "+inputs(edits)+" "+q(rel)+" "+q(rel)+" "+
        [mode!=="diff-error",mode==="before",mode!=="write-error",mode==="after"].join(" ")+")";
      check(call+".notice",message===undefined?"none":"some "+q(message));
      check(call+".request",actualWrite===undefined?"none":"some ("+q(rel)+","+units(actualWrite)+")");
    }
    if(!result){check("("+term+").isNone","true");return;}
    capture=undefined;
    assert.deepEqual(instrumented(s,edits,"fixture.txt"),result);
    assert.ok(capture);
    check("("+term+").map decision","some ("+[capture.mode,list(capture.rows.map(triple)),list(result.replacements.map(triple)),units(result.newContent)].join(",")+")");
    if(written!==undefined){
      check("("+term+").bind (fun d => (gaps 0 d.effective).map (HarnessSecurity.PiEditSplice.written "+units(raw)+"))","some "+units(written));
    }
  }
  function finish(){
    const edit=(oldText,newText)=>({oldText,newText});
    const series=[
      ["Ａ tail  \nkeep\n“word” here\nlast",[edit('"word"',"WORDS"),edit("A","a")]],
      ["first ‘aa’ second ‘bb’\r\nnext\r\nend",[edit("'aa'","x"),edit("'bb'","y"),edit("next","N")]],
      ["\r\nname\r\nmore",[edit("name\nmore","a\r\nb")]],["ﬁsh\ntail",[edit("fish","dish")]],
      ["a\n\nb\n",[edit("a\n","a"),edit("b","b!")]],["abc",[edit("ab","x"),edit("bc","z")]],
      ["",[edit("a","z")]],["x",[edit("x","x")]],["x",[edit("","y")]],["old",[]]
    ];
    // Repeated line groups, adjacent groups, and UTF-16 offset changes
    // introduced by NFKC before later exact matches in the same batch.
    for(const sep of ["\n","\r\n","\r"]){
      const raw=["root","ﬁrst ‘one’ plus ‘two’","keep","Ａ and 🙂","tail"].join(sep);
      const atoms=[edit("'one'","ONE"),edit("'two'",""),edit("keep","keep!"),
        edit("A and 🙂","NEW\nLINE"),edit("ﬁrst","first"),edit("absent","X")];
      for(const a of atoms)for(const b of atoms)series.push([raw,[a,b]]);
      series.push([raw,[edit("'two'\nkeep","joined"),edit("A and 🙂","short")]]);
    }
    for(const s of ["abc abc","aaa","aaa\r\nfoo","🙂\nword","xx\n  ","ａｂ’\nend","\u0000\nＡ","\ud800a",""])
      for(const old of ["a","aa","abc","🙂","word","ab'","x"," ","\ud800","\n",""]){
        const v=diff.normalizeForFuzzyMatch(s),o=diff.normalizeForFuzzyMatch(old);include(s);include(old);
        check("f "+units(s),units(v));check("count "+units(v)+" "+units(o),String(diff.countOccurrences(s,old)));
        const got=diff.fuzzyFindText(s,old);
        check("findText f "+units(s)+" "+units(old),got.found?"some ⟨"+[got.index,got.matchLength,got.usedFuzzyMatch].join(",")+"⟩":"none");
        series.push([s,[edit(old,"changed")]]);
      }
    for(const [raw,edits] of series){
      let result;
      try{result=diff.applyEditsToNormalizedContent(diff.normalizeToLF(raw),edits,"fixture.txt");}
      catch(error){assert.ok(error instanceof Error);}
      record(raw,edits,result);
    }
    // Default is identity, supplying actual ICU results for the fixture inputs.
    defs.push("private def nfkc (s : Units) : Units := ("+list([...unicode].filter(([k,v])=>k!==v).map(([k,v])=>"("+units(k)+","+units(v)+")"))+
      " : List (Units × Units)).lookup s |>.getD s","private def f := fuzzy nfkc");
    fs.writeFileSync(path.join(out,"PiEditMatchObservations.lean"),defs.concat(tests).join("\n")+"\n");
    console.log("Pi edit matching and effective ranges:",checks,"source observations");
  }
  return {record,finish};
};
