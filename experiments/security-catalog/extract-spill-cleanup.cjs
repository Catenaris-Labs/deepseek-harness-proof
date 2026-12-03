// The translated predicates consume observations from lstat, realpath and readdir.
const assert=require("node:assert/strict");
module.exports=({ts,dsh,decl,only,base,write})=>{
  const tree=dsh("spill/spill-local/src/cleanup.ts"), local=dsh("spill/spill-local/src/index.ts");
  const store=dsh("spill/spill-local/src/store.ts");
  const trusted=decl(tree,"isTrustedDirectory"), ancestors=decl(tree,"hasProtectedAncestors"),
    session=decl(tree,"sweepSessionDir"), sweep=decl(tree,"sweepSpillRoots"), resolve=decl(tree,"resolveRoot");
  const lines=[];
  const fn=(n,args,ty,expr)=>lines.push("function "+n+"("+args+"): "+ty+" { return "+expr+"; }");
  const n=(name,num)=>fn(name,"","number",String(num));
  const compact=node=>node.getText().replace(/\s+/g,"");
  const check=(node,...parts)=>parts.forEach(p=>assert.ok(compact(node).includes(p),p));
  const conditional=(node,needle)=>only(node,x=>ts.isIfStatement(x)&&x.expression.getText().includes(needle)).expression;
  const guards=trusted.body.statements.filter(ts.isIfStatement);
  const fallback=guards[1].expression.getText().replace("process.platform","platform").replace("process.geteuid === undefined","!euidKnown");
  fn("scFallback","platform: string, euidKnown: boolean","boolean",fallback);
  const mask=only(trusted,x=>ts.isBinaryExpression(x)&&x.operatorToken.kind===ts.SyntaxKind.AmpersandToken);
  n("scWriteMask",Number(mask.right.getText()));
  const policy=trusted.body.statements.at(-1).expression.getText().replace("stats.uid","owner").replace("process.geteuid()","uid")
    .replace("("+mask.getText()+")","writeBits");
  fn("scOwnerMode","owner: number, uid: number, writeBits: number","boolean",policy);
  const sticky=only(decl(ancestors,"sticky"),x=>ts.isBinaryExpression(x)&&x.operatorToken.kind===ts.SyntaxKind.AmpersandToken);
  n("scStickyMask",Number(sticky.right.getText()));
  const bad=conditional(ancestors,"!sticky").getText();
  const wrong=conditional(ancestors,"childStats.uid").getText().replace("childStats.uid","childUid");
  fn("scParentOK","writableByOthers: boolean, sticky: boolean, childUid: number, currentUid: number","boolean","!("+bad+") && !("+wrong+")");
  fn("scKeepTime","mtime: number, cutoff: number","boolean",conditional(session,"mtimeMs").getText().replace("stats.mtimeMs","mtime").replace("cutoffMs","cutoff"));
  const days=only(local,x=>ts.isCallExpression(x)&&x.expression.getText().endsWith(".default")&&x.arguments[0]?.getText()==="30");
  assert.ok(base.includes("name: '@deepseek-ai/dsh-spill-local'"));n("scDays",Number(days.arguments[0].getText()));
  fn("scEnabled","days: number","boolean",conditional(local,"this.config.cleanupPeriodDays > 0").getText().replace("this.config.cleanupPeriodDays","days"));
  fn("scCutoff","now: number, days: number","number",decl(decl(local,"runCleanup"),"cutoffMs").initializer.getText()
    .replace("Date.now()","now").replace("this.config.cleanupPeriodDays","days").replace("MS_PER_DAY","("+decl(local,"MS_PER_DAY").initializer.getText()+")"));
  const defaultExpr=decl(tree,"DEFAULT_ROOT_RE").initializer.arguments[0];
  const prefix=decl(store,"DEFAULT_ROOT_PREFIX").initializer.text;
  assert.equal(defaultExpr.head.text,"^");assert.equal(defaultExpr.templateSpans[0].expression.getText(),"DEFAULT_ROOT_PREFIX");
  function pattern(label,pattern) {
    const match=/^\^([a-z-]+)\[([A-Za-z0-9-]+)\]\{([0-9]+)\}\$$/.exec(pattern);
    assert.ok(match,pattern);
    fn("sc"+label+"Prefix","","string",JSON.stringify(match[1]));n("sc"+label+"Size",Number(match[3]));
    const ranges=match[2].match(/[A-Za-z0-9]-[A-Za-z0-9]/g);
    assert.equal(ranges.join(""),match[2]);
    fn("sc"+label+"Char","code: number","boolean",ranges.map(v=>"("+v.charCodeAt(0)+" <= code && code <= "+v.charCodeAt(2)+")").join(" || "));
  }
  pattern("Root","^"+prefix+defaultExpr.templateSpans[0].literal.text);
  pattern("Session",decl(tree,"SESSION_DIR_RE").initializer.getText().slice(1,-1));
  const merge=only(sweep,x=>ts.isPropertyAssignment(x)&&x.name.getText()==="pruneWhenEmpty").initializer;
  fn("scMergePrune","previous: boolean, candidate: boolean","boolean",merge.getText().replace("(existing?.pruneWhenEmpty ?? true)","previous").replace("candidate.pruneWhenEmpty","candidate"));
  check(resolve,"if(initial.isSymbolicLink())","if(!allowSymlink)returnundefined","elseif(!isTrustedDirectory(initial))",
    "canonical=awaitrealpath(path)","stats=awaitlstat(canonical)","protectedAncestors=awaithasProtectedAncestors(canonical)",
    "if(!isTrustedDirectory(stats)||!protectedAncestors)","identity:rootIdentity(canonical,stats)");
  check(session,"letremaining=names.length","if(!stats.isFile())continue","awaitunlinkIdempotent(path,warn)","remaining--","returnremaining===0");
  check(sweep,"resolveRoot(candidate.path,false,warn)","if(!SESSION_DIR_RE.test(name))","if(!isTrustedDirectory(stats))",
    "awaitsweepSessionDir(dir,cutoffMs,warn)","awaitrmdir(dir)","if(root.pruneWhenEmpty&&rootEmptiable)");
  check(decl(tree,"gatherSweepRoots"),"resolveRoot(activeRoot,true,warn)","pruneWhenEmpty:true","pruneWhenEmpty:false");
  write(lines.join("\n")+"\n");
};
