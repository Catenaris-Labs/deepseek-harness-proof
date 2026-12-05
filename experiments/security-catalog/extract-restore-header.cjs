// Translate the control flow of the two pinned restore header validators.
// The bindings are observations of JavaScript values, implemented in RestoreHeader.lean.
const assert=require("node:assert/strict");
module.exports=function({dsh,ts,decl}){
  const tree=dsh("core/session/src/index.ts");
  const version=decl(dsh("core/session/src/types.ts"),"SESSION_FORMAT_VERSION").initializer;
  assert.ok(ts.isNumericLiteral(version));
  const compact=n=>n.getText().replace(/\s/gu,"");
  assert.equal(compact(decl(tree,"restoredHeader").initializer),
    "mode==='snapshot'?undefined:validateRestoredSessionHeader(id,header)");
  assert.equal(compact(decl(tree,"fromRestore").body),
    "{returnnewSession(id,seed,header,eventState,inheritedEventCount,projections,)}");
  const prepare=compact(decl(tree,"prepare"));
  assert.ok(prepare.includes("case'detached':case'shared-frozen':{constsession=Session.fromRestore(sessionId,options.seed,options.meta,options.inheritedEventCount,eventState,this.projections,)"));
  const resume=compact(decl(dsh("core/agent-loop/src/index.ts"),"resumeWith"));
  assert.ok(resume.includes("if(closers.length>0)awaithandle.append(closers)preparation=SessionPreparation.create(this.runtime.ctx.sessions.prepare(id,{seed:[...persisted,...closers],meta:structuredClone(handle.header),inheritedEventCount:handle.inheritedEventCount,eventState:coldRead.eventState,}))"));
  const atoms=new Map(Object.entries({
    "input === null":"nullInput", "input !== null":"!nullInput", "typeof input !== 'object'":"!objectInput",
    "typeof input === 'object'":"objectInput","Array.isArray(input)":"arrayInput",
    "prototype !== Object.prototype":"!ordinaryProto","prototype !== null":"!nullProto",
    "Object.hasOwn(record, 'seedLength')":"ownsSeedLength",
    "record.version !== SESSION_FORMAT_VERSION":"!matchingVersion","record.id !== id":"!matchingId",
    "typeof record.createdAt !== 'number'":"!numberTime","Number.isSafeInteger(record.createdAt)":"safeTime",
    "record.createdAt < 0":"negativeTime","record.cwd !== undefined":"hasCwd",
    "typeof record.cwd !== 'string'":"!stringCwd","isAbsolute(record.cwd)":"absoluteCwd",
    "record.parentSession !== undefined":"hasParent","typeof record.parentSession !== 'string'":"!stringParent",
    "typeof record.isSeeded !== 'boolean'":"!booleanSeeded","record.origin !== undefined":"hasOrigin",
    "record.origin !== 'subagent'":"!subagent","record.delegationDepth !== undefined":"hasDepth",
    "typeof record.delegationDepth !== 'number'":"!numberDepth","Number.isSafeInteger(record.delegationDepth)":"safeDepth",
    "record.delegationDepth < 0":"negativeDepth","record.agentPreset !== undefined":"hasPreset",
    "typeof record.agentPreset !== 'string'":"!stringPreset"
  }));
  function expression(node){
    const atom=atoms.get(node.getText());
    if(atom!==undefined) return atom;
    if(ts.isParenthesizedExpression(node)) return expression(node.expression);
    if(ts.isPrefixUnaryExpression(node)&&node.operator===ts.SyntaxKind.ExclamationToken) return "!("+expression(node.operand)+")";
    if(ts.isBinaryExpression(node)&&["&&","||"].includes(node.operatorToken.getText()))
      return "("+expression(node.left)+" "+node.operatorToken.getText()+" "+expression(node.right)+")";
    throw Error("untranslated header expression "+node.getText());
  }
  const checks=[];
  const labels=["Prototype","Shape","SeedLength","Version","Id","Time","CwdType","CwdAbsolute","Parent","Seeded","Origin","Depth","Preset"];
  function walk(node,path){
    if(ts.isBlock(node)) { for(const s of node.statements)walk(s,path); return; }
    if(ts.isIfStatement(node)&&!node.elseStatement) { walk(node.thenStatement,[...path,expression(node.expression)]); return; }
    if(ts.isThrowStatement(node)){
      assert.ok(ts.isNewExpression(node.expression)&&node.expression.expression.getText()==="Error");
      const predicate=path.map(p=>"("+p+")").join(" && ");
      const params=[...new Set(predicate.match(/[a-zA-Z][a-zA-Z0-9]*/gu))];
      checks.push({label:labels[checks.length],predicate,params}); return;
    }
    assert.ok(["const record = input as Record<string, unknown>","const prototype = Reflect.getPrototypeOf(input)",
      "return deepFreeze(record as unknown as SessionHeader)","return validateSessionHeader(id, input)"].includes(node.getText()),node.getText());
  }
  for(const name of ["validateRestoredSessionHeader","validateSessionHeader"])walk(decl(tree,name).body,[]);
  assert.equal(checks.length,labels.length);
  const bools=names=>names.map(n=>n+": boolean").join(", ");
  const gates=checks.map(({label,params,predicate})=>"function rh"+label+"("+bools(params)+"): boolean { return "+predicate+"; }");
  const first=labels.reduceRight((rest,label,i)=>"bad"+label+" ? "+(i+1)+" : "+rest,"0");
  return [...gates,"function rhFirst("+bools(labels.map(l=>"bad"+l))+"): number { return "+first+"; }",
    "function rhCurrentVersion(): number { return "+version.getText()+"; }"].join("\n")+"\n";
};
