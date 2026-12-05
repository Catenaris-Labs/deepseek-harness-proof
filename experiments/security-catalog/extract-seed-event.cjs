// Extract the rejecting expressions. JSON field access, iteration and JS Number
// observations are supplied by SeedEvent.lean for materialized V4 records.
const assert=require("node:assert/strict");
module.exports=function({dsh,ts,decl,only}){
  const session=dsh("core/session/src/index.ts"), surface=dsh("core/session/src/surface.ts");
  const envelope=decl(session,"assertSessionEventEnvelope"), llm=decl(session,"assertCurrentLlmShape");
  const settlement=decl(session,"assertAssistantSettlementShape"), defaults=decl(session,"assertAdapterDefaults");
  const data=decl(surface,"validateSessionEventData");
  const compact=n=>n.getText().replace(/\s/gu,"");
  function bad(tree,why){
    return only(tree,n=>ts.isIfStatement(n)&&(ts.isThrowStatement(n.thenStatement)||
      n.thenStatement.statements?.length===1&&ts.isThrowStatement(n.thenStatement.statements[0]))&&
      n.thenStatement.getText().includes(why)).expression;
  }
  function emit(name,expr,pairs){
    let raw=expr.getText();
    for(const [from,to] of pairs){assert.ok(raw.includes(from),from);raw=raw.replaceAll(from,to);}
    const params=[...new Set(pairs.map(p=>p[1].replace(/^!/u,"")))];
    return "function "+name+"("+params.map(n=>n+": boolean").join(", ")+"): boolean { return "+raw+"; }";
  }
  const scalar=x=>[["typeof "+x+" !== 'number'","!"+x+"Number"],["Number.isSafeInteger("+x+")",x+"Safe"]];
  const position=x=>[...scalar(x),[x+" < 0",x+"Negative"],["Object.is("+x+", -0)",x+"MinusZero"]];
  const keys=only(envelope,n=>ts.isForInStatement(n)).statement.statements[0].caseBlock.clauses;
  assert.ok(ts.isDefaultClause(keys.at(-1))&&ts.isThrowStatement(keys.at(-1).statements[0]));
  assert.ok(keys.slice(0,-1).every(c=>ts.isCaseClause(c)&&ts.isStringLiteral(c.expression)&&c.statements.every(ts.isBreakStatement)));
  const allowed=decl(session,"allowedAdapterKeys").initializer.arguments[0].elements.map(n=>n.text);
  function oneOf(name,values){return "function "+name+"(key: string): boolean { return "+values.map(k=>"key === "+JSON.stringify(k)).join(" || ")+"; }";}
  const guard=only(envelope,n=>ts.isIfStatement(n)&&n.expression.getText().includes("Number.isSafeInteger(seq)")).expression;
  const ctor=only(only(session,n=>ts.isClassDeclaration(n)&&n.name?.text==="Session"),ts.isConstructorDeclaration);
  const seq=bad(ctor,"seed must be contiguous");
  const dispatch=only(envelope,n=>ts.isSwitchStatement(n)&&n.expression.getText()==="type").caseBlock.clauses.map(c=>c.expression.text);
  for(const key of ["request/header","assistant/attempt","assistant/message"])assert.ok(dispatch.includes(key));
  const q=compact(llm);
  for(const branch of ["if(event['type']==='request/header')","if(!hasProviderModel(config))","assertAdapterDefaults(headerRecord['adapterDefaults'],configRecord,index)",
    "if(type==='assistant/attempt'){assertAssistantSettlementShape(record,type,index)","if(type==='assistant/message'){assertAssistantSettlementShape(record,type,index)"])
    assert.ok(q.includes(branch),branch);
  const schema=compact(data);
  for(const branch of ["if(event.type==='request/header')","if(!isRecord(data))","if(!isRecord(header))","if(Object.hasOwn(header,'system'))",
    "if(Array.isArray(header['tools'])&&header['tools'].length===0)","if(isRecord(defaults)&&Object.keys(defaults).length===0)"])
    assert.ok(schema.includes(branch),branch);
  assert.ok(compact(defaults).includes("if(value===undefined)return"));
  const reason=bad(llm,"invalid reason`").getText();
  const defGuard=only(defaults,n=>ts.isIfStatement(n)&&n.expression.getText().includes("Object.keys(defaults)")).expression;
  return [oneOf("seKey",keys.slice(0,-1).map(c=>c.expression.text)),oneOf("seAdapterKey",allowed),
    "function seWrongIndex(seq: number, index: number): boolean { return "+seq.getText().replace("snapshot.seq","seq")+"; }",
    "function seBadReason(reason: string): boolean { return "+reason+"; }",
    emit("seBadEnvelope",guard,[["typeof type !== 'string'","!textTag"],...position("seq"),...scalar("time"),
      ["event['data'] === undefined","!hasData"],["event['ignorable'] !== undefined","hasIgnorable"],["event['ignorable'] !== true","!trueIgnorable"]]),
    emit("seBadSettlement",bad(settlement,"invalid settlement fields"),[...position("turn"),...position("step"),["Array.isArray(data?.['stream'])","streamArray"]]),
    emit("seBadEffort",bad(llm,"invalid reasoningEffort"),[["reasoningEffort !== undefined","present"],["typeof reasoningEffort !== 'string'","!text"],["reasoningEffort.length === 0","empty"]]),
    emit("seBadSeries",bad(llm,"invalid startsSeries"),[["record?.['startsSeries'] !== undefined","present"],["record['startsSeries'] !== true","!enabled"]]),
    emit("seBadDefaults",defGuard,[["Object.keys(defaults).some(key => !allowedAdapterKeys.has(key))","unknownKey"],
      ["Object.values(defaults).some(marker => marker !== true)","badMarker"],["defaults['reasoningEffort'] === true","effort"],
      ["config['reasoningEffort'] === undefined","!hasEffort"],["defaults['maxTokens'] === true","tokens"],["config['maxTokens'] === undefined","!hasTokens"]])].join("\n")+"\n";
};
