// Project the interactive option objects, including their guards, labels,
// ordered update paths and nullable decisions from the pinned Pi source.
const assert=require("node:assert/strict");
module.exports=function({ts,pi,decl,only,call,field,write}) {
  const trust=pi("coding-agent/src/core/trust-manager.ts"),prompt=pi("coding-agent/src/core/project-trust.ts");
  const option=decl(trust,"getProjectTrustOptions"),compact=n=>n.getText().replace(/\s+/gu,"");
  const init=decl(option,"trustOptions").initializer.elements;
  const cases=Array.from(init,obj=>({obj,guard:"true"}));
  for(const stmt of option.body.statements){
    const guarded=ts.isIfStatement(stmt);
    const node=guarded?stmt.thenStatement:stmt;
    if(node.getText().includes("trustOptions.push(")){
      const guard=guarded?compact(stmt.expression):"true";
      assert.ok(["true","parentPath!==undefined","options?.includeSessionOnly"].includes(guard));
      cases.push({obj:call(node,"trustOptions.push").arguments[0],
        guard:guard==="parentPath!==undefined"?"hasParent":guard==="true"?"true":"sessionOnly"});
    }
  }
  function label(n) {
    if(ts.isStringLiteral(n))return JSON.stringify(n.text);
    assert.ok(ts.isTemplateExpression(n)&&n.templateSpans.length===1);
    const [part]=n.templateSpans;assert.equal(part.expression.getText(),"parentPath");
    return JSON.stringify(n.head.text)+" + parentPath + "+JSON.stringify(part.literal.text);
  }
  const emit=(name,type,project,fallback)=>"function "+name+"(selected: string, parentPath: string, hasParent: boolean, sessionOnly: boolean): "+type+" { return "+
    cases.map(({obj,guard})=>"("+guard+" && selected === ("+label(field(obj,"label"))+")) ? "+project(obj)+" : ").join("")+fallback+"; }";
  const output=[emit("ptUpdates","string[]",obj=>JSON.stringify(Array.from(field(obj,"updates").elements,u=>{
    const path=field(u,"path").getText(),v=field(u,"decision").getText();
    assert.ok(["trustPath","parentPath"].includes(path)&&["true","false","null"].includes(v));
    return (path==="trustPath"?"cwd":"parent")+"."+v;
  })),"[]"),emit("ptChoice","string",obj=>JSON.stringify(field(obj,"trusted").getText()),'"unknown"')];
  const set=decl(trust,"setMany"),loop=only(set,n=>ts.isForOfStatement(n)&&compact(n.expression)==="decisions");
  assert.equal(compact(loop.statement.statements[0]),"constkey=normalizeCwd(path);");
  assert.equal(compact(loop.statement.statements[1]),"for(constexistingKeyoffindTrustFileKeys(data,key)){deletedata[existingKey];}");
  const assign=loop.statement.statements[2];
  assert.equal(compact(assign.thenStatement),"{data[key]=decision;}");
  assert.equal(compact(assign.expression),"decision!==null");
  output.push("function ptKeep(isNull: boolean): boolean { return !isNull; }");
  const transaction=call(set,"withTrustFileLock");
  assert.ok(call(transaction,"readTrustFile").pos<loop.pos && loop.end<=call(transaction,"writeTrustFile").pos);
  assert.equal(compact(call(decl(trust,"writeTrustFile"),"Object.keys(data).sort")),"Object.keys(data).sort()");
  assert.equal(compact(call(decl(trust,"getEntry"),"findNearestTrustEntry")),"findNearestTrustEntry(data,cwd)");
  assert.equal(compact(call(decl(prompt,"saveProjectTrustPromptResult"),"trustStore.setMany")),"trustStore.setMany(result.updates)");
  assert.equal(compact(call(decl(prompt,"selectProjectTrustOption"),"options.find").arguments[0]),"(option)=>option.label===selected");
  write(output.join("\n")+"\n");
};
