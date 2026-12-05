// Lower every forwarded event and the complete small reader language in the
// pinned allowlist. Reject unknown reader or mode shapes when updating upstream.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
module.exports=function extract(compiler,root,out){
  const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {file}=require("./source-fixture.cjs")(compiler,root);
  const source=file("api/remotes/src/remote-events.ts");
  let arr=decl(source,"API_REMOTE_FORWARDED_EVENTS").initializer;
  while(ts.isAsExpression(arr)||ts.isSatisfiesExpression(arr))arr=arr.expression;
  assert.ok(ts.isArrayLiteralExpression(arr));
  const q=JSON.stringify, seen=new Set();
  function row(e){
    const props=Object.fromEntries(e.properties.map(p=>[p.name.getText(),p.initializer]));
    assert.deepEqual(Object.keys(props),props.resources?["event","mode","resources"]:["event","mode"]);
    const name=props.event.text;
    assert.equal(typeof name,"string");assert.ok(!seen.has(name));seen.add(name);
    let mode;
    if(props.mode.text==="waterfall"){assert.ok(!props.resources);mode=".waterfall";}
    else{
      assert.equal(props.mode.text,"emit");mode=".global";
      if(props.resources){
        const [field]=props.resources.properties;assert.equal(props.resources.properties.length,1);
        const f=field.initializer;assert.ok(ts.isArrowFunction(f));assert.equal(f.parameters.length,1);
        const arg=f.parameters[0].name.getText();
        if(ts.isIdentifier(f.body)){assert.equal(f.body.text,arg);mode=".first "+q(field.name.getText());}
        else {assert.ok(ts.isPropertyAccessExpression(f.body));assert.equal(f.body.expression.getText(),arg);
          mode=".field "+q(field.name.getText())+" "+q(f.body.name.text);}
      }
    }
    return "("+q(name)+","+mode+")";
  }
  const cred=file("credentials/credentials/src/index.ts"),local=file("credentials/credentials-local/src/index.ts");
  function channel(method){
    const call=only(decl(cred,method),n=>ts.isCallExpression(n)&&n.expression.getText()==="this.fanOut");
    assert.equal(call.arguments.length,2);
    assert.equal(call.arguments[1].getText(),decl(cred,method).parameters[0].name.getText());
    return q(call.arguments[0].text);
  }
  const fan=decl(cred,"fanOut"),invoke=only(fan,n=>ts.isCallExpression(n)&&n.expression.getText()==="listener");
  assert.deepEqual(invoke.arguments.map(x=>x.getText()),["subject"]);
  const compact=n=>n.getText().replace(/\s+/g,"");
  const body=decl(local,"reconcileFromDisk").body.statements;
  assert.deepEqual(body.slice(-2).map(compact),["for(constrefofchangedRefs)this.notifyUpdated(ref)",
    "for(constkeyofchangedRecords)this.notifyRecordUpdated(key)"]);
  const changes = [
    ["changedRefs", "prev.get(key)===next.get(key)", "credentialRef"],
    ["changedRecords", "sameJsonValue(prev.get(key),next.get(key))", "parseCredentialKey"]
  ];
  for(const [method,comparison,parseKey] of changes){
    const loop=only(only(local,n=>ts.isMethodDeclaration(n)&&n.name.getText()===method),ts.isForOfStatement);
    assert.equal(compact(loop.expression),"newSet([...prev.keys(),...next.keys()])");
    assert.equal(compact(loop.statement.statements[0].expression),comparison);
    assert.ok(ts.isContinueStatement(loop.statement.statements[0].thenStatement));
    assert.equal(loop.statement.statements.length,2);
    assert.equal(compact(loop.statement.statements[1]),"changed.push("+parseKey+"(key))");
  }
  fs.writeFileSync(path.join(out,"StockEventData.lean"),[
    "import EventFeed","namespace HarnessSecurity.StockEventData",
    "inductive Mode | waterfall | global | first (kind : String) | field (kind key : String) deriving DecidableEq, Repr",
    "def catalog : List (String × Mode) := [\n  "+arr.elements.map(row).join(",\n  ")+"]",
    "def refName := "+channel("notifyUpdated"),"def recordName := "+channel("notifyRecordUpdated"),"end HarnessSecurity.StockEventData",""].join("\n"));
};
