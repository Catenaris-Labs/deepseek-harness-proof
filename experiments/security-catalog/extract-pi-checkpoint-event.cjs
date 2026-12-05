// Extract the same post-append protocol from the manual and automatic callers.
module.exports = ({ts,agent,sessions,only,lower,program,layout}) => {
  const assert=require("node:assert/strict");
  const method=(tree,name)=>only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name);
  const call=(tree,name)=>only(tree,n=>ts.isCallExpression(n)&&n.expression.getText()===name);
  const literal=(node)=>Object.fromEntries(node.properties.filter(p=>p.name).map(p=>[p.name.getText(),(p.initializer??p.name).getText()]));
  function payload(node) {
    assert.ok(node.properties.every(p=>ts.isPropertyAssignment(p)||ts.isShorthandPropertyAssignment(p)));
    return literal(node);
  }
  const object=(fn,test)=>only(fn,n=>ts.isObjectLiteralExpression(n)&&test(literal(n)));
  const get=call(method(sessions,"getEntries"),"this.fileEntries.filter").arguments[0].body;
  const definitions=[], predicates=[];
  function fields(name,args,bindings,payload) {
    const parts=Object.entries(payload).map(([key,expr])=>{
      const lean=bindings[expr];
      assert.notEqual(lean,undefined,expr);
      return lean.startsWith("?") ? lean.slice(1)+'.toList.map (fun v => ('+JSON.stringify(key)+',v))' :
        '[('+JSON.stringify(key)+','+lean+')]';
    });
    definitions.push("def "+name+" "+args+" : Json := Json.mkObj ("+parts.map(x=>"("+x+")").join(" ++ ")+")");
  }
  for(const [kind,name] of [["manual","compact"],["auto","_runAutoCompaction"]]){
    const fn=method(agent,name), search=call(fn,"newEntries.find"), entries=call(fn,"this.sessionManager.getEntries");
    const append=call(fn,"this.sessionManager.appendCompaction");
    assert.deepEqual(append.arguments.map(x=>x.getText()),["summary","firstKeptEntryId","tokensBefore","details","fromExtension","usage"]);
    assert.ok(append.end < entries.pos && entries.end < search.pos);
    assert.equal(entries.parent.name.getText(),"newEntries");
    const refresh=call(fn,"this._refreshFinalizedContext"), estimate=call(fn,"estimateMessagesTokens");
    assert.equal(estimate.arguments[0].getText(),"this.sessionManager.buildSessionProjection().messages");
    assert.ok(entries.end<refresh.pos && refresh.end<estimate.pos && estimate.end<search.pos);
    const guard=search.arguments[0].body;
    predicates.push(lower(guard,{"e.type":"tag","e.summary":"stored"}));
    const notification=object(fn,o=>o.type==='"session_compact"');
    const end=object(fn,o=>o.type==='"compaction_end"'&&o.aborted==="false");
    const resultName=literal(end).result;
    const result=only(fn,n=>ts.isVariableDeclaration(n)&&n.name.getText()===resultName);
    assert.ok(search.end<notification.pos && notification.end<result.pos && result.end<end.pos);
    assert.ok(ts.isAwaitExpression(notification.parent.parent));
    assert.equal(notification.parent.expression.getText(),"this._extensionRunner.emit");
    assert.equal(end.parent.expression.getText(),"this._emit");
    const guardStmt=only(fn,n=>ts.isIfStatement(n)&&n.expression.getText().includes("&& savedCompactionEntry"));
    assert.equal(guardStmt.expression.getText(),"this._extensionRunner && savedCompactionEntry");
    const routing=kind==="manual"?"":"(reason : String) (retry : Bool)";
    const bindings={'"manual"':'toJson "manual"',false:"toJson false",reason:"toJson reason",willRetry:"toJson retry",
      '"session_compact"':'toJson "session_compact"',savedCompactionEntry:"row",fromExtension:"toJson hook",
      '"compaction_end"':'toJson "compaction_end"',[resultName]:"result"};
    fields(kind+"Notice",routing+" (row : Json) (hook : Bool)",bindings,payload(notification));
    fields(kind+"Result","(summary kept : String) (before after : Nat) (details usage : Option Json)",
      {summary:"toJson summary",firstKeptEntryId:"toJson kept",tokensBefore:"toJson before",estimatedTokensAfter:"toJson after",usage:"?usage",details:"?details"},payload(result.initializer));
    fields(kind+"End",routing+" (result : Json)",bindings,payload(end));
  }
  assert.equal(predicates[0],predicates[1]);
  program("function peMatch(tag: string,stored: string,summary: string): boolean { return "+predicates[0]+"; }\n"+
    "function peVisible(tag: string): boolean { return "+lower(get,{"e.type":"tag"})+"; }\n");
  layout(["import Lean.Data.Json","namespace HarnessSecurity.PiCheckpointEventData","open Lean",...definitions,
    "end HarnessSecurity.PiCheckpointEventData",""].join("\n"));
};
