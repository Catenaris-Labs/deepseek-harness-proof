// Translate the default path's call order and the catch blocks' JSON fields.
module.exports = ({ts,agent,only,lower,program,layout})=>{
  const assert=require("node:assert/strict");
  const method=name=>only(agent,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name);
  const call=(tree,name)=>only(tree,n=>ts.isCallExpression(n)&&n.expression.getText()===name);
  const variable=(tree,name)=>only(tree,n=>ts.isVariableDeclaration(n)&&n.name.getText()===name);
  const lines=["import Lean.Data.Json","namespace HarnessSecurity.PiFailureData","open Lean",
    "inductive Stage | start | prepare | generate | checkSignal | append | snapshot | refresh | estimate deriving DecidableEq, BEq, Repr"];
  const guards=[];
  const helper=method("_emitSessionCompactFailed");
  assert.equal(call(helper,"this._extensionRunner.hasHandlers").arguments[0].text,"session_compact_failed");
  const wrapper=call(helper,"this._extensionRunner.emit").arguments[0].properties;
  assert.equal(wrapper.length,2);
  assert.equal(wrapper[0].name.text,"type");
  assert.ok(ts.isSpreadAssignment(wrapper[1])&&wrapper[1].expression.getText()==="event");
  const failureType=wrapper[0].initializer.text;
  for(const [mode,name] of [["manual","compact"],["auto","_runAutoCompaction"]]){
    const fn=method(name), handler=only(fn,ts.isCatchClause),body=handler.block;
    const append=call(fn,"this.sessionManager.appendCompaction");
    const guard=append.parent.parent.statements[append.parent.parent.statements.indexOf(append.parent)-1];
    assert.ok(guard.getText().includes(mode==="manual"?"this._compactionAbortController.signal.aborted":"abortController.signal.throwIfAborted()"));
    const begin=mode==="manual"?only(fn,n=>ts.isCallExpression(n)&&n.expression.getText()==="this._emit"&&
      n.arguments[0].getText().includes('"compaction_start"')):only(fn,n=>ts.isBinaryExpression(n)&&n.getText()==="started = true");
    const schedule=[["start",begin],["prepare",call(fn,"prepareCompaction")],["generate",call(fn,"this._runDefaultCompaction")],
      ["checkSignal",guard],["append",append],["snapshot",call(fn,"this.sessionManager.getEntries")],
      ["refresh",call(fn,"this._refreshFinalizedContext")],["estimate",call(fn,"estimateMessagesTokens")]].sort((a,b)=>a[1].pos-b[1].pos);
    lines.push("def "+mode+"Path : List Stage := ["+schedule.map(([n])=>"."+n).join(",")+"]");
    const cancel=variable(body,"aborted").initializer;
    const signal=mode==="manual"?"this._compactionAbortController.signal.aborted":"abortController?.signal.aborted === true";
    guards.push("function cf"+(mode==="manual"?"Manual":"Auto")+"(signal: boolean,cancelled: boolean): boolean { return "+
      lower(cancel,{[signal]:"signal","cancelledByExtension":"cancelled"})+"; }");
    const error=variable(body,"errorMessage").initializer;
    assert.equal(error.condition.getText(),"aborted");
    assert.equal(error.whenTrue.getText(),"undefined");
    function prefix(t){
      assert.ok(ts.isTemplateExpression(t)&&t.templateSpans.length===1&&t.templateSpans[0].expression.getText()==="message"&&t.templateSpans[0].literal.text==="");
      return JSON.stringify(t.head.text)+" ++ message";
    }
    const expr=error.whenFalse;
    if(mode==="auto")assert.equal(expr.condition.getText(),'reason === "overflow"');
    lines.push("def "+mode+"Message "+(mode==="auto"?"(overflow : Bool) ":"")+"(message : String) := "+
      (mode==="manual"?prefix(expr):"if overflow then "+prefix(expr.whenTrue)+" else "+prefix(expr.whenFalse)));
    const end=call(body,"this._emit"), notify=call(body,"this._emitSessionCompactFailed");
    assert.ok(end.end<notify.pos&&ts.isAwaitExpression(notify.parent));
    if(mode==="auto")assert.equal(only(body,ts.isIfStatement).expression.getText(),"started");
    const env={'"compaction_end"':'toJson "compaction_end"','"manual"':'toJson "manual"',reason:"toJson reason",
      undefined:null,aborted:"toJson aborted",false:"toJson false",errorMessage:"?",fromExtension:"toJson hook"};
    for(const [kind,node] of [["End",end],["Notice",notify]]){
      const fields=kind==="Notice"?['[("type",toJson '+JSON.stringify(failureType)+')]']:[];
      for(const p of node.arguments[0].properties){
        const key=p.name.getText(),v=env[(p.initializer??p.name).getText()];
        assert.notEqual(v,undefined);
        if(v===null)continue;
        fields.push(v==="?"?'error.toList.map (fun s => ('+JSON.stringify(key)+',toJson s))':'[('+JSON.stringify(key)+','+v+')]');
      }
      const args=(mode==="auto"?"(reason : String) ":"")+"(aborted : Bool) (error : Option String)"+(kind==="Notice"?" (hook : Bool)":"");
      lines.push("def "+mode+kind+" "+args+" : Json := Json.mkObj ("+fields.map(f=>"("+f+")").join(" ++ ")+")");
    }
  }
  program(guards.join("\n")+"\n");
  layout([...lines,"end HarnessSecurity.PiFailureData",""].join("\n"));
};
