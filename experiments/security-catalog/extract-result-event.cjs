// The batch creates the payload and surface intent; Session adds the physical
// sequence and timestamp. The start takes neither surface option.
module.exports = ({ts,dsh,decl,only,call}) => {
  const assert=require("node:assert/strict");
  const tree=dsh("core/tools/src/batch.ts"), session=dsh("core/session/src/index.ts");
  const settlement=only(tree,n=>ts.isClassDeclaration(n)&&n.name?.text==="BatchSettlement");
  const start=call(decl(settlement,"start"),"agent!.session.append");
  assert.equal(start.arguments.length,2);
  const tag=node=>JSON.stringify(node.text);
  const fields=start.arguments[1].properties.map(p=>{
    const lookup={"turn":"turn","step":"step","block.id":"id","block.name":"name","block.arguments":"raw"};
    const term=lookup[(p.initializer??p.name).getText()];
    assert.ok(term);
    return "("+tag(p.name)+",toJson "+term+")";
  });
  const end=call(decl(settlement,"commit"),"agent!.session.append");
  const [op,ref]=end.arguments[2].properties;
  assert.equal(ref.initializer.getText(),"[callSeq!]");
  const event=call(decl(session,"createAppendEvent"),"deepFreeze").arguments[0].expression;
  const values={"type":"toJson kind","seq":"toJson seq","Date.now()":"toJson time","data":"data"};
  const props=event.properties.filter(p=>!ts.isSpreadAssignment(p)).map(p=>{
    const v=values[(p.initializer??p.name).getText()];assert.ok(v);
    return "("+tag(p.name)+","+v+")";
  });
  assert.equal(event.properties.at(-1).getText(),"...surface");
  const snapshot=decl(session,"snapshotAppend");
  const surface=decl(snapshot,"surface").initializer.arguments[0].properties;
  assert.deepEqual(surface.map(p=>p.getText().replace(/\s/g,"")),["...sourceEventSeqs===undefined?{}:{sourceEventSeqs}","...surfaceOp===undefined?{}:{surfaceOp}"]);
  return ["import Lean.Data.Json","namespace HarnessSecurity.ResultEventFields","open Lean",
    "def startTag := "+tag(start.arguments[0]),"def endTag := "+tag(end.arguments[0]),
    "def callData (turn step : Nat) (id name raw : String) := Json.mkObj ["+fields.join(",")+"]",
    "def envelope (kind : String) (seq time : Nat) (data : Json) (refs : Option (List Nat)) := Json.mkObj (["+
      props.join(",")+"] ++ (refs.toList.flatMap fun xs => [("+tag(ref.name)+",toJson xs),("+tag(op.name)+",toJson "+tag(op.initializer)+")]))",
    "end HarnessSecurity.ResultEventFields",""].join("\n");
};
