// Translate the appendCompaction entry literal, failing on unfamiliar expressions.
module.exports = function checkpointLayout(ts, sessions, only) {
  const method = only(sessions,n=>ts.isMethodDeclaration(n) && n.name.getText()==="appendCompaction");
  const entry = only(method,n=>ts.isVariableDeclaration(n) && n.name.getText()==="entry").initializer;
  const value = {
    '"compaction"':'toJson "compaction"', id:"toJson id", "this.leafId":"toJson parent",
    timestamp:"toJson stamp", summary:"toJson summary", "firstKeptEntryId ?? id":"toJson (kept.getD id)",
    tokensBefore:"toJson tokens"
  };
  const optional = new Set(["details","usage","fromHook"]);
  const fields=entry.properties.map(p=>{
    if(ts.isSpreadAssignment(p)){
      const expected="systemMessage?{systemMessage:{...systemMessage,timestamp:newDate(timestamp).getTime()}}:{}";
      const text=p.expression.getText().replace(/\s+/g,"").replace(/^\((.*)\)$/,"$1");
      if(text!==expected) throw Error("Unknown checkpoint spread: "+text);
      return 'system.toList.map (fun m => ("systemMessage",m.setObjVal! "timestamp" millis))';
    }
    const key=p.name.getText(), rhs=p.initializer?.getText()??key;
    if(optional.has(rhs))return rhs+'.toList.map (fun x => ('+JSON.stringify(key)+',x))';
    if(!Object.hasOwn(value,rhs))throw Error("Unknown checkpoint value: "+rhs);
    return '[('+JSON.stringify(key)+','+value[rhs]+')]';
  });
  return ['import Lean.Data.Json','namespace HarnessSecurity.PiCheckpointRow','open Lean',
    'def make (id : String) (parent : Option String) (stamp summary : String) (kept : Option String)',
    '    (tokens : Nat) (details usage fromHook system : Option Json) (millis : Json) : Json :=',
    '  Json.mkObj ('+fields.map(s=>'('+s+')').join(' ++\n    ')+')','end HarnessSecurity.PiCheckpointRow',''].join('\n');
};
