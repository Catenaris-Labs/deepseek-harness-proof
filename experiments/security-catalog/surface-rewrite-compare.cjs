// The expected visible sequence order (including rejection) comes from stock foldSurface.
const assert = require("node:assert/strict");
const {jsonTerm} = require("./seed-event-compare.cjs");
const {literal,oracle} = require("./oracle.cjs");
const rows = events => events.map((e,seq) => ({...e,seq,time:0}));
function msg(role,text = role) {
  const source = {system:{kind:"system-prompt"},tool:{kind:"tool",callId:"slot"}}[role] ?? {kind:"user"};
  const m = {id:role,role,source,content:[{type:"text",text}]};
  if (role==="tool") Object.assign(m,{toolCallId:"slot",isError:false});
  return {type:role==="tool"?"tool/result":role+"/message",surfaceOp:"append",data:role==="user"?m:{message:m}};
}
function replace(event,startSeq,endSeq,sourceEventSeqs) {
  return {...event,surfaceOp:{op:"replace",startSeq,endSeq},sourceEventSeqs};
}
function* restoreCases() {
  const sys=msg("system"), user=msg("user"), tool=msg("tool"), edited=msg("tool","adjusted");
  const fixture = (events,expectedError) => ({events:rows(events),expectedError});
  yield fixture([sys,user,replace(msg("system","updated"),0,0,[0])]);
  yield fixture([sys,user,replace(user,0,0,[0])],/node 0 holds/);
  yield fixture([sys,user,replace(sys,0,1,[0,1])],/node 0 holds/);
  yield fixture([user,sys,replace(user,0,1,[0,1])]);
  yield fixture([user,tool,replace(edited,1,1,[0,1])]);
  yield fixture([tool,replace({...edited,data:{...edited.data,annotation:"changed"}},0,0,[0])],/only content/);
  yield fixture([user,replace(edited,0,0,[0])],/target a current tool/);
  yield fixture([tool,tool,replace(edited,0,1,[0,1])],/exactly one current/);
  yield fixture([user,tool,replace(user,1,1,[1])]);
  yield fixture([user,user,user,replace(user,0,1,[0,1]),replace(user,3,2,[2,3])]);
  yield fixture([user,user,replace(user,0,0,[0]),replace(user,0,1,[0,1])],/not found/);
  yield fixture([user,user,replace(user,1,0,[0,1])],/is after/);
  yield fixture([user,user,replace(user,0,1,[0])],/include every shadowed/);
  yield fixture([user,replace(user,0,0,[0,0])],/duplicates/);
  yield fixture([user,replace(user,0,0,[1])],/earlier events/);
  yield fixture([user,replace(user,0,0,[-0])],/safe integers/);
  yield fixture([user,replace(user,-0,0,[0])],/invalid replace/);
  yield fixture([user,replace(user,0,0,[])],/must not be empty/);
}
function contextTerm(events, projection) {
  const bounds=[], sources=[], callbacks=[];
  events.forEach((e,i)=>{
    if ([e.surfaceOp?.startSeq,e.surfaceOp?.endSeq].some(x=>Object.is(x,-0))) bounds.push(i);
    if (Array.isArray(e.sourceEventSeqs) && e.sourceEventSeqs.some(x=>Object.is(x,-0))) sources.push(i);
    if (projection && projection.type===e.type) callbacks.push(i);
  });
  const f = callbacks.length ? "fun i => if (["+callbacks+"] : List Nat).contains i then some "+projection.ok+" else none":"fun _ => none";
  return "(⟨["+bounds+"],["+sources+"],"+f+"⟩ : SurfaceRewrite.Context)";
}
function main(compiler,dsh,out) {
  const {foldSurface}=require("./session-format-fixture.cjs")(compiler,dsh);
  const defs=['open Lean SurfaceRewrite','private def json (s : String) := (Json.parse s).toOption.getD .null',
    'private def view (ctx : Context) (es : List Json) := ((runFrom ctx 0 [] es).map (fun ns => (ns.map Node.seq).toArray))'];
  const check=oracle(out,"SurfaceRewriteObservations","SurfaceRewrite",defs);
  const cases=[...restoreCases()];
  const user=msg("user"),sys=msg("system"),tool=msg("tool");
  for (const first of [user,sys,tool]) for (const next of [user,sys,tool]) {
    for (const [a,b,refs] of [[0,0,[0]],[0,1,[0,1]],[1,1,[1]],[1,0,[0,1]],[0,1,[1]]]) {
      cases.push({events:rows([first,user,replace(next,a,b,refs)])});
    }
  }
  const log={type:"session/title",data:{title:"fixture"}}, image={type:"image/offload",data:{}};
  for (const extra of [
    {op:"replace",startSeq:0,endSeq:0,other:1}, {op:"replace",startSeq:0.5,endSeq:0},
    {op:"replace",startSeq:1,endSeq:0},null,{},[],42
  ]) cases.push({events:rows([user,{...user,surfaceOp:extra}])});
  for (const refs of [null,{},[],[0.5],[-1],["0"],[2],[0,1]]) cases.push({events:rows([user,{...user,sourceEventSeqs:refs}])});
  cases.push({events:rows([sys,log,{...log,type:"external/example",ignorable:true,surfaceOp:123,sourceEventSeqs:null}])},
    {events:rows([sys,{...log,surfaceOp:"append"}])},{events:rows([sys,{...log,sourceEventSeqs:[]}])},
    {events:rows([sys,image])},{events:rows([sys,image]),projection:{type:image.type,ok:true}},
    {events:rows([sys,image]),projection:{type:image.type,ok:false}},
    {events:rows([sys,replace(user,0,0,[0])]),projection:{type:user.type,ok:true}},
    {events:rows([sys,replace(user,0,0,[1])]),projection:{type:user.type,ok:true}});
  for (const {events,expectedError,projection} of cases) {
    let nodes;
    try {
      const hooks=projection?[{type:projection.type,project(){if (!projection.ok) throw Error("fixture hook"); return new Map();}}]:[];
      nodes=foldSurface(events,hooks).nodes;
    } catch(error) {
      if (expectedError) assert.match(error.message,expectedError);
      else assert.ok(/surface|sourceEventSeqs|projection|fixture hook/i.test(error.message),error.message);
    }
    if (expectedError) assert.equal(nodes,undefined);
    const term="view "+contextTerm(events,projection)+" ["+events.map(jsonTerm).join(",")+"]";
    check.observe("("+term+" == "+(nodes===undefined?"none":"some "+literal(nodes))+")",true);
  }
  console.log(check.write()+" surface replay observations");
}
if (require.main===module) main(...process.argv.slice(2));
module.exports={contextTerm,restoreCases};
