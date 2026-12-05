// Compare the real stock callback, canonical surface, and restored session input.
const assert=require("node:assert/strict");
const {oracle}=require("./oracle.cjs");
const {jsonTerm}=require("./seed-event-compare.cjs");
const {contextTerm}=require("./surface-rewrite-compare.cjs");
const image={type:"image",attachment:{attachmentId:"sha256:"+"a".repeat(64),mediaType:"image/png",bytes:1,width:1,height:1},extra:{rank:7}};
const nested={type:"tool-result",content:[image]},text={type:"text",text:"fixture"};
function message(role,blocks){
  const source={system:{kind:"system-prompt"},tool:{kind:"tool",callId:"t"},assistant:{kind:"model",provider:"p",model:"m"}}[role]??{kind:"user"};
  const m={id:role,role,source,content:blocks,...(role==="tool"?{toolCallId:"t",isError:false}:{})};
  return {type:role==="tool"?"tool/result":role+"/message",data:role==="user"?m:{message:m,...(role==="assistant"?{turn:0,step:0,stream:[]}: {})},surfaceOp:"append"};
}
const target=(seq,...imageIndexes)=>({seq,imageIndexes});
const off=(...targets)=>({type:"image/offload",data:{targets}});
const user=message("user",[text,image,nested,image]),tool=message("tool",[image,text]),sys=message("system",[image]);
function negativeTargets(rows){
  return rows.flatMap((e,i)=>Array.isArray(e.data?.targets)&&e.data.targets.some(t=>Object.is(t?.seq,-0)||
    Array.isArray(t?.imageIndexes)&&t.imageIndexes.some(x=>Object.is(x,-0)))?[i]:[]);
}
function coldImages(){
  return [
    [sys,user,tool,off(target(1,0),target(2,0)),off(target(1,1))],
    [user,off(target(0,0)),off(target(0,0))],
    [sys,off(target(0,0))],
    [user,off(target(0,-0))],
    [user,tool,off(target(0,0),target(2,0))]
  ].map((es,i)=>({events:es.map((e,seq)=>({...e,seq,time:0})),expectedError:i?/image\/offload/:undefined}));
}
module.exports={negativeTargets,coldImages};
if(require.main===module) main();
function main(){
const [compiler,dsh,out]=process.argv.slice(2);
const {Session,session,foldSurface,stockProjections,deriveEventMessage}=require("./session-format-fixture.cjs")(compiler,dsh);
const check=oracle(out,"ImageOffloadObservations","ImageOffload",['open Lean ImageOffload','private def json (s : String) := (Json.parse s).toOption.getD .null',
  'private def observeView (ctx : SurfaceRewrite.Context) (signs : List Nat) (events : List Json) := ((stock ctx signs events).map fun s => Json.arr #[toJson (s.nodes.map SurfaceRewrite.Node.seq),toJson (s.nodes.filterMap (render s)),toJson ((List.range events.length).filterMap fun i => (s.messages i).map fun m => Json.arr #[toJson i,m])])']);
let accepted=0,rejected=0;
function compare(events,shouldPass){
  const rows=events.map((e,seq)=>({...e,seq,time:0})), unchanged=structuredClone(rows);
  const signs=negativeTargets(rows);
  let expected;
  try{
    const folded=foldSurface(rows,stockProjections);
    expected=[folded.nodes,folded.nodes.map(i=>deriveEventMessage(rows[i],folded.projectedMessages)).filter(x=>x!=null),
      [...folded.projectedMessages].sort((a,b)=>a[0]-b[0])];
  } catch(e){assert.match(e.message,/image.offload/);}
  assert.equal(expected!==undefined,shouldPass);
  const header={version:session.SESSION_FORMAT_VERSION,id:"session",createdAt:0,isSeeded:false};
  const restore=()=>Session.fromRestore("session",structuredClone(rows),header,0,"detached",stockProjections);
  if(shouldPass){assert.deepEqual(restore().deriveMessages(),expected[1]);accepted++;}
  else {assert.throws(restore,/image.offload/);rejected++;}
  assert.deepEqual(rows,unchanged);
  const term="observeView "+contextTerm(rows)+" ["+signs+"] ["+rows.map(jsonTerm)+"]";
  check.observe("("+term+" == "+(expected?"some ("+jsonTerm(expected)+")":"none")+")",true);
}
compare([],true);
for (const role of ["user","tool","system","developer","assistant"]){
  for(const indexes of [[0],[1],[0,1],[1,0],[0,0],[2],[],[-0]]){
    compare([message(role,[text,image,nested,image]),off(target(0,...indexes))],
      ["user","tool"].includes(role)&&indexes.length>0&&indexes.every((v,i)=>!Object.is(v,-0)&&v<2&&(!i||v>indexes[i-1])));
  }
}
compare([sys,user,tool,off(target(1,0),target(2,0)),off(target(1,1))],true);
compare([user,off(target(0,0)),off(target(0,0))],false);
compare([user,tool,off(target(0,0),target(0,1))],false);
compare([user,tool,off(target(0,0),target(2,0))],false);
compare([user,off(target(-0,0))],false);
compare([user,off(target(0,-1))],false);
compare([message("user",[nested]),off(target(0,0))],false);
compare([message("tool",[{...image,offloaded:true},image]),off(target(0,1))],true);
compare([message("user",[{...image,offloaded:"yes"}]),off(target(0,0))],true);
compare([sys,message("developer",[]),message("assistant",[]),user],true);
const rewrite={...user,surfaceOp:{op:"replace",startSeq:0,endSeq:0},sourceEventSeqs:[0]};
compare([user,off(target(0,0)),rewrite,off(target(2,1))],true);
compare([user,rewrite,off(target(0,0))],false);
for(const data of [{},{targets:[]},{targets:[null]},{targets:{}},{targets:[target(0,0)],extra:true},
  {targets:[{...target(0,0),other:true}]},{targets:[{seq:0,imageIndexes:["0"]}]},{targets:[target(1.5,0)]}]){
  compare([user,{type:"image/offload",data}],false);
}
console.log(check.write()+" image projection comparisons ("+accepted+" accepted, "+rejected+" rejected)");
}
