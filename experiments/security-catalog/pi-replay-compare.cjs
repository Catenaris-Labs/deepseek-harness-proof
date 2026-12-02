// Call the pinned transformMessages end to end. Source rows carry an ordinal
// so a real result with the same text as a synthetic result is distinguishable.
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const {file, load, declarations} = require("./source-fixture.cjs")(compiler, pi);
const {literal:L, oracle} = require("./oracle.cjs");
const tree = file("ai/src/api/transform-messages.ts");
let clock;
const transform = load(declarations(tree,["NON_VISION_USER_IMAGE_PLACEHOLDER","NON_VISION_TOOL_IMAGE_PLACEHOLDER",
  "replaceImagesWithPlaceholder","downgradeUnsupportedImages","transformMessages"]),"transformMessages",{Date:{now:()=>clock++}});
const target={provider:"one",api:"wire",id:"local"}, alien={provider:"two",api:"other",id:"remote"};
const defs=["open PiReplay Lean",
  'private def readJson (s : String) := (Json.parse s).toOption.getD .null',
  'private def callJson (c : PiReplay.Call) := toJson [c.id,c.name]',
  'private def project : Msg → Json | .user n => toJson [toJson "user",toJson n] | .system n => toJson [toJson "system",toJson n] '+
  '| .result n id name => toJson [toJson "toolResult",toJson n,toJson id,toJson name] '+
  '| .assistant n m stop cs => toJson [toJson "assistant",toJson n,toJson m.provider,toJson m.api,toJson m.id,toJson stop,toJson (cs.map callJson)]',
  'private def view (tick : Nat) : List Out → List Json | [] => [] | .original m :: xs => project m :: view tick xs '+
  '| .synthetic c :: xs => PiReplayData.missingResult c.id c.name tick :: view (tick+1) xs',
  'private def dest : Model := ⟨"one","wire","local"⟩'];
const check=oracle(out,"PiReplayObservations","PiReplay",defs);
const c=(id,name=id)=>({type:"toolCall",id,name,arguments:{},thoughtSignature:"fixture"});
const a=(cs,model=target,stop="toolUse")=>({role:"assistant",provider:model.provider,api:model.api,model:model.id,stopReason:stop,
  content:[{type:"thinking",thinking:"fixture"},...cs,{type:"text",text:"fixture"}]});
const result=(id,name=id)=>({role:"toolResult",toolCallId:id,toolName:name,isError:true,content:[{type:"text",text:"No result provided"}]});
const sys={role:"system",content:"note"},user={role:"user",content:[{type:"image",data:"fixture",mimeType:"image/png"}]};
const names=[["identity","(some (fun _ _ id => id))"],["prefix",'(some (fun _ _ id => "p-" ++ id))'],
  ["collision",'(some (fun _ _ _ => "shared"))'],["empty",'(some (fun _ _ _ => ""))'],["absent","none"],
  ["byMessage",'(some (fun n _ id => if n = 0 then "first-" ++ id else id))'],
  ["bySlot",'(some (fun _ i id => toString i ++ ":" ++ id))']];
const encode=m=>{
  const n=m.ordinal;
  if(m.role==="assistant"){
    const calls=(m.content??[]).filter(b=>b.type==="toolCall").map(b=>"⟨"+L(b.id)+","+L(b.name)+"⟩");
    return "(.assistant "+n+" "+("⟨"+[m.provider,m.api,m.model].map(L).join(",")+"⟩")+" "+L(m.stopReason)+" ["+calls.join(",")+"])";
  }
  if(m.role==="toolResult")return "(.result "+n+" "+L(m.toolCallId)+" "+L(m.toolName)+")";
  return "(."+m.role+" "+n+")";
};
const histories=[
  [],[sys,user,result("i")],[a([]),sys],[a([c("one")])],
  [a([c("x","lookup"),c("x","search")]),sys,result("x","other-name"),sys],
  [a([c("x","lookup"),c("x","search")]),sys,user,result("x")],
  [a([c("a"),c("b")],alien),result("a"),sys,result("b"),user],
  [a([c("a"),c("b")],alien),sys,result("a"),sys,user],
  [a([c("x")]),sys,a([c("z")],alien,"aborted"),result("z"),sys],
  [result("x"),a([c("x")]),sys,a([],target,"error"),result("x")],
  [a([c("x")],alien),a([c("x")]),result("x"),sys],
  [a([c("x")],alien,"error"),a([c("x")]),result("x")],
  [a([c("one"),c("two")],alien),result("one"),a([c("x")],target,"stop")],
  [a([c("x")]),a([c("x")]),result("x"),user,a([c("x")])],
  [a([c("x")]),sys,sys,a([]),sys,user],
  [{...a([]),content:null},sys,{...result("missing"),content:undefined},user],
  [sys,a([c("x")]),sys,result("x"),sys,result("x"),sys,user],
  [a([c("i"),c("i")],alien),result("i"),sys],
  [a([c("i")],alien),a([c("i")],alien),result("i"),user],
  [a([c("i")],{...target,id:"alternate"}),result("i")],
  [a([c("i")],{...target,api:"alternate"}),result("i")],
  [a([c("i")],{...target,provider:"alternate"}),result("i")],
];
let cases=0;
for(const [key,lean] of names)for(const [index,h] of histories.entries()){
  const rows=h.map((m,ordinal)=>({...m,ordinal}));
  clock=100;
  const slots=new Map();
  function normalizeId(id,_target,source){
    const i=slots.get(source.ordinal)??0;
    slots.set(source.ordinal,i+1);
    switch(key){
      case "identity":return id;
      case "prefix":return "p-"+id;
      case "collision":return "shared";
      case "empty":return "";
      case "byMessage":return source.ordinal===0?"first-"+id:id;
      case "bySlot":return i+":"+id;
      default:throw Error("unknown normalizer");
    }
  }
  const cb=key==="absent"?undefined:normalizeId;
  const outRows=transform(rows,{...target,input:index%2===0?["text"]:["text","image"]},cb);
  const expected=outRows.map(m=>{
    if(!Object.hasOwn(m,"ordinal"))return m;
    if(m.role==="assistant")return [m.role,m.ordinal,m.provider,m.api,m.model,m.stopReason,m.content.filter(b=>b.type==="toolCall").map(b=>[b.id,b.name])];
    if(m.role==="toolResult")return [m.role,m.ordinal,m.toolCallId,m.toolName];
    return [m.role,m.ordinal];
  });
  const term="trial"+cases++;
  defs.push("private def "+term+" := replay dest "+lean+" ["+rows.map(encode).join(",")+"]");
  check.observe("(toJson (view 100 "+term+") == readJson "+L(JSON.stringify(expected))+")",true);
  assert.equal(clock,100+outRows.filter(m=>!Object.hasOwn(m,"ordinal")).length);
}
console.log("Recorded "+check.write()+" complete projected Pi replay outputs, including every synthetic record.");
