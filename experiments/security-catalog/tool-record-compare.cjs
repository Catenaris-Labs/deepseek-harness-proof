// All sessions and schemas are synthetic, in memory. The native validator supplies every outcome.
const assert=require("node:assert/strict");
function negativeRefs(events){
  return events.flatMap((e,i)=>Object.is(e.data.headerSeq,-0)?[i]:[]);
}
const def=(name,description=name)=>({name,description,parameters:{}});
const text={type:"text",text:"x"}, add={type:"tool-addition",toolName:"read"}, remove={type:"tool-removal",toolName:"read"};
const header=tools=>({type:"request/header",data:{header:{config:{provider:"fixture",model:"fixture"},tools},reason:"initial"}});
const title=()=>({type:"session/title",data:{title:"fixture"}});
function message(role,content,fields={},patch={}){
  const src={assistant:{kind:"model",provider:"fixture",model:"fixture"},system:{kind:"system-prompt"},tool:{kind:"tool",callId:"slot"}}[role]??{kind:"fixture"};
  const m={id:role,role,source:src,content,...(role==="tool"?{toolCallId:"slot",isError:false}:{}),...patch};
  return {type:role==="tool"?"tool/result":role+"/message",surfaceOp:"append",
    data:role==="user"?m:{message:m,...(role==="assistant"?{turn:0,step:0,stream:[]}:{}),...fields}};
}
const rows=events=>events.map((e,seq)=>({...e,seq,time:0}));
function* toolCases(){
  const h=header([def("read"),def("edit")]);
  const dev=(content,fields={headerSeq:0})=>message("developer",content,fields);
  const cases=[
    [[h,dev([add])]], [[h,dev([add,add,remove])]], [[h,dev([remove],{})]],
    [[h,header([def("other")]),dev([add])]], [[title(),h,dev([add],{headerSeq:1})]],
    [[h,dev([add],{headerSeq:-0})],/requires headerSeq/],
    [[h,dev([add],{})],/requires headerSeq/],[[h,dev([remove])],/requires headerSeq/],
    [[title(),dev([add])],/earlier request/],[[h,dev([add],{headerSeq:1})],/earlier request/],
    [[header([def("read"),def("read")]),dev([add])],/exactly one/],
    [[header([def("edit")]),dev([add])],/exactly one/],
    [[header([{name:"read",parameters:{}}]),dev([add])],/complete tool/],
    [[header([{...def("read"),deferLoading:false}]),dev([add])],/deferLoading/],
    [[header([{...def("read"),deferLoading:true}]),dev([add])]],
    [[h,dev([{...add,tool:null}])],/inline tool/],
    [[h,dev([{...remove,toolName:""}],{})],/nonempty toolName/],
    [[h,message("user",[add])],/require developer/],
    [[h,message("developer",[text],{},{role:"user"})],/occur together/],
    [[h,message("system",[text],{},{source:{kind:"user"}})],/system-prompt/],
    [[h,message("assistant",[text],{},{source:{kind:"model",provider:"",model:"ok"}})],/model source/],
    [[h,message("tool",[text],{},{toolCallId:"other"})],/mismatched tool call ids/],
    [[h,message("tool",[text],{error:{}})],/error requires/],
    [[h,message("developer",[text],{}, {id:""})],/identified message/],
    [[h,message("assistant",[text])]],[[h,message("system",[text])]],[[h,message("tool",[text])]]
  ];
  for(const [events,expectedError] of cases)yield {events:rows(events),expectedError};
}
function compareToolRows(check,Session,version,json){
  const base=[def("read"),def("edit")];
  function compare(prefix,event){
    const events=rows([...prefix,event]);
    let accepted=true;
    try {Session.fromRestore("session",events,{id:"session",version,createdAt:0,isSeeded:false},0,"detached");}
    catch(_){accepted=false;}
    check.observe("ToolRecord.accepted ["+events.map(json).join(",")+"] ["+negativeRefs(events).join(",")+"]",accepted);
  }
  for(const role of ["developer","user","assistant","system","tool"]){
    for(const patch of [{},{role:"developer"},{id:""},{id:5},{content:null},{source:null},{source:{kind:""}},
      {source:{kind:"other"}},{source:{kind:"tool",callId:"slot"}},{source:{kind:"model",model:"x",provider:"y"}}])
      compare([],message(role,[text],{},patch));
    for(const block of [add,remove,{...add,tool:null},{...add,toolName:7},text])
      compare([header(base)],message(role,[block],role==="developer"&&block.type==="tool-addition"?{headerSeq:0}:{}));
  }
  for(const ref of [0,-0,1,-1,1.5,null,"0",false,Number.MAX_SAFE_INTEGER,Number.MAX_SAFE_INTEGER+1])
    compare([header(base)],message("developer",[add],{headerSeq:ref}));
  for(const tools of [[def("other")],base,[...base,def("read")],[{...def("read"),description:0}],
    [{...def("read"),parameters:[]}],[{...def("read"),deferLoading:null}],[{...def("read"),deferLoading:true}],
    [def("read","")],[null,def("read")]])
    compare([header(tools)],message("developer",[add],{headerSeq:0}));
  // Two headers declare the same name with different schemas; the declared index selects the update.
  for(const ref of [0,1]){
    const b={type:"tool-addition",toolName:"read"};
    const first=header([def("read","first")]), second=header([def("read","second")]);
    const events=rows([first,second,message("developer",[b],{headerSeq:ref})]);
    const restored=Session.fromRestore("session",events,{id:"session",version,createdAt:0,isSeeded:false},0,"detached");
    const updates=restored.toolHistory().updates;
    assert.equal(updates.length,1);
    assert.equal(updates[0].additions.length,1);
    const observed=updates[0].additions[0];
    assert.equal(observed.description,ref===0?"first":"second");
    check.observe("(ToolRecord.selectedDefinition ("+json(events[ref])+") ("+json(b)+") == some ("+json(observed)+"))",true);
  }
  assert.equal(negativeRefs([{data:{headerSeq:-0}}])[0],0);
}
module.exports={negativeRefs,toolCases,compareToolRows};
