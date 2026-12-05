// The outcome comes from the pinned Session constructor. Serialization preserves
// the three observable negative-zero signs separately from the JSON payload.
const assert=require("node:assert/strict");
const {wireText}=require("./restore-header-compare.cjs");
const {literal}=require("./oracle.cjs");
// JSON.parse in Lean has scalar strings. Use the proved UTF-16 embedding for both
// keys and values whenever a tree contains non-ASCII JS strings, including lone surrogates.
function jsonTerm(value){
  function ascii(x){
    if(typeof x==="string")return /^[\x00-\x7f]*$/u.test(x);
    if(x===null || typeof x!=="object")return true;
    return Object.entries(x).every(([key,val])=>ascii(key)&&ascii(val));
  }
  if(ascii(value))return "json "+literal(JSON.stringify(value));
  if(typeof value==="string")return "toJson "+wireText(value);
  if(Array.isArray(value))return "Json.arr #["+value.map(jsonTerm).join(",")+"]";
  return "Json.mkObj ["+Object.entries(value).map(([k,v])=>"("+wireText(k)+","+jsonTerm(v)+")").join(",")+"]";
}
const title=()=>({type:"session/title",seq:0,time:0,data:{title:"fixture"}});
const attempt=()=>({type:"assistant/attempt",seq:0,time:0,data:{turn:0,step:0,stream:[]}});
const request=()=>({type:"request/header",seq:0,time:0,data:{header:{config:{provider:"p",model:"m"}},reason:"initial"}});
function signsTerm(events){
  const positions=field=>events.flatMap((e,i)=>Object.is(field(e),-0)?[i]:[]);
  return "(⟨"+[e=>e?.seq,e=>e?.data?.turn,e=>e?.data?.step].map(f=>"["+positions(f)+"]").join(",")+"⟩ : SeedEvent.Signs)";
}
function* seedCases(){
  const start={type:"turn/start",seq:0,time:5,data:{turn:1}};
  const bad={...title(),seq:1,extra:true};
  yield {events:[start,bad],expectedError:/invalid event envelope/};
  yield {events:[title(),{...title(),seq:0}],expectedError:/contiguous/};
  yield {events:[{...title(),seq:-0}],expectedError:/invalid event envelope/};
  yield {events:[{...title(),time:-2}]};
  yield {events:[{...attempt(),data:{turn:1,step:-0,stream:[]}}],expectedError:/settlement fields/};
  const q=request();q.data.header.adapterDefaults={maxTokens:true};
  yield {events:[q],expectedError:/invalid adapterDefaults/};
  const r=request();r.data.header.config.maxTokens=null;r.data.header.adapterDefaults={maxTokens:true};r.data.reason="series";r.data.startsSeries=true;
  yield {events:[r]};
}
function compareSeed(check,Session,version,json){
  function compare(events){
    let ok=true;
    try{Session.fromRestore("session",structuredClone(events),{id:"session",version,createdAt:0,isSeeded:false},0,"detached");}
    catch(_){ok=false;}
    check.observe("SeedEvent.accepted ["+events.map(json).join(",")+"] "+signsTerm(events),ok);
  }
  for(const x of [null,[],false,1,"event",{},title()])compare([x]);
  const nums=[0,-0,1,-1,1.25,Number.MIN_SAFE_INTEGER,Number.MAX_SAFE_INTEGER,Number.MAX_SAFE_INTEGER+1,
    Number.MIN_SAFE_INTEGER-1,null,"0",false,{}];
  for(const key of ["seq","time"]){for(const n of nums)compare([{...title(),[key]:n}]);}
  for(const key of ["turn","step","stream"]){for(const n of [...nums,[],[null]]){
    const evt=attempt();evt.data[key]=n;compare([evt]);
  }}
  for(const value of [String.fromCharCode(0xd800),String.fromCharCode(0xdc00),"😀",String.fromCharCode(0xe000)]){
    const e=request();e.data.header.config.provider=value;compare([e]);
    compare([{...title(),[value]:true}]);
  }
  const assistant=()=>({type:"assistant/message",surfaceOp:"append",seq:0,time:0,data:{turn:1,step:1,stream:[],
    message:{id:"assistant-1",role:"assistant",source:{kind:"model",provider:"p",model:"m"},content:[]}}});
  for(const patch of [{},{step:-0},{turn:0},{turn:1.5},{stream:0},{stream:[null]}]){
    const e=assistant();Object.assign(e.data,patch);compare([e]);
  }
  compare([{...title(),type:"plugin:fixture/opaque",ignorable:true,surfaceOp:"metadata",sourceEventSeqs:[]}]);
  for(const tag of ["","future/event",false,0,null])compare([{...title(),type:tag}]);
  for(const k of ["seq","time","type","data"]){const e=title();delete e[k];compare([e]);}
  for(const key of ["extra","constructor","__proto__"])compare([{...title(),[key]:true}]);
  for(const ignorable of [true,false,null,0,"true"])compare([{...title(),ignorable}]);
  for(const d of [null,[],{},false]){compare([{...request(),data:d}]);}
  for(const prop of ["reason","startsSeries"])for(const v of ["initial","resume","change","series","other","",null,0,true,false]){
    const e=request();e.data[prop]=v;compare([e]);
  }
  for(const k of ["provider","model","reasoningEffort"])for(const v of [null,0,true,"","x"]){
    const e=request();e.data.header.config[k]=v;compare([e]);
  }
  for(const val of [null,[],{},{"other":true},{maxTokens:false},{maxTokens:true},{reasoningEffort:true},
    {reasoningEffort:true,maxTokens:true}])for(const config of [{},{reasoningEffort:"high"},{maxTokens:null},{reasoningEffort:"low",maxTokens:0}]){
    const e=request();e.data.header.adapterDefaults=val;Object.assign(e.data.header.config,config);compare([e]);
  }
  for(const [key,val] of [["system",null],["tools",[]],["tools",{}],["tools",null],["tools",[{name:"x"}]]]){
    const e=request();e.data.header[key]=val;compare([e]);
  }
  for(const seq of [0,1,2,-0])compare([title(),{...title(),seq}]);
  assert.equal(signsTerm([{seq:-0,data:{step:-0}}]),"(⟨[0],[],[0]⟩ : SeedEvent.Signs)");
}
module.exports={jsonTerm,signsTerm,seedCases,compareSeed};
