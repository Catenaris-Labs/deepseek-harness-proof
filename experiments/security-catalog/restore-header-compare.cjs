// The encoder observes only the input; the pinned constructor supplies the outcome.
const assert=require("node:assert/strict");
const {literal}=require("./oracle.cjs");
const keys=["version","id","createdAt","cwd","parentSession","isSeeded","origin","delegationDepth","agentPreset"];
// ASCII literals already equal the proved embedding. Pass all other strings as raw JS code units.
function wireText(s){
  if(/^[ -~]*$/u.test(s))return literal(s);
  const units=[];
  for(let i=0;i<s.length;i++)units.push(s.charCodeAt(i));
  return "(RestoreHeader.encodeUnits ["+units.join(",")+"])";
}
function field(v){
  if(v===undefined)return ".missing";
  if(v===null)return ".null";
  if(typeof v==="string")return "(.text "+wireText(v)+")";
  if(typeof v==="boolean")return "(.flag "+v+")";
  if(typeof v==="number")return Number.isInteger(v)?"(.integer ("+BigInt(v)+"))":".otherNumber";
  return ".other";
}
function encodedHeader(v){
  const shape=v===null?"null":typeof v!=="object"?"scalar":Array.isArray(v)?"array":
    Object.getPrototypeOf(v)===null?"nullProto":Object.getPrototypeOf(v)===Object.prototype?"ordinary":"exotic";
  return "(⟨."+shape+","+[v!=null && Object.hasOwn(v,"seedLength"),...keys.map(k=>field(v?.[k]))].join(",")+
    "⟩ : RestoreHeader.Input)";
}
function compareHeaders(check,Session,version){
  const make=()=>({id:"session",version,createdAt:0,isSeeded:false});
  const messages=["not a plain JSON record","seedLength","header version","does not match","createdAt","cwd must be a string",
    "cwd must be an absolute path","parentSession","isSeeded","origin","delegationDepth","agentPreset"];
  function compare(input,id="session"){
    let observed=0;
    try {
      const s=Session.fromRestore(id,[],input,0,"detached");
      assert.equal(s.header,input);
      assert.ok(Object.isFrozen(s.header));
    } catch(e){
      const index=messages.findIndex(fragment=>e.message.includes(fragment));
      if(index<0)throw e;
      observed=index+2;
    }
    // The constructor uses the same diagnostic for prototype and shape errors.
    const term="RestoreHeader.issue "+wireText(id)+" "+encodedHeader(input);
    check.observe("(let code := "+term+"; if code = 1 then (2 : Int) else code)",observed);
  }
  for(const v of [undefined,null,[],false,7,"session",Object.assign(Object.create(null),make()),
    Object.assign(new Date(0),make()),Object.assign(Object.create({}),make()),make(),
    {...make(),seedLength:undefined},{...make(),arbitrary:{hello:"ok"}}])compare(v);
  const values=[undefined,null,false,true,{},[],0,-0,1,-1,0.5,NaN,Infinity,-Infinity,
    Number.MAX_SAFE_INTEGER,Number.MAX_SAFE_INTEGER+1,version,"","session","relative","/","/fixture","subagent"];
  for(const k of keys){
    const without=make();delete without[k];compare(without);
    for(const v of values)compare({...make(),[k]:v});
  }
  compare({...make(),id:""},"");
  for(const raw of [String.fromCharCode(0,47),String.fromCharCode(0xd800),String.fromCharCode(0xdc00),"😀",
    String.fromCharCode(0xe000),String.fromCharCode(0xd7ff),String.fromCharCode(0xffff)]){
    compare({...make(),id:raw,cwd:"/"+raw},raw);
    compare({...make(),id:raw},raw+"x");
    compare({...make(),cwd:raw});
  }
  // Vary pairs of invalid fields to check which rejection is observed first.
  const faults=[{seedLength:0},{version:0},{id:"x"},{createdAt:-1},{cwd:7},{cwd:"relative"},
    {parentSession:false},{isSeeded:0},{origin:"agent"},{delegationDepth:-1},{agentPreset:0}];
  for(let i=0;i<faults.length;i++)for(const f of faults.slice(i+1))compare({...make(),...f,...faults[i]});
}
module.exports={encodedHeader,compareHeaders,wireText};
