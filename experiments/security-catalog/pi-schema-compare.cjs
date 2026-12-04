// Run the pinned compiler before encoding the expected result. Only input data
// reaches the Lean compiler. On success compare the complete JSON text.
const assert = require("node:assert/strict");
const {oracle,literal} = require("./oracle.cjs");

module.exports = function compareSchemas(api,term,out) {
  const checks = oracle(out,"PiStrictSchemaObservations","PiJSONWire",["open PiBody PiStrictSchema PiJSONWire"]);
  const object = (properties,more={})=>({type:"object",properties,...more});
  const root = (leaf,required=false)=>object({arg:leaf},required?{required:["arg"]}:{});
  const str={type:"string"}, nil={type:"null"};
  const leaves=[str,nil,{type:["number","null"]},{enum:[null,1]},{const:null,type:"string"},
    {anyOf:[str,{anyOf:[nil,{type:"boolean"}]}]},{enum:["a","b"]},{anyOf:[{enum:[1,2]},str]},
    {type:"array",items:{type:"array",items:object({value:str})}},object({inner:str},{required:["inner"]}),
    {type:"object"},{type:"string",description:"metadata",default:{allOf:[],properties:{ignored:true}}}];
  const cases=[true,null,[],str,object({}),{type:"object"},{type:"object",properties:undefined},
    object({a:str,b:nil},{required:["b","b"]}),object({},{additionalProperties:false}),
    object(Object.fromEntries(["10","2","01","4294967295","4294967294","__proto__","constructor","🎈"].map(k=>[k,str])))];
  for (const v of leaves) {
    cases.push(root(v),root(v,true),root({type:"array",items:v}),object({a:v,b:v},{required:["a"]}));
  }
  const unsupported=["$ref","$defs","definitions","allOf","oneOf","patternProperties","dependentSchemas",
    "dependencies","unevaluatedProperties","propertyNames","contains","prefixItems","not","if","then","else"];
  for (const key of unsupported) {
    cases.push({type:"object",[key]:false},root({type:"number",[key]:null}),
      root({anyOf:[{type:"string",[key]:[] }]}),root({type:"number",[key]:undefined}));
  }
  for (const v of [undefined,null,true,false,[],{},{"const":1},{properties:{}},{type:"string",properties:{}},
    {anyOf:[]},{anyOf:{}},{anyOf:[true]},{anyOf:[{type:["object","null"]}]},{anyOf:[{type:"array"}]},
    {anyOf:[{items:str}]},{anyOf:[{properties:{}}]},{items:[],type:"array"},{items:true,type:"array"},
    {type:"object",properties:[]},{type:"object",properties:null},{type:"object",additionalProperties:true},
    {type:"object",additionalProperties:{}},object({},{required:"x"}),object({},{required:[0]}),
    object({},{required:["missing"]})]) cases.push(root(v),root({type:"array",items:v}));
  let deep=str;
  for(let i=0;i<16;i++) deep=i%2?{type:"array",items:deep}:object({child:deep});
  cases.push(root(deep));
  // structuredClone preserves reference sharing. A second visit to a shared
  // node can encounter a nullable object union introduced by the first visit.
  const shared=object({optional:object({leaf:str})});
  const graph=object({left:shared,right:shared});
  assert.throws(()=>api.makeStrictJsonSchema(graph),{message:"object and array unions are unsupported"});
  cases.push(JSON.parse(JSON.stringify(graph)));
  let passed=0,rejected=0;
  for(const value of cases) {
    // JSON schemas are trees. Use a fresh copy for each occurrence so no two
    // schema positions alias the same mutable object in structuredClone.
    function tree(v) {
      if(Array.isArray(v)) return v.map(tree);
      if(v && typeof v==="object") return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,tree(x)]));
      return v;
    }
    const input=tree(value), original=structuredClone(input);
    let result;
    try { result=api.makeStrictJsonSchema(input); }
    catch (error) {
      assert.equal(error.constructor.name,"UnsupportedStrictJsonSchemaError");
    }
    assert.deepEqual(input,original);
    const expr="PiStrictSchema.compile "+term(input);
    if(result===undefined) { rejected++;checks.observe("("+expr+").isNone",true); }
    else {
      passed++;
      checks.observe("(("+expr+").map text == some "+literal(JSON.stringify(result))+")",true);
    }
  }
  assert.ok(passed>45 && rejected>45);
  return {guards:checks.write(),passed,rejected};
};
