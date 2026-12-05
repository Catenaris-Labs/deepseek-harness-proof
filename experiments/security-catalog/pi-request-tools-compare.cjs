// Compare own-property presence before JSON and emitted members in actual
// intercepted SDK requests. Only ordinary data records are used as options.
const {oracle} = require("./oracle.cjs");

exports.create = function(out,term,matchesArgs) {
  const defs = ["open PiBody PiRequestTools PiJSONWire",matchesArgs,
    'private def badge : Option Value → Array String | none => #["absent"] | some .undef => #["undefined"] | some v => #["value",text v]'];
  const checks = oracle(out,"PiRequestToolsObservations","PiRequestTools",defs);
  let count = 0;
  function badge(obj,key) {
    if(!obj || !Object.hasOwn(obj,key))return ["absent"];
    return obj[key] === undefined ? ["undefined"] : ["value",JSON.stringify(obj[key])];
  }
  return {
    compare({ops,req,opts,actual,wire,raw,bodyOptions}) {
      const i=count++;
      const names = {};
      for(const [name,type,body] of [["ops","PublicOps",ops],["req","Request",req],["opts","Value",opts],["raw","Value",term(raw)]]) {
        names[name] = name+i;
        defs.push("private def "+names[name]+" : "+type+" := "+body);
      }
      const o=names.ops,r=names.req,v=names.opts,source=names.raw,sign="(credentialClass "+r+" "+v+")";
      const args=o+" "+sign+" "+r+" "+v, body="(fields "+args+")", options="(readOptions "+o+".ambient "+v+")";
      checks.observe("badge (some (simpleEffort "+r+".model "+source+"))",badge({effort:bodyOptions.reasoningEffort},"effort"));
      for(const [k,slot] of [["tools",".tools"],["tool_choice",".choice"]]) {
        const key=JSON.stringify(k), own=badge(actual,k);
        const selected="(baseSlot "+o+".prompt "+r+" "+options+" (getConfigurationUpdateEffort "+o+".prompt "+sign+" "+r+".model "+options+" "+r+".compat) "+slot+")";
        checks.observe("badge (layer "+key+" (simpleSampling "+o+".prompt "+sign+" "+r+".model "+source+"))",badge(bodyOptions.samplingParams,k));
        checks.observe("badge (predicted "+args+" "+slot+")",own);
        checks.observe("badge ("+body+".lookup "+key+")",own);
        const merged="overlay "+selected+" (simplePriority "+slot+" "+r+".model "+source+" (thinking "+options+"))";
        const emitted=Object.hasOwn(wire,k)?[JSON.stringify(wire[k])]:[];
        checks.observe("(("+merged+").bind stringify).toList.toArray",emitted);
        checks.observe("((members "+body+").lookup "+key+").toList.toArray",emitted);
      }
    },
    write:()=>checks.write()
  };
};

exports.scenarios = async function(sample,assert) {
  const declared={name:"read",description:"fixture",parameters:{type:"object",properties:{}}};
  const context={tools:[declared],messages:[]};
  const named=name=>[{type:"function",name,parameters:{type:"object",properties:{}}}];
  const layers=[
    [{},{},{}],
    [{tools:named("model"),tool_choice:"auto"},{},{}],
    [{tools:named("model"),tool_choice:"auto"},{tools:named("level"),tool_choice:"required"},{}],
    [{tools:named("model")},{tool_choice:"none"},{tools:named("request"),tool_choice:"auto"}],
    [{tools:named("model"),tool_choice:"required"},{tools:undefined},{tool_choice:undefined}],
    [{tools:named("model")},{tools:null,tool_choice:null},{}],
    [{tools:named("model")},{},{tools:[],tool_choice:"none"}],
    [{tools:named("model")},{tool_choice:"required"},{tool_choice:undefined}],
  ];
  for(const [model,level,request] of layers) {
    for(const signed of [false,true]) {
      const profile={toolFields:true,context,model:{samplingParams:model,samplingParamsByThinkingLevel:{high:level}},
        options:{reasoning:"high",samplingParams:request,toolChoice:"required"}};
      const packets=await sample({key:signed?"fixture":"sk-fixture",profile,routes:[307]});
      for(const hop of packets[0]) {
        const wire=JSON.parse(hop.at(-1));
        const expected={tool_choice:"required",...model,...level,...request};
        for(const key of ["tools","tool_choice"]) {
          if(!Object.hasOwn(expected,key)) assert.deepEqual(wire.tools.map(t=>t.name),["read"]);
          else if(expected[key]===undefined) assert.ok(!Object.hasOwn(wire,key));
          else assert.deepEqual(wire[key],expected[key]);
        }
      }
    }
  }
  const strict={...declared,constrainedSampling:{type:"json_schema",strict:"require"}};
  const replaced=await sample({key:"sk-fixture",profile:{toolFields:true,
    context:{tools:[strict],messages:[]},model:{compat:{supportsStrictMode:true}},
    options:{samplingParams:{tools:[]}}}});
  assert.deepEqual(JSON.parse(replaced[0][0].at(-1)).tools,[]);
  // An unsupported level is clamped by the real helper before the merge.
  for(const reasoning of ["off","xhigh",undefined]) {
    await sample({key:"sk-fixture",profile:{toolFields:true,context:{messages:[]},
      model:{reasoning:false,samplingParams:{tool_choice:"required"},samplingParamsByThinkingLevel:{off:{tools:[]},xhigh:{tools:named("unused")}}},
      options:{reasoning}}});
  }
};
