// Emit Lean argument decoders and Gateway definitions from the strict descriptor
// instances used by DSH. Only the recursive JsonValue leaf is a codec parameter.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const generatedHost=require("./generated-package-host.cjs");
const {literal:q}=require("./oracle.cjs");
module.exports=function emit(root,out,verifyWhole=false) {
  const base="packages/extensions/cordis-host-runner/";
  const name="@deepseek-ai/dsh-cordis-host-runner";
  const host=generatedHost(root,name,["package.json","tsconfig.json","src/index.ts","src/types.ts"].map(p=>base+p),
    "070be5cfac1928c351d2a98c903c988d332e531be983448b7d9178b0596ea327",verifyWhole);
  const descriptors=host.invocations;
  const ops=descriptors.map(d=>d.method);
  assert.equal(new Set(ops).size,12);
  function codec(s) {
    const d=s._zod.def;
    assert.ok(!d.coerce && !d.checks?.length);
    switch(d.type) {
      case "string":return "textValue";
      case "boolean":return "boolValue";
      case "readonly":return codec(d.innerType);
      case "literal":{
        assert.equal(d.values.length,1);
        const v=d.values[0];
        assert.ok(v===null || typeof v==="boolean" || typeof v==="string");
        return "(literal "+(v===null?".null":"(toJson "+q(v)+")")+")";
      }
      case "array":return "(arrayOf "+codec(d.element)+")";
      case "union":return "(either ["+d.options.map(codec).join(",")+"])";
      case "object":{
        assert.equal(d.catchall,undefined);
        return "(objectOf ["+Object.entries(s.shape).map(([key,schema])=>{
          const optional=schema._zod.def.type==="optional";
          return "⟨"+q(key)+","+optional+","+codec(optional?schema.unwrap():schema)+"⟩";
        }).join(",")+"])";
      }
      case "lazy":{
        const union=d.getter()._zod.def;
        assert.equal(union.type,"union");
        assert.deepEqual(union.options.map(s=>s._zod.def.type),["string","number","boolean","null","array","record"]);
        return "recursiveJson";
      }
      default:throw Error("Unexpected Cordis wire codec "+d.type);
    }
  }
  const rows=["import CordisWire","namespace HarnessSecurity.GeneratedCordisGateway","open Lean CordisWire",
    "inductive Op | "+ops.join(" | ")+" deriving DecidableEq, Repr",
    "def member : Op → String",...ops.map(k=>"  | ."+k+" => "+q(k)),
    'def action (op : Op) := "dynamicCordisRunner/" ++ member op',
    'def params (recursiveJson : Decode) : Op → List HttpRouting.Param'];
  const withAgent=[];
  for(const d of descriptors){
    assert.equal(d.id,name+"#dynamicCordisRunner/"+d.method);
    assert.equal(d.service,"dynamicCordisRunner");assert.equal(d.namespace,d.service);
    assert.equal(d.invocation.kind,"direct");
    for(const k of ["implementation","cancellation","uplink","mode"])assert.equal(d[k],undefined);
    const ps=d.parameters.map((p,i)=>{
      assert.equal(p.codec.mode,"strict");
      if(p.source==="lookup"){
        assert.equal(i,0);assert.equal(p.lookup,"agent");assert.equal(p.wire,"agentId");
        assert.equal(p.codec.typeSymbol,"@deepseek-ai/dsh-session/types#SessionId");withAgent.push(d.method);
      }else assert.equal(p.source,"json");
      return "parameter "+q(p.wire)+" "+q(p.source)+" "+(p.acceptsUndefined===true)+" "+codec(p.codec.create());
    });
    rows.push("  | ."+d.method+" => ["+ps.join(",")+"]");
  }
  rows.push("def hasAgent : Op → Bool","  | "+withAgent.map(k=>"."+k).join(" | ")+" => true","  | _ => false",
    "def agentLookup (typeId : Nat) : GatewayApply.Lookup :=",
    '  ⟨"agent","agentId","strict",typeId,fun j => (j.bind textValue).map some⟩',
    "def definition (recursiveJson : Decode) (typeId : Nat) (op : Op) : GatewayApply.Definition :=",
    '  ⟨params recursiveJson op,"dynamicCordisRunner","dynamicCordisRunner",member op,none,false,false,none,',
    '    fun p => if hasAgent op && p.wire == "agentId" then some (agentLookup typeId) else none⟩',
    "end HarnessSecurity.GeneratedCordisGateway","");
  fs.writeFileSync(path.join(out,"GeneratedCordisGateway.lean"),rows.join("\n"));
  return descriptors;
};
