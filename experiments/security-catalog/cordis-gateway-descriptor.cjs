// Emit Lean argument decoders and Gateway definitions from the strict descriptor
// instances used by DSH, including the recursive JsonValue schema graph.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const generatedHost=require("./generated-package-host.cjs");
const {literal:q}=require("./oracle.cjs");
module.exports=function emit(root,out,verifyWhole=false,onClientInvoke) {
  const deps = require("node:module").createRequire(path.resolve(
    process.env.DSH_TYPERT_PROJECT || path.join(root,"packages/typert/generator"), "package.json"));
  const zodRoot = path.dirname(deps.resolve((process.env.DSH_ZOD_ROOT || "zod")+"/package.json"));
  const hashes = {
    "schemas.cjs": "7e35563b275bcc457a6d8ae0f5e1354b3c499ddd38401439f16bed1b8f357e41",
    "util.cjs": "c7fd0ee0303e7344463692d0936d59c982ed28bb1b73dbd97d2b887ae15d80f1"
  };
  for (const [file, hash] of Object.entries(hashes)) {
    const bytes = fs.readFileSync(path.join(zodRoot,"v4/core",file));
    assert.equal(require("node:crypto").createHash("sha256").update(bytes).digest("hex"),hash,file);
  }
  const base="packages/extensions/cordis-host-runner/";
  const name="@deepseek-ai/dsh-cordis-host-runner";
  let clientInvoke;
  const host=generatedHost(root,name,["package.json","tsconfig.json","src/index.ts","src/types.ts"].map(p=>base+p),
    "070be5cfac1928c351d2a98c903c988d332e531be983448b7d9178b0596ea327",verifyWhole,remote=>{
      const matching=remote.descriptors.filter(d=>d.namespace==="dynamicCordisRunner" && d.method==="invoke");
      assert.equal(matching.length,1);
      clientInvoke=matching[0];
    });
  const descriptors=host.invocations;
  assert.deepEqual(clientInvoke.invocation,{kind:"direct"});
  assert.equal(clientInvoke.mode,undefined);
  assert.equal(clientInvoke.cancellation,undefined);
  const clientKeys=clientInvoke.parameters.map(p=>{assert.equal(p.source,"json");return p.wire;});
  assert.deepEqual(clientKeys,descriptors.find(d=>d.method==="invoke").parameters.map(p=>p.wire));
  if(onClientInvoke)onClientInvoke(clientInvoke);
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
        const [text, number, bool, nil, array, record] = union.options;
        for (const node of [s, d.getter(), text, number, bool, nil, array, record, record._zod.def.keyType]) {
          assert.ok(!node._zod.def.coerce && !node._zod.def.checks?.length);
        }
        // A described lazy schema can be a wrapper around the same getter.
        const child = array._zod.def.element;
        assert.equal(child, record._zod.def.valueType);
        assert.equal(child._zod.def.type, "lazy");
        assert.equal(child._zod.def.getter, d.getter);
        assert.ok(!child._zod.def.checks?.length);
        assert.deepEqual(record._zod.def.keyType._zod.def, {type: "string"});
        assert.equal(record._zod.def.mode, undefined);
        return "recursiveJson";
      }
      default:throw Error("Unexpected Cordis wire codec "+d.type);
    }
  }
  const rows=["import CordisWire","import CordisJson","namespace HarnessSecurity.GeneratedCordisGateway","open Lean CordisWire",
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
    "def stockDefinition := definition CordisJson.decode",
    "def clientInvokeWires : List String := ["+clientKeys.map(q).join(",")+"]",
    "end HarnessSecurity.GeneratedCordisGateway","");
  fs.writeFileSync(path.join(out,"GeneratedCordisGateway.lean"),rows.join("\n"));
  return descriptors;
};
