// Translate only the codec shapes used by the pinned binary preview.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = function byteDescriptor(host, out) {
  const matches = host.invocations.filter(d=>d.namespace==="workspaceFiles" && d.method==="readBytes");
  assert.equal(matches.length,1);
  const d=matches[0], quote=JSON.stringify;
  assert.equal(d.invocation.kind,"direct");
  assert.equal(d.mode,undefined);
  assert.equal(d.implementation,undefined);
  assert.equal(d.uplink,undefined);
  assert.equal(d.cancellation.parameter,"signal");
  function bare(schema) {
    while(schema._zod.def.type==="readonly") schema=schema.unwrap();
    assert.equal(schema._zod.def.checks?.length??0,0);
    assert.ok(!schema._zod.def.coerce);
    return schema;
  }
  function prim(schema) {
    const type=bare(schema)._zod.def.type;
    assert.ok(type==="string" || type==="number");
    return type==="string"?".text":".number";
  }
  function fields(schema,child) {
    const obj=bare(schema);
    assert.equal(obj._zod.def.type,"object");
    assert.equal(obj._zod.def.catchall,undefined);
    return "["+Object.entries(obj.shape).map(([key,s])=>{
      assert.equal(s._zod.def.type,"optional");
      return "("+quote(key)+","+child(bare(s.unwrap()))+")";
    }).join(",")+"]";
  }
  const opt=d.parameters.find(p=>p.name==="options");
  const members=fields(opt.codec.create(),s=>s._zod.def.type==="object"?".object "+fields(s,prim):".primitive "+prim(s));
  const ps=d.parameters.map(p=>{
    assert.equal(p.codec.mode,"strict");
    if(p!==opt)assert.equal(prim(p.codec.create()),".text");
    return "⟨"+[quote(p.wire),quote(p.source),quote(p.codec.mode),String(p.acceptsUndefined===true),
      p===opt?"decodeOptions":"WatchScope.decodeText"].join(",")+"⟩";
  });
  const lookups=d.parameters.filter(p=>p.source==="lookup");
  assert.equal(lookups.length,1);
  const l=lookups[0];
  const lines=[
    "import ByteOptions","namespace HarnessSecurity.GeneratedByteAccess","open Lean",
    "def optionFields : List (String × ByteOptions.Shape) := "+members,
    "def options (j : Json) := ByteOptions.objectOf optionFields ByteOptions.project j",
    "def decodeOptions (j : Json) := (options j).map some",
    "def action := "+quote(d.namespace+"/"+d.method),"def descriptorId := "+quote(d.id),
    "def lookup (symbol : String → Nat) : GatewayApply.Lookup :=",
    "  ⟨"+[quote(l.lookup),quote(l.wire),quote(l.codec.mode),"symbol "+quote(l.codec.typeSymbol),"fun j => j.bind WatchScope.decodeText"].join(",")+"⟩",
    "def definition (symbol : String → Nat) : GatewayApply.Definition :=",
    "  ⟨["+ps.join(",")+"],"+[d.service,d.namespace,d.method].map(quote).join(",")+",none,false,true,none,",
    "   fun param => if param.wire = "+quote(l.wire)+" then some (lookup symbol) else none⟩",
    "end HarnessSecurity.GeneratedByteAccess",""
  ];
  fs.writeFileSync(path.join(out,"GeneratedByteAccess.lean"),lines.join("\n"));
  return d;
};
