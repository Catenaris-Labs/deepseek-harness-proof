// The pinned artifact contains all six workspace methods and their codecs.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
function loadWorkspaceHost(root,verifyWholeHost=false) {
  return require("./generated-package-host.cjs")(root,"@deepseek-ai/dsh-api-workspace-files",[
    "packages/api/workspace-files/package.json","packages/api/workspace-files/tsconfig.host.json",
    "packages/api/workspace-files/src/index.ts","packages/api/workspace-files/src/types.ts"],
    "53f09a6070baf715699213d4bddd5fa78201f503818f6b05c822291d38d2aa82",verifyWholeHost);
}
module.exports = function watchDescriptor(root, out, verifyWholeHost = false) {
  const host = loadWorkspaceHost(root,verifyWholeHost);
  const selected = host.invocations.filter(d => d.namespace === "workspaceFiles" && d.method === "changes");
  assert.equal(selected.length, 1);
  const d = selected[0];
  assert.equal(d.invocation.kind, "direct");
  assert.equal(d.mode, "stream");
  assert.equal(d.cancellation.parameter, "signal");
  assert.equal(d.uplink, undefined);
  assert.equal(d.implementation, undefined);
  const quote = JSON.stringify;
  const parameters = d.parameters.map(p => {
    // This adapter supports the unrefined string codecs used at this endpoint.
    const schema = p.codec.create();
    assert.equal(schema._zod.def.type, "string");
    assert.equal(schema._zod.def.checks?.length ?? 0, 0);
    assert.equal(p.codec.mode, "strict");
    assert.ok(["lookup","json"].includes(p.source));
    return "⟨" + [quote(p.wire),quote(p.source),quote(p.codec.mode),String(p.acceptsUndefined === true),"WatchScope.decodeText"].join(", ") + "⟩";
  });
  const lookups = d.parameters.filter(p => p.source === "lookup");
  assert.equal(lookups.length, 1);
  const p = lookups[0];
  const data = [
    "import WatchScope", "", "namespace HarnessSecurity.GeneratedWatch", "",
    "def descriptorId := " + quote(d.id),
    "def wireType := " + quote(p.codec.typeSymbol),
    "def lookup (symbol : String → Nat) : GatewayApply.Lookup :=",
    "  ⟨" + [quote(p.lookup),quote(p.wire),quote(p.codec.mode),"symbol wireType","fun raw => raw.bind WatchScope.decodeText"].join(", ") + "⟩",
    "def definition (symbol : String → Nat) : GatewayApply.Definition :=",
    "  ⟨[" + parameters.join(", ") + "], " + [d.service,d.namespace,d.method].map(quote).join(", ") + ",",
    "   none, " + (d.mode === "stream") + ", " + (d.cancellation !== undefined) + ", none, fun param =>",
    "     if param.wire = " + quote(p.wire) + " then some (lookup symbol) else none⟩", "",
    "end HarnessSecurity.GeneratedWatch", ""
  ];
  fs.writeFileSync(path.join(out,"GeneratedWatch.lean"),data.join("\n"));
  return d;
};

module.exports.loadWorkspaceHost = loadWorkspaceHost;

if (require.main === module) {
  const [flag,root,out] = process.argv.slice(2);
  assert.ok(flag === "--verify-whole-host" && root && out,
    "Usage: node workspace-watch-descriptor.cjs --verify-whole-host DSH_ROOT OUTPUT_DIRECTORY");
  module.exports(root,out,true);
}
