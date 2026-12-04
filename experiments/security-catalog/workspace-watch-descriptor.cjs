// Execute the pinned package analyzer and the complete host artifact emitter.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const pins = require("./sources.json");
const { createRequire } = require("node:module");

function loadWorkspaceHost(root, verifyWholeHost = false) {
  const folder = path.resolve(root, "packages/typert/generator");
  const deps = createRequire(path.resolve(process.env.DSH_TYPERT_PROJECT || folder, "package.json"));
  const ts = deps("typescript");
  assert.equal(ts.version, "6.0.3");
  const zod = process.env.DSH_ZOD_ROOT || "zod";
  assert.equal(deps(zod + "/package.json").version, "4.6.6");

  function pinned(file) {
    const bytes = fs.readFileSync(path.resolve(root,file));
    assert.equal(createHash("sha256").update(bytes).digest("hex"),pins["dsh:"+file],file);
    return bytes.toString("utf8");
  }
  for (const file of ["tsconfig.host.json","tsconfig.base.json","packages/api/workspace-files/package.json",
    "packages/api/workspace-files/tsconfig.host.json","packages/api/workspace-files/src/index.ts",
    "packages/api/workspace-files/src/types.ts"]) pinned(file);

  function evaluate(source, imports, filename) {
    const options = { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.CommonJS, esModuleInterop: true };
    const { outputText } = ts.transpileModule(source, { compilerOptions: options, fileName: filename });
    const exports = {};
    Function("exports", "require", outputText)(exports, imports);
    return exports;
  }
  const modules = new Map();
  function generator(file) {
    if (!modules.has(file)) {
      const src = pinned("packages/typert/generator/src/"+file);
      modules.set(file, evaluate(src, specifier => specifier.startsWith("./")
        ? generator(specifier.slice(2)) : deps(specifier), file));
    }
    return modules.get(file);
  }

  const name = "@deepseek-ai/dsh-api-workspace-files";
  const workspace = new (generator("analyzer.ts").WorkspaceAnalyzer)({
    root, packages: [name], faces: ["host"], mode: "check", checkDiagnostics: false
  }).analyze();
  assert.equal(workspace.faces.length, 1);
  const face = workspace.faces[0];
  const artifact = new (generator("emitter.ts").FaceModelEmitter)(face).emit(name);
  // Captured from WorkspaceTypertGenerator.generate([name], ["host"]) for
  // f8448f2. This pins every byte, including all six methods and their codecs.
  const wholeHostDigest = "53f09a6070baf715699213d4bddd5fa78201f503818f6b05c822291d38d2aa82";
  assert.equal(createHash("sha256").update(artifact.js).digest("hex"),wholeHostDigest,"Host package artifact");
  if (verifyWholeHost) {
    const {WorkspaceTypertGenerator} = generator("workspace.ts");
    const generated = new WorkspaceTypertGenerator(root,{checkDiagnostics:false}).generate([name],["host"]);
    assert.equal(generated.length,1);
    assert.equal(generated[0].js,artifact.js,"all Host contributors vs. package generation");
    console.log("Whole Host and package outputs match:",Buffer.byteLength(artifact.js),"bytes",wholeHostDigest);
  }
  const protocol = pinned("packages/typert/protocol/src/remote-info.ts");
  const remote = evaluate(protocol, deps, "remote-info.ts");
  const host = evaluate(artifact.js, specifier => {
    if (specifier === "zod") return deps(zod);
    assert.equal(specifier, "@deepseek-ai/dsh-typert-protocol/remote-info");
    return remote;
  }, "host.ts").TYPERT;
  return host;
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
