// Execute the pinned package analyzer and the complete host artifact emitter.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const pins = require("./sources.json");
const { createRequire } = require("node:module");

module.exports = function generatedHost(root, name, sources, wholeHostDigest, verifyWholeHost = false, readClientRemote) {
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
  for (const file of ["tsconfig.host.json","tsconfig.base.json",...sources]) pinned(file);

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

  const workspace = new (generator("analyzer.ts").WorkspaceAnalyzer)({
    root, packages: [name], faces: ["host"], mode: "check", checkDiagnostics: false
  }).analyze();
  assert.equal(workspace.faces.length, 1);
  const face = workspace.faces[0];
  const artifact = new (generator("emitter.ts").FaceModelEmitter)(face).emit(name);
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
  const imports = specifier => {
    if (specifier === "zod") return deps(zod);
    assert.equal(specifier, "@deepseek-ai/dsh-typert-protocol/remote-info");
    return remote;
  };
  if (readClientRemote) {
    assert.ok(artifact.remote);
    readClientRemote(evaluate(artifact.remote.js, imports, "remote.ts").TYPERT_REMOTE);
  }
  return evaluate(artifact.js, imports, "host.ts").TYPERT;
};
