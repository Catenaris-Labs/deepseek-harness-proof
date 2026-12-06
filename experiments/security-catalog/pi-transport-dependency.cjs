// Verify both the TypeScript projection inputs and all CommonJS implementation
// bytes before executing the dependency in an offline source fixture.
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const {createRequire} = require("node:module");
const assert = require("node:assert/strict");
module.exports = function dependency(pi,name) {
  const owner=(name==="openai" || name==="@anthropic-ai/sdk")?"ai":"coding-agent";
  const lookup = createRequire(path.resolve(pi,"packages",owner,"package.json"));
  const overrides={"@anthropic-ai/sdk":"PI_ANTHROPIC_ROOT",openai:"PI_OPENAI_ROOT",undici:"PI_UNDICI_ROOT",diff:"PI_DIFF_ROOT"};
  assert.ok(Object.hasOwn(overrides,name));
  const root=process.env[overrides[name]] || path.dirname(lookup.resolve(name==="diff"?"diff/package.json":name));
  const locked=JSON.parse(fs.readFileSync(path.join(pi,"package-lock.json"))).packages["node_modules/"+name];
  const manifest=JSON.parse(fs.readFileSync(path.join(root,"package.json")));
  assert.equal(manifest.name,name);
  assert.equal(manifest.version,locked.version);
  const files = fs.readdirSync(root,{recursive:true}).map(s=>s.split(path.sep).join("/"))
    .filter(s=>!s.split("/").includes("node_modules") && (s.endsWith(".js") || s.endsWith("/package.json") ||
      s==="package.json" || (s.startsWith("src/") && s.endsWith(".ts")))).sort();
  const digest = createHash("sha256");
  for(const f of files) digest.update(f).update("\0").update(fs.readFileSync(path.join(root,f))).update("\0");
  assert.equal(digest.digest("hex"),require("./sources.json")[name+":"+locked.version],name+" sources and CommonJS distribution");
  return root;
};
