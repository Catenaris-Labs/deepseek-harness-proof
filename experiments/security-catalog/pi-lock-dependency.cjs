// Read the lock implementation and its runtime dependencies from the pinned
// Pi installation, or from an independently installed copy of the same tree.
const fs = require("node:fs");
const path = require("node:path");
const {createRequire} = require("node:module");
const {createHash} = require("node:crypto");
const assert = require("node:assert/strict");
module.exports = function lockDependency(pi) {
  const manifest = name => require.resolve(name+"/package.json", {paths:[path.join(pi,"packages/coding-agent")]});
  const root = process.env.PI_LOCKFILE_ROOT || path.dirname(manifest("proper-lockfile"));
  const lock = require(path.join(pi,"package-lock.json")).packages;
  const req = createRequire(path.join(root,"package.json"));
  for (const name of ["proper-lockfile","graceful-fs","retry","signal-exit"]) {
    const dir = name==="proper-lockfile" ? root : path.dirname(req.resolve(name+"/package.json"));
    const pkg = require(path.join(dir,"package.json"));
    const spec = lock["node_modules/proper-lockfile/node_modules/"+name] ?? lock["node_modules/"+name];
    assert.equal(pkg.name,name); assert.equal(pkg.version,spec.version);
    const hash = createHash("sha256");
    const files=fs.readdirSync(dir,{recursive:true}).map(s=>s.split(path.sep).join("/"))
      .filter(f=>!f.split("/").includes("node_modules") && (f.endsWith(".js") || f==="package.json")).sort();
    for (const f of files) hash.update(f).update("\0").update(fs.readFileSync(path.join(dir,f))).update("\0");
    assert.equal(hash.digest("hex"),require("./sources.json")[name+":"+pkg.version],name);
  }
  return root;
};
