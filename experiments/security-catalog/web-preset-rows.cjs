// Lower every plugin row of the four declared Web presets, including nested
// groups and inherited disable flags. No row is selected by a name prefix.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createRequire} = require("node:module");
const {createHash} = require("node:crypto");

module.exports = function extract(root, out, visit) {
  const pins = require("./sources.json");
  const req = createRequire(path.resolve(root, "packages/boot/config-editor/package.json"));
  const lib = process.env.DSH_YAML_ROOT || "yaml";
  assert.equal(req(path.join(lib, "package.json")).version, "2.9.0");
  const yaml = req(lib), base = "packages/bundle/web-app/";
  function read(relative) {
    const bytes = fs.readFileSync(path.join(root, base, relative));
    assert.equal(createHash("sha256").update(bytes).digest("hex"), pins["dsh:" + base + relative], relative);
    return bytes.toString();
  }
  function parse(file) {
    const doc = yaml.parseDocument(read(file), {customTags:[{tag:"tag:yaml.org,2002:js",resolve: value => value}]});
    assert.deepEqual(doc.errors, []);
    return doc.toJS();
  }
  const tests = new Map([[undefined, null],[false, null],[true, ".never"],
    ["process.platform === 'win32'", ".posix"],["process.platform !== 'win32'", ".windows"],
    ["!ctx.get('profileContext')", ".profileContext"]]);
  const rows = [], quote = JSON.stringify;
  const strList = xs => "[" + xs.map(x => quote(x)).join(",") + "]";
  function walk(preset, plugins, parents, conditions) {
    for (const row of plugins) {
      for (const key of Object.keys(row)) assert.ok(["id","name","config","disabled","group","isolate"].includes(key), key);
      assert.ok(typeof row.id === "string" && typeof row.name === "string");
      assert.ok(tests.has(row.disabled), "unrecognized disable flag: " + row.disabled);
      const guard = tests.get(row.disabled);
      const guards = guard === null ? conditions : [...conditions, guard];
      const ids = [...parents, row.id];
      if (row.group) {
        assert.equal(row.name, "cordis:group");
        walk(preset, row.config, ids, guards);
      } else {
        if (visit) visit({preset,provider:row.name,path:ids,guards,config:row.config});
        rows.push("⟨" + [quote(preset), strList(ids), quote(row.name), "[" + guards.join(",") + "]"].join(",") + "⟩");
      }
    }
  }
  const [host, ...files] = JSON.parse(read("package.json")).dsh.bundle.patch;
  assert.equal(host, "./cordis.patch.yml");
  const ids = [];
  for (const f of files) for (const patch of parse(f.replace(/^\.\//, ""))) {
    assert.deepEqual(Object.keys(patch), ["insert"]);
    for (const row of patch.insert) {
      assert.equal(row.name, "@deepseek-ai/dsh-agent-preset");
      assert.equal(row.disabled, undefined);
      assert.equal(ids.includes(row.config.id), false);
      ids.push(row.config.id);
      walk(row.config.id, row.config.plugins, [], []);
    }
  }
  fs.writeFileSync(path.join(out, "WebPresetRows.lean"), [
    "namespace HarnessSecurity.WebPresetRows",
    "inductive Guard | never | posix | windows | profileContext deriving DecidableEq",
    "structure Row where", "  preset : String", "  path : List String", "  provider : String", "  guards : List Guard",
    "def presetIds := " + strList(ids),
    "def rows : List Row := [", rows.join(",\n"), "]", "end HarnessSecurity.WebPresetRows",
  ].join("\n") + "\n");
};
