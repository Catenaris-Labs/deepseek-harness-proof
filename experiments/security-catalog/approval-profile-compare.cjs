// Run the pinned bundle reader, Include parser and patch compositor. The
// installation is local; version/platform admission succeeds for these bundles.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, dsh, out] = process.argv.slice(2);
const {file, declarations, load} = require("./source-fixture.cjs")(compiler, dsh);
const {literal, oracle} = require("./oracle.cjs");
const {bus, filter, reflect} = require("./approval-registry-fixture.cjs")(compiler, dsh);
const requireDSH = require("node:module").createRequire(path.join(dsh,"packages/boot/config-editor/package.json"));
const yaml = requireDSH(process.env.DSH_YAML_ROOT || "yaml");
const code = (tree, names, binding = {}) => load(declarations(tree,names), "({" + names.join(",") + "})", binding);
const include = file("../vendor/include/src/index.ts");
const {parseEntryYaml} = code(include, ["JsExpr","yamlOptions","unresolvedAliases","parseEntryYaml"],
  {...yaml,isJsExpr:x => !!x?.__jsExpr});
const {applyPatches} = code(file("../vendor/include/src/patch.ts"), ["randomId","ensureIds","FILE","PatchIndex","applyPatches"]);
const profile = file("boot/app-boot/src/profile.ts");
const {PROFILE_TEMPLATES} = code(file("util/official-bundles/src/bundles.ts"), ["PROFILE_TEMPLATES"]);
const {composeEntries} = code(profile, ["composeEntries"], {applyEntryPatches:applyPatches});
const proof = oracle(out,"ApprovalProfileObservations","ApprovalProfile", ["open HarnessSecurity.ApprovalProfile",
  "private def showIds (ids : List Nat) := (ids.map toString).toArray"]);
const known = new Set(["user-approval","api-remotes","client-ui-approval","acp","sdk-jsonrpc-server"].map(x=>"@deepseek-ai/dsh-"+x));
// Inventory direct literal subscriptions separately from the table-driven
// Web forwarder. Dynamic event names and runtime extensions require history.
const {ts,parse} = require("../lemmascript-catalog/source.cjs")(compiler);
const sites = [];
function visitSources(dir, inSource = false) {
  for (const entry of fs.readdirSync(dir,{withFileTypes:true})) {
    const fileName = path.join(dir,entry.name);
    if (entry.isDirectory() && !["tests","test","node_modules","dist","lib",".git"].includes(entry.name)) {
      visitSources(fileName,inSource || entry.name === "src");
    } else if (inSource && entry.isFile() && /\.[cm]?[jt]sx?$/.test(entry.name)) {
      const data = fs.readFileSync(fileName,"utf8");
      if (!data.includes("approval/request")) continue;
      function scan(node) {
        if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression) &&
            ["on","once","$on"].includes(node.expression.name.text) && node.arguments[0]?.text === "approval/request") {
          sites.push(path.relative(dsh,fileName)+":"+node.expression.getText());
        }
        ts.forEachChild(node,scan);
      }
      scan(parse(data));
    }
  }
}
for (const top of ["packages","apps","vendor"]) visitSources(path.join(dsh,top));
assert.deepEqual(sites.sort(), [
  "packages/acp/acp/src/index.ts:ctx.on","packages/client/ui-approval/src/client/index.ts:ctx.remote.$on",
  "packages/sdk/server/src/server.ts:ctx.on",
]);
const names = ["web","sdk","acp"];
for (const name of names) {
  const virtual = "/profile/" + name, manifest = {dsh:{profile:PROFILE_TEMPLATES[name]}};
  const {loadProfileDirectory} = code(profile, ["bundlePatchFiles","bundlePatchPaths","loadProfileDirectory"], {
    ...path, PROFILE_PATCH_FILENAME:"cordis.patch.yml", dropRetiredBundles:(_,m)=>m,readProfileVersionExemptions:()=>({}),
    readProfileManifest:(_,dir)=>dir===virtual ? manifest : JSON.parse(fs.readFileSync(path.join(dir,"package.json"),"utf8")),
    resolveBundleDir:(_,pkg)=>path.join(dsh,"packages/bundle",pkg.slice("@deepseek-ai/dsh-".length)),
    assertBundlePlatform(){},evaluatePluginCompatibility:()=>undefined,
    loadOverlayPatches:(_,file)=>parseEntryYaml(fs.readFileSync(file,"utf8")),
  });
  const loaded = loadProfileDirectory("dsh",virtual,"installed",{userLayer:false});
  assert.deepEqual(loaded.skippedBundles,[]);
  const {readProfilePatches} = code(file("boot/app-boot/src/profile-context.ts"),
    ["TELEMETRY_ROW_ID","resolveTelemetryPatch","readBundlePatches","readProfilePatches"],
    {...path,PROFILE_PATCH_FILENAME:"cordis.patch.yml",loadOptionalPatches:()=>undefined,composeEntries});
  const patches = readProfilePatches("dsh",{dir:virtual,home:"/profile",overlayPaths:[]},loaded);
  const rows = composeEntries([patches], msg=>{throw Error(msg);});
  const selected = rows.filter(row=>known.has(row.name));
  assert.ok(selected.every(row=>row.disabled === undefined));
  proof.observe("profile"+name.toUpperCase(), selected.map(r=>r.name));
}

// Independently record callback identities by registration, not by marker
// strings, function names or context labels. Reuse the same raw JS callback.
const ask = "approval/request", noop = () => {};
function compare(ops, tracking) {
  const events = bus(), registered = [], identities = new Map();
  const history = [];
  const ctx = id => ({id, reflect,fiber:{assertActive(){},effect:fn=>fn()}});
  function add(name, context, global, prepend) {
    events.ctx = ctx(context);
    const dispose = events.on(name, noop, {global,prepend});
    const bound = events._hooks[name][prepend?0:events._hooks[name].length-1].callback;
    if (name === ask) identities.set(bound, identities.size);
    registered.push({name,bound,dispose});
  }
  add(ask,0,false,false);
  const carrier = tracking ? {[filter]:c=>c.id===0} : {};
  function check() {
    const [,callbacks] = events._resolve("waterfall",[carrier,ask]);
    const ids = callbacks.map(cb=>identities.get(cb));
    const expr = "snapshot (replay (boot profileWEB 0) [" + history.join(",") + "]) "+tracking+" (fun ctx => ctx == 0)";
    proof.observe("showIds ("+expr+")",ids.map(String));
    return callbacks;
  }
  const saved = check();
  for (const op of ops) {
    if (op[0] === "add") {
      const [,name,context,global,prepend] = op;
      add(name,context,global,prepend);
      history.push(".add "+literal(name)+" "+context+" "+global+" "+prepend);
    } else {
      const reg = registered[op[1]];
      reg.dispose();
      history.push(".remove "+literal(reg.name)+" "+(identities.get(reg.bound) ?? 0));
    }
    check();
  }
  assert.deepEqual(saved.map(cb=>identities.get(cb)),[0]);
}
const open = ["add",ask,1,false,false], first = ["add",ask,0,false,true],
  global = ["add",ask,1,true,true], misc = ["add","other",0,true,false];
for (const tracking of [true,false]) {
  for (const a of [open,first,global,misc]) for (const b of [open,first,global,misc]) {
    compare([a,b,["remove",1],["remove",1],["remove",0],["remove",2]],tracking);
  }
}
console.log("Three shipped profiles and 32 registry histories:",proof.write(),"observations");
