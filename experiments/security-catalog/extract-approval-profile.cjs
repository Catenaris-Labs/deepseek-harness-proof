// Project the known approval packages from the shipped root inserts. Reject
// group/override shapes that would change the projection without our noticing.
module.exports = function extract({ts, dsh, source, pinnedText, decl, only, field, lower, dshRoot}) {
  const assert = require("node:assert/strict");
  const path = require("node:path");
  const req = require("node:module").createRequire(path.join(dshRoot, "packages/boot/config-editor/package.json"));
  const pkg = process.env.DSH_YAML_ROOT || "yaml";
  assert.equal(req(path.join(pkg, "package.json")).version, "2.9.0");
  const yaml = req(pkg);
  const known = ["user-approval", "api-remotes", "client-ui-approval", "acp", "sdk-jsonrpc-server"]
    .map(name => "@deepseek-ai/dsh-" + name);
  const modules = ["interaction/user-approval","api/remotes","client/ui-approval","acp/acp","sdk/server"];
  assert.deepEqual(modules.map(p => JSON.parse(pinnedText("dsh:packages/"+p+"/package.json")).name), known);
  function subscription(file, callee) {
    return only(dsh(file), n => ts.isCallExpression(n) && n.expression.getText() === callee &&
      n.arguments[0]?.text === "approval/request");
  }
  subscription("acp/acp/src/index.ts", "ctx.on");
  subscription("sdk/server/src/server.ts", "ctx.on");
  subscription("client/ui-approval/src/client/index.ts", "ctx.remote.$on");
  only(dsh("sdk/server/src/index.ts"), n => ts.isNewExpression(n) && n.expression.getText() === "HarnessSdkJsonRpcServer");
  for (const file of ["packages/boot/app-boot/src/profile.ts","packages/boot/app-boot/src/profile-context.ts",
    "vendor/include/src/index.ts","vendor/include/src/patch.ts"]) pinnedText("dsh:"+file);
  const templates = decl(dsh("util/official-bundles/src/bundles.ts"), "PROFILE_TEMPLATES").initializer;
  const code = [];
  for (const profile of ["web", "acp", "sdk"]) {
    const packages = field(field(templates, profile), "bundles").elements.map(node => node.text);
    const rows = [], ids = new Set(), rootIds = [], updates = [];
    for (const name of packages) {
      const dir = name.slice("@deepseek-ai/dsh-".length);
      const prefix = "dsh:packages/bundle/" + dir + "/";
      const manifest = JSON.parse(pinnedText(prefix+"package.json"));
      assert.equal(manifest.name, name);
      for (const file of [].concat(manifest.dsh.bundle.patch)) {
        const patches = yaml.parse(pinnedText(prefix+file.slice(2)), {customTags:[
          {tag:"tag:yaml.org,2002:js", resolve:s => ({__jsExpr:s})},
        ]});
        for (const patch of patches) {
          if (!patch.insert) { updates.push(patch); continue; }
          assert.equal(patch.id, undefined);
          function visit(row, location) {
            if (location !== "preset") rootIds.push(row.id);
            if (known.includes(row.name)) {
              assert.ok(location === "root" && row.id && !ids.has(row.id) && row.disabled === undefined);
              ids.add(row.id);
              rows.push(row.name);
            }
            if (row.group && Array.isArray(row.config)) row.config.forEach(child => visit(child, location === "preset" ? "preset" : "group"));
            if (Array.isArray(row.config?.plugins)) row.config.plugins.forEach(child => visit(child, "preset"));
          }
          for (const row of patch.insert) visit(row, "root");
        }
      }
    }
    for (const id of ids) assert.equal(rootIds.filter(key => key === id).length, 1);
    for (const patch of updates) {
      assert.ok(!ids.has(patch.id));
      // A replacement group or preset config could introduce another relevant package.
      assert.ok(!known.some(name => JSON.stringify(patch.config ?? null).includes(JSON.stringify(name))));
    }
    code.push("function profile" + profile.toUpperCase() + "(): string[] { return " + JSON.stringify(rows) + "; }");
  }
  const tree = source("dsh:vendor/cordis/src/events.ts");
  const method = name => only(tree,n=>ts.isMethodDeclaration(n) && n.name.getText() === name);
  const compact = n => n.getText().replace(/\s+/g,"");
  const registration = method("register");
  const choose = decl(registration,"method").initializer;
  code.push("function approvalInsertion(prepend: boolean): string { return " +
    lower(choose,{"options.prepend":"prepend"}) + "; }");
  assert.ok(compact(registration).includes("hooks[method]({ctx:this.ctx,callback,...options})"));
  assert.ok(compact(registration).includes("return()=>this.unregister(name,callback)"));
  const on = compact(method("on"));
  assert.ok(on.includes("listener=this.ctx.reflect.bind(listener)"));
  assert.ok(on.includes("if(result)returnresult"));
  const reflect = source("dsh:vendor/cordis/src/reflect.ts");
  const bind = only(reflect,n => ts.isMethodDeclaration(n) && n.name.getText() === "bind");
  assert.ok(compact(bind).includes("returnnewProxy(callback,"));
  const remove = compact(method("unregister"));
  assert.ok(remove.includes("hooks.findIndex(hook=>hook.callback===callback)") && remove.includes("hooks.splice(index,1)"));
  const resolved = compact(method("_resolve"));
  const observer = resolved.indexOf("this.emit('internal/dispatch'");
  assert.ok(observer >= 0 && observer < resolved.indexOf("constcallbacks="));
  assert.ok(resolved.includes(".map(hook=>hook.callback)"));
  return code.join("\n") + "\n";
};
