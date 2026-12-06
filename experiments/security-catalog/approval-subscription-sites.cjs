// Inventory syntactically named subscription calls independently of their
// arguments. A new indirect event name must acquire a source classification.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const names = new Set(["on","once","$on"]);
const excluded = new Set([".git","node_modules","dist","test","tests","fixtures","__tests__"]);
const native = {
  "packages/boot/plugin-manager/src/operations.ts":["once(child.nodeChildProcess)"],
  "packages/fs/fs-local/src/index.ts":["once(watcher)"],
  "packages/skill/skill-filesystem/src/index.ts":["watcher.on(event)"],
  "packages/ssh/ssh/src/helper-entry.ts":["process.once(signal)"],
  "packages/ssh/subprocess-ssh/src/index.ts":["stream.once(event)"],
  "packages/subagent/subagent-claude-code/src/process.ts":["this.events.on(event)","this.events.once(event)"],
  "packages/experimental/webworker-runtime/src/node/builtin_modules/implemented/events.ts":["this.on(event)"],
  "packages/experimental/webworker-runtime/src/node/builtin_modules/implemented/http.ts":["this.on(event)"],
};
const indirect = {
  ...native,
  "packages/api/gateway/src/client/remote-events.ts":["privateEvents(callerCtx).on(this.eventKey(event))"],
  "packages/api/remotes/src/index.ts":["ctx.on(event)","ctx.on(event)"],
  "vendor/cordis/src/events.ts":["this.on(name)"],
};
module.exports = function subscriptionSites(ts, root) {
  const plain = new Set(), dynamic = new Map(), named = new Map(), indirectReferences = [];
  const listenerSites = [];
  let files = 0, calls = 0;
  function strip(n) {
    while (n && (ts.isAsExpression(n) || ts.isParenthesizedExpression(n) || ts.isTypeAssertionExpression(n) ||
      ts.isNonNullExpression(n) || ts.isSatisfiesExpression(n))) n = n.expression;
    return n;
  }
  function scan(file) {
    const rel = path.relative(root,file).split(path.sep).join("/");
    const ast = ts.createSourceFile(file,fs.readFileSync(file,"utf8"),ts.ScriptTarget.Latest,true);
    assert.equal(ast.parseDiagnostics.length,0,rel);
    files++;
    function visit(n) {
      if (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n)) {
        const key = ts.isPropertyAccessExpression(n) ? n.name.text : strip(n.argumentExpression)?.text;
        if (names.has(key)) {
          let parent = n;
          while (parent.parent && strip(parent.parent) === n) parent = parent.parent;
          if (!(ts.isCallExpression(parent.parent) && parent.parent.expression === parent)) {
            indirectReferences.push(rel+":"+n.parent.getText());
          }
        }
      }
      if (ts.isBindingElement(n) && ts.isObjectBindingPattern(n.parent) &&
          names.has((n.propertyName ?? n.name).text)) indirectReferences.push(rel+":"+n.parent.parent.getText());
      if (ts.isCallExpression(n)) {
        const expr = strip(n.expression);
        const key = ts.isPropertyAccessExpression(expr) ? expr.name.text :
          ts.isElementAccessExpression(expr) && ts.isStringLiteralLike(strip(expr.argumentExpression)) ?
            strip(expr.argumentExpression).text : ts.isIdentifier(expr) ? expr.text : undefined;
        if (names.has(key)) {
          calls++;
          const arg = strip(n.arguments[0]);
          if (arg && ts.isStringLiteralLike(arg)) {
            // Profile selection accounts for these complete packages. Client
            // $on uses the private key builder even for a literal event name.
            if (arg.text === "internal/listener") listenerSites.push(rel + ":" + expr.getText());
            const pathClass = rel.startsWith("packages/sdk/server/") ? "sdk" :
              rel.startsWith("packages/acp/acp/") ? "acp" : key === "$on" ? "client" : "ordinary";
            if (pathClass === "ordinary") plain.add(arg.text);
            if (arg.text === "approval/request") named.set(rel, pathClass);
          } else {
            const entries = dynamic.get(rel) ?? [];
            entries.push(expr.getText()+"("+arg?.getText()+")");
            dynamic.set(rel,entries);
          }
        }
      }
      ts.forEachChild(n,visit);
    }
    visit(ast);
  }
  function walk(dir,source=false) {
    for (const e of fs.readdirSync(dir,{withFileTypes:true})) {
      const file = path.join(dir,e.name);
      if (e.isDirectory() && !excluded.has(e.name) && (source || e.name !== "lib")) walk(file,source || e.name === "src");
      else if (source && e.isFile() && /\.[cm]?[jt]sx?$/.test(e.name)) scan(file);
    }
  }
  for (const dir of ["packages","apps/cli","vendor"]) walk(path.join(root,dir));
  assert.deepEqual([...dynamic.keys()].sort(),Object.keys(indirect).sort());
  for (const [file,sites] of dynamic) assert.deepEqual(sites.sort(),[...indirect[file]].sort(),file);
  assert.deepEqual(Object.fromEntries(named),{
    "packages/acp/acp/src/index.ts":"acp","packages/client/ui-approval/src/client/index.ts":"client",
    "packages/sdk/server/src/server.ts":"sdk",
  });
  assert.deepEqual(listenerSites, ["vendor/cordis/src/events.ts:this.on"]);
  const synthetic = "packages/experimental/webworker-runtime/src/transport/synthetic-http.ts:res.once = res.on";
  assert.deepEqual(indirectReferences.sort(), [
    "packages/experimental/claude-code-mods/src/module.ts:{ on, hooks } = createOn(mod)",synthetic,synthetic,
  ].sort());
  return {plain:[...plain].sort(),files,calls,indirect:Object.values(indirect).flat().length};
};
