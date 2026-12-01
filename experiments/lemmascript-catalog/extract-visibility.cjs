const fs = require("node:fs");
const path = require("node:path");
const [compiler, upstream, out] = process.argv.slice(2);
const {ts, parse, only, decl} = require("./source.cjs")(compiler);
const tree = parse(fs.readFileSync(path.join(upstream, "packages/core/tools/src/index.ts"), "utf8"));
const guard = only(decl(tree, "admits"), ts.isIfStatement);
const rhs = guard.expression.getText().replace("filter.allow !== undefined", "hasAllow")
  .replace("filter.allow.has(name)", "inAllow").replace("filter.deny !== undefined", "hasDeny")
  .replace("filter.deny.has(name)", "inDeny");
const view = only(tree, n => ts.isMethodDeclaration(n) && n.name.getText() === "view");
const loops = view.body.statements.filter(n => ts.isForOfStatement(n) || ts.isIfStatement(n));
if (loops.map(n => n.expression.getText()).join("|") !== "layers|inherited|own !== undefined")
  throw Error("Unexpected shadowing order");
const inherited = only(loops[0], n => ts.isCallExpression(n) && n.expression.getText() === "inherited.set");
const restriction = only(loops[1], ts.isIfStatement);
if (inherited.arguments[1].getText() !== "registration" ||
    restriction.expression.getText() !== "layers.every(layer => layer.admits(name))")
  throw Error("Unexpected inherited lookup");
for (const loop of loops.slice(1))
  only(loop, n => ts.isCallExpression(n) && n.expression.getText() === "visible.set" &&
    n.arguments.map(a => a.getText()).join(",") === "name,registration.definition");
const snapshot = decl(tree, "resolve");
const same = only(snapshot, n => ts.isIfStatement(n) && n.expression.getText().includes("current.visible.get(name)"));
const closed = only(snapshot, n => ts.isIfStatement(n) && n.expression.getText().includes("scope !== agent"));
const matches = same.expression.getText().replace("current.visible.get(name) === definition", "sameDefinition")
  .replace("current.registrations.get(name) === view.registrations.get(name)", "sameRegistration");
fs.writeFileSync(path.join(out, "VisibilityProgram.ts"), [
 "function rejectsName(hasAllow: boolean, inAllow: boolean, hasDeny: boolean, inDeny: boolean): boolean { return " + rhs + "; }",
 // Map.set overwrites the previous value for this key. Supply the nearest
 // inherited registration and the current scope's own lookup independently.
 "function visibleSlot(global: boolean, ancestor: boolean, own: boolean, allowed: boolean): string {",
 "  if (own) return 'own';", "  if (!allowed) return 'missing';",
 "  if (ancestor) return 'ancestor';", "  if (global) return 'global';", "  return 'missing';", "}",
 "function snapshotMatch(closed: boolean, otherScope: boolean, sameDefinition: boolean, sameRegistration: boolean): boolean {",
 "  if (" + closed.expression.getText().replace("scope !== agent", "otherScope") + ") return false;",
 "  return " + matches + ";", "}", ""
].join("\n"));
