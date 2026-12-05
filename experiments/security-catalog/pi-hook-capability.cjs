// The capability being tracked is the extension's own ExtensionAPI object.
// Inspect each use, including closures kept after initialization. Unknown
// aliases, computed access and data flows out of the reviewed helpers fail.
const assert = require("node:assert/strict");

module.exports = function capability({ts, pi, decl}) {
  const loader = pi("coding-agent/src/core/extensions/loader.ts");
  const api = decl(decl(loader,"createExtensionAPI"),"api").initializer.expression;
  const methods = new Map(api.properties.filter(ts.isMethodDeclaration).map(n => [n.name.text,n]));
  const target = methods.get("on");
  const body = target.body.statements;
  assert.equal(body[2].declarationList.declarations[0].initializer.getText(),"extension.handlers.get(event) ?? []");
  assert.equal(body[3].expression.getText(),"list.push(registeredHandler)");
  assert.equal(body[4].expression.getText(),"extension.handlers.set(event, list)");
  const create = decl(loader,"createExtension");
  const record = create.body.statements.at(-1).expression;
  assert.equal(record.properties.find(p => p.name?.text === "handlers").initializer.getText(),"new Map()");
  function walk(node, fn) { fn(node); ts.forEachChild(node, n => walk(n,fn)); }
  // For these methods, no receiver or handler map is passed out of the loader.
  const allowedFields = new Set(["tools","sourceInfo","commands","path","toolRenderers"]);
  function checkMethod(name) {
    const node = methods.get(name);
    assert.ok(node,"unrecognized ExtensionAPI method: " + name);
    if (name === "on") return;
    walk(node.body, n => {
      if (ts.isIdentifier(n) && n.text === "extension") {
        const a = n.parent;
        assert.ok(ts.isPropertyAccessExpression(a) && a.expression === n && allowedFields.has(a.name.text),
          "review loader method " + name + ": " + a.getText());
      }
      assert.ok(!(ts.isIdentifier(n) && n.text === "api") && n.kind !== ts.SyntaxKind.ThisKeyword);
    });
  }
  const toolTree = pi("coding-agent/src/extensions/tool-search/tool.ts");
  const definition = decl(toolTree,"createToolSearchToolDefinition");
  const search = decl(toolTree,"searchAndLoad");
  function checkSearch() {
    walk(definition.body,n => {
      if (!ts.isIdentifier(n) || n.text !== "options") return;
      const a = n.parent;
      assert.ok(ts.isPropertyAccessExpression(a) && a.expression === n && a.name.text === "tools");
      const use = a.parent;
      assert.ok((ts.isConditionalExpression(use) && use.condition === a) ||
        (ts.isCallExpression(use) && use.expression.getText() === "searchAndLoad" && use.arguments[0] === a));
    });
    walk(search.body,n => {
      if (!ts.isIdentifier(n) || n.text !== "tools") return;
      const a = n.parent;
      assert.ok(ts.isPropertyAccessExpression(a) && a.expression === n &&
        ts.isCallExpression(a.parent) && a.parent.expression === a);
      checkMethod(a.name.text);
      assert.notEqual(a.name.text,"on");
    });
  }
  return function analyze(tree, path) {
    const events = [];
    walk(tree,n => {
      if (!ts.isIdentifier(n) || n.text !== "pi") return;
      const a = n.parent;
      if (ts.isParameter(a) && a.name === n) return;
      if (ts.isPropertyAccessExpression(a) && a.expression === n) {
        const call = a.parent;
        assert.ok(ts.isCallExpression(call) && call.expression === a);
        checkMethod(a.name.text);
        if (a.name.text === "on") {
          assert.ok(ts.isStringLiteral(call.arguments[0]));
          // The native factory performs each of these registrations eagerly,
          // directly in its returned function (no branch or deferred callback).
          const stmt = call.parent;
          assert.ok(ts.isExpressionStatement(stmt) && ts.isBlock(stmt.parent) &&
            ts.isArrowFunction(stmt.parent.parent) && ts.isReturnStatement(stmt.parent.parent.parent));
          events.push(call.arguments[0].getText());
        }
        return;
      }
      if (path === "./codemode/index.ts" && ts.isCallExpression(a) &&
          ["readMode","readInlineBudget"].includes(a.expression.getText()) && a.arguments[0] === n) {
        assert.equal(decl(tree,a.expression.getText()).parameters[0].name.text,"pi");
        return; // The same traversal checks both helper bodies.
      }
      assert.equal(path,"./tool-search/index.ts");
      assert.ok(ts.isPropertyAssignment(a) && a.initializer === n && a.name.text === "tools");
      const obj = a.parent, caller = obj.parent;
      assert.ok(ts.isCallExpression(caller) && caller.arguments[0] === obj &&
        caller.expression.getText() === "createToolSearchToolDefinition");
      assert.ok(tree.statements.some(s => ts.isImportDeclaration(s) && s.moduleSpecifier.text === "./tool.ts" &&
        s.importClause?.namedBindings?.elements.some(e => e.name.text === caller.expression.getText() && !e.propertyName)));
      checkSearch();
    });
    return events;
  };
};
