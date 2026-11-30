// Copy the two production predicates verbatim into top-level functions for lsc.
const fs = require("node:fs");
const path = require("node:path");
const { createRequire } = require("node:module");
const [compilerDir, upstream, out] = process.argv.slice(2);
const ts = createRequire(path.resolve(compilerDir, "package.json"))("typescript");

function source(file) {
  const text = fs.readFileSync(path.join(upstream, file), "utf8");
  return ts.createSourceFile(file, text, ts.ScriptTarget.Latest, true);
}

function only(root, matches, label) {
  const found = [];
  function visit(node) {
    if (matches(node)) found.push(node);
    ts.forEachChild(node, visit);
  }
  visit(root);
  if (found.length !== 1) throw Error(`Expected one ${label}, found ${found.length}`);
  return found[0];
}

const writer = source("packages/core/agent-loop/src/inbox.ts");
const inbox = only(writer, n => ts.isClassDeclaration(n) && n.name?.text === "ReactLoopInbox", "inbox class");
const mutate = only(inbox, n => ts.isMethodDeclaration(n) && n.name.getText() === "mutate", "mutate method");
const outcome = only(mutate, n => ts.isVariableDeclaration(n) && n.name.getText() === "outcome", "outcome initializer");

const reader = source("packages/core/session/src/repair.ts");
const restore = only(reader, n => ts.isFunctionDeclaration(n) && n.name?.text === "interruptedInboxRestores", "recovery function");
const register = only(restore, n => ts.isCallExpression(n) && n.expression.getText() === "claimed.set", "claim registration");
let guard = register.parent;
while (guard && !ts.isIfStatement(guard)) guard = guard.parent;
if (!guard || register.pos < guard.thenStatement.pos || register.end > guard.thenStatement.end)
  throw Error("Expected claim registration in the guarded then branch");

// The reader only uses the length. Represent messages by IDs; the proof
// accounts for this projection for arbitrary arrays and element-to-ID maps.
const selected = `function journalOutcome(discardRemoved: boolean, actualDeleteCount: number): string | undefined {
  return ${outcome.initializer.getText(writer)}
}

function recordsClaim(outcome: string | undefined, inserted: string[]): boolean {
  return ${guard.expression.getText(reader)}
}
`;
fs.writeFileSync(path.join(out, "inbox.ts"), selected);
