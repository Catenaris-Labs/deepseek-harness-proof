// A closed front end for the two dsh functions. Unknown statements are errors.
// Pattern matching uses TS tokens, so comments and formatting are immaterial.
const fs = require("node:fs");
const path = require("node:path");
const { createRequire } = require("node:module");
const [compiler, upstream, dest] = process.argv.slice(2);
const ts = createRequire(path.resolve(compiler, "package.json"))("typescript");
const parse = text => ts.createSourceFile("input.ts", text, ts.ScriptTarget.Latest, true);
function tokens(node) {
  const children = node.getChildren();
  if (!children.length) return [node.getText()];
  return children.flatMap(tokens);
}
function key(node) { return JSON.stringify(tokens(node)); }
function stmt(text) { return parse(text).statements[0]; }
function expect(node, pattern) {
  if (!node || key(node) !== key(stmt(pattern)))
    throw Error("Unsupported source statement: " + (node?.getText() ?? "<missing>"));
}
function readFunction(file, name) {
  const source = parse(fs.readFileSync(path.join(upstream, "packages/core/session/src", file), "utf8"));
  return source.statements.find(n => ts.isFunctionDeclaration(n) && n.name.text === name);
}
const recovery = readFunction("repair.ts", "interruptedInboxRestores");
const move = readFunction("types.ts", "queuedMoveSource");
const body = recovery.body.statements;
if (body.length !== 8 || move.body.statements.length !== 4) throw Error("Unsupported function body");
expect(body[0], "type Splice = SessionEventMap['agent/inbox/spliced']");
const targetArray = body[1].declarationList.declarations[0].initializer.expression;
const lanes = targetArray.elements.map(e => e.text);
if (lanes.length !== 2 || new Set(lanes).size !== 2 || !lanes.every(l => ["next-step","next-turn"].includes(l)))
  throw Error("Unsupported target lanes");
expect(body[1], "const targets = [" + targetArray.elements.map(e => e.getText()).join(",") + "] as const");
expect(body[2], "const pending: Record<Splice['target'], UserMessage[]> = { 'next-step': [], 'next-turn': [] }");
expect(body[3], "const claimed = new Map<MessageId, { message: UserMessage; target: Splice['target'] }>()");
expect(body[5], "const restores: Splice[] = []");
expect(body[7], "return restores");

function loop(statement, iterator, source) {
  if (!ts.isForOfStatement(statement) || statement.awaitModifier || !ts.isBlock(statement.statement)
      || statement.initializer.getText() !== "const " + iterator || statement.expression.getText() !== source)
    throw Error("Unexpected loop: " + statement.getText());
  return statement.statement.statements;
}
const output = loop(body[6], "target", "targets");
if (output.length !== 2) throw Error("Unsupported recovery output");
expect(output[0], "const inserted = [...claimed.values()].filter(claim => claim.target === target).map(claim => claim.message)");
expect(output[1], "if (inserted.length !== 0) restores.push({ target, start: 0, inserted })");

// Labels and instruction order are read from the switch, including fall-through.
const ops = [
  ["const message = queuedMoveSource(pending['next-turn'], pending['next-step'].length, event)", "loadMove"],
  ["pending['next-turn'].splice(event.data.from, 1)", "removeMove"],
  ["pending['next-step'].push(message)", "appendMove"],
  ["const { target, start, removedCount = 0, inserted, outcome } = event.data", "readSplice"],
  ["const removed = pending[target].splice(start, removedCount, ...inserted)", "spliceQueue"],
  ["if (outcome === undefined && inserted.length === 0) { for (const message of removed) claimed.set(message.id, { message, target }) }", "registerRemoved"],
  ["for (const message of inserted) claimed.delete(message.id)", "forgetInserted"],
  ["claimed.delete(event.data.id)", "forgetId"],
  ["claimed.clear()", "clearClaims"],
];
const byStatement = new Map(ops.map(([pattern, name]) => [key(stmt(pattern)), name]));
const eventLoop = loop(body[4], "event", "events");
const sw = eventLoop[0];
if (eventLoop.length !== 1 || !ts.isSwitchStatement(sw) || sw.expression.getText() !== "event.type")
  throw Error("Unsupported event dispatch");
let pendingLabels = [], dispatch = [], sawDefault = false;
for (const clause of sw.caseBlock.clauses) {
  if (ts.isDefaultClause(clause)) {
    if (pendingLabels.length || clause.statements.length !== 1) throw Error("Unexpected default");
    expect(clause.statements[0], "break");
    sawDefault = true;
    continue;
  }
  if (sawDefault || !ts.isStringLiteral(clause.expression)) throw Error("Unexpected case");
  pendingLabels.push(clause.expression.text);
  if (!clause.statements.length) continue;
  const statements = clause.statements.length === 1 && ts.isBlock(clause.statements[0])
    ? clause.statements[0].statements : clause.statements;
  expect(statements.at(-1), "break");
  const instructions = statements.slice(0,-1).map(s => {
    const op = byStatement.get(key(s));
    if (!op) throw Error("Unsupported event operation: " + s.getText());
    return op;
  });
  dispatch.push({ tags: pendingLabels, instructions });
  pendingLabels = [];
}
if (!sawDefault || pendingLabels.length) throw Error("Incomplete switch");

// Check the actual helper as well: a validation failure aborts the whole replay.
const mb = move.body.statements;
expect(mb[0], "const { from, to, message } = event.data");
expect(mb[1], "const queued = queue[from]");
const condition = mb[2].expression;
expect(mb[2], 'if (!Number.isSafeInteger(from) || !queued || queued.id !== message.id || to !== nextStepLength) { throw new Error(`invalid persisted inbox move at session seq ${event.seq}`) }');
expect(mb[3], "return queued");
const moveCheck = condition.getText()
  .replace("Number.isSafeInteger(from)", "safeIndex").replace("!queued", "!found")
  .replace("queued.id", "sourceId").replace("message.id", "requestedId");
const str = JSON.stringify;
const code = [
  "type RecoveryOp = " + ops.map(([,name]) => str(name)).join(" | "),
  "function eventOps(tag: string): RecoveryOp[] {",
  ...dispatch.map(({tags,instructions}) => "  if (" + tags.map(t => "tag === " + str(t)).join(" || ") + ") return [" + instructions.map(t=>str(t)).join(", ") + "];"),
  "  return [];", "}",
  "function targetOrder(): string[] { return " + str(lanes) + "; }",
  "function invalidMove(safeIndex: boolean, found: boolean, sourceId: string, requestedId: string, to: number, nextStepLength: number): boolean {",
  "  return " + moveCheck, "}", ""
];
fs.writeFileSync(path.join(dest, "RecoveryProgram.ts"), code.join("\n"));
