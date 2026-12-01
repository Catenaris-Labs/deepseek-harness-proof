// Project the order of keys and the terminal event from the production Map.
// Reject any statement outside the projection we know how to translate.
const fs = require("node:fs");
const path = require("node:path");
const { createRequire } = require("node:module");
const [compiler, upstream, output] = process.argv.slice(2);
const ts = createRequire(path.resolve(compiler, "package.json"))("typescript");
const parse = text => ts.createSourceFile("jobs.ts", text, ts.ScriptTarget.Latest, true);
const file = path.join(upstream, "packages/jobs/jobs-local/src/recovery.ts");
const decls = parse(fs.readFileSync(file, "utf8")).statements
  .filter(n => ts.isFunctionDeclaration(n) && n.name?.text === "interruptedJobs");
if (decls.length !== 1) throw Error("expected interruptedJobs");
const body = decls[0].body.statements;
function tokens(node) {
  const children = node.getChildren();
  return children.length ? children.flatMap(tokens) : [node.getText()];
}
function expect(node, code) {
  if (!node || JSON.stringify(tokens(node)) !== JSON.stringify(tokens(parse(code).statements[0]))) {
    throw Error("unrecognized job recovery statement: " + node?.getText());
  }
}
if (body.length !== 3) throw Error("unexpected job recovery body");
expect(body[0], "const pending = new Map<JobId, JobRegisteredData>()");
const loop = body[1];
if (!ts.isForOfStatement(loop) || loop.awaitModifier || loop.initializer.getText() !== "const event" ||
    loop.expression.getText() !== "events" || !ts.isBlock(loop.statement)) throw Error("unexpected job journal scan");
const branches = loop.statement.statements;
if (branches.length !== 2) throw Error("unexpected number of job branches");
const ops = branches.map(branch => {
  if (!ts.isIfStatement(branch) || branch.elseStatement) throw Error("expected guarded map update");
  const tag = branch.expression.left?.right;
  if (!tag || !ts.isStringLiteral(tag)) throw Error("expected a literal job event tag");
  const condition = branch.expression.getText();
  const update = branch.thenStatement.getText();
  const op = update === "pending.set(event.data.jobId, event.data)" ? "insert" :
    update === "pending.delete(event.data.jobId)" ? "erase" : undefined;
  if (!op) throw Error("unexpected map operation: " + update);
  expect(branch, "if (event.type === " + tag.getText() + " && event.data.owner === owner) " + update);
  return { tag: tag.text, check: condition.replace("event.type", "tag").replace("event.data.owner", "eventOwner"), op };
});
if (ops[0].tag === ops[1].tag) throw Error("job branches must have disjoint event tags");
expect(body[2], "return [...pending.values()].filter(job => !retained(job.jobId)).map(job => ({" +
  "...job, status: 'failed', cause: 'interrupted', producerReported: false, finishedAt: now," +
  "detail: 'Host interrupted before a producer outcome was recorded', }))");
const retained = body[2].expression.expression.expression.arguments[0].body.getText();
const generated = [
  "function jobVisit(pending: string[], owner: string, tag: string, eventOwner: string, jobId: string): string[] {",
  ...ops.flatMap(({check, op}) => op === "erase" ?
    ["  if (" + check + ") return pending.filter(id => id !== jobId);"] :
    ["  if (" + check + ") {", "    if (pending.includes(jobId)) return pending;",
     "    return pending.concat([jobId]);", "  }"]),
  "  return pending;", "}", "function jobEmit(retained: boolean): boolean { return " +
    retained.replace("retained(job.jobId)", "retained") + "; }", ""
].join("\n");
fs.writeFileSync(path.join(output, "JobProgram.ts"), generated);
