// The normal cross-lane move in steerQueued appends exactly one journal row.
// Only the presence of a fully committed row is an input to replay.
const fs = require("node:fs"), path = require("node:path");
const [compiler, upstream, out] = process.argv.slice(2);
const {ts, parse, only, decl} = require("./source.cjs")(compiler);
const tree = parse(fs.readFileSync(path.join(upstream,"packages/core/agent-loop/src/inbox.ts"),"utf8"));
const method = decl(tree,"steerQueued");
const branch = only(method, n => ts.isIfStatement(n) && n.expression.getText() === "afterAbort");
const [statement] = branch.elseStatement.statements;
const call = statement.expression;
if (branch.elseStatement.statements.length !== 1 || call.expression.getText() !== "this.session.append" ||
    call.arguments[1].properties.map(p => p.getText()).join("|") !== "from|to: state['next-step'].length|message")
  throw Error("unexpected cross-lane journal format");
fs.writeFileSync(path.join(out,"MoveProgram.ts"),
  "function moveTag(): string { return " + call.arguments[0].getText() + "; }\n");
