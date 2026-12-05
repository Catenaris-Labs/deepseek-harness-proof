// Project the nested JS try/catch/finally tree. File operations keep their
// order, exception binders and cleanup precedence in the generated Lean term.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = function extract(compiler, dsh, out) {
  const { ts, decl, pinned } = require("../lemmascript-catalog/source.cjs")(compiler);
  const { file } = require("./source-fixture.cjs")(compiler, dsh);
  const engine = file("session/session-persistence-jsonl/src/index.ts");
  const storage = file("session/session-persistence-jsonl/src/storage.ts");
  const append = pinned(decl(engine, "appendLines"), "8c08357bf23f2e4bef31b3d8a634c494063503db426aa5af0d78cf786d748fea");
  const repair = pinned(decl(engine, "rollbackAppend"), "550d9a03fe1bb320683c519fd276d71abd19721e531ed27d6e02e5c6865a525c");
  const persist = pinned(decl(storage, "persistContiguous"), "8177fccf6e14eedd8989474266ab89da7920a66f2df144be366aeb7e2a43abbd");
  pinned(decl(engine, "persistBatch"), "74b694b3615afd3b9c002000eb6f5a428cf678484cd090e652ddf0d478741bcc");
  pinned(decl(storage, "drainBuffered"), "da3853c1d55fa6a4cba092dbe2aef21958c4853c91151447fe962ee126cc4c21");

  function program(block, repairing) {
    const emit = child => program(child, repairing);
    const terms = [];
    for (const stmt of block.statements) {
      if (ts.isTryStatement(stmt)) {
        let term = emit(stmt.tryBlock);
        if (stmt.catchClause) {
          const binder = stmt.catchClause.variableDeclaration.name.getText();
          term = "(catching " + term + " (fun " + binder + " => " + emit(stmt.catchClause.block) + "))";
        }
        if (stmt.finallyBlock) term = "(finishing " + term + " " + emit(stmt.finallyBlock) + ")";
        terms.push(term);
        continue;
      }
      if (ts.isThrowStatement(stmt)) {
        const value = stmt.expression;
        if (ts.isIdentifier(value)) terms.push("(throwing " + value.text + ")");
        else {
          assert.equal(value.expression.getText(), "AggregateError");
          const errors = value.arguments[0].elements.map(e => e.getText());
          terms.push("(throwing (" + errors.join(" ++ ") + "))");
        }
        continue;
      }
      let expression;
      if (ts.isVariableStatement(stmt)) {
        const binding = stmt.declarationList.declarations[0];
        // The verified close-once closure is interpreted by invoke .closeAppend.
        // logPath is fixed and computed without I/O on this domain.
        if (["closed", "path", "closeAppendHandle"].includes(binding.name.getText())) continue;
        expression = binding.initializer;
      } else expression = stmt.expression;
      assert.ok(ts.isAwaitExpression(expression));
      const call = expression.expression;
      const name = call.expression.getText();
      const ops = {
        "this.encodeEventBatch": "encode", open: repairing ? "openRepair" : "openAppend",
        "handle.stat": "stat", "handle.writeFile": "write", "handle.truncate": "truncate",
        "handle.sync": repairing ? "syncRepair" : "syncAppend",
        "handle.close": "closeRepair", closeAppendHandle: "closeAppend"
      };
      if (name === "this.rollbackAppend") terms.push("(rollback op)");
      else {
        assert.ok(Object.hasOwn(ops, name), name);
        terms.push("(op ." + ops[name] + ")");
      }
    }
    return terms.reduceRight((rest, term) => rest ? "(seq " + term + " " + rest + ")" : term, "");
  }

  const commitTail = persist.body.statements.slice(-5).map(stmt => stmt.getText());
  assert.deepEqual(commitTail, [
    "await this.storage.persistBatch(this.header, batch, this.state.materialized, this.state.inheritedEventCount)",
    "this.state.materialized = true", "this.state.cursor += batch.length",
    "this.state.primed = undefined", "this.observedLength = this.state.cursor"
  ]);
  fs.writeFileSync(path.join(out, "JournalRetryFlow.lean"), [
    "import JournalIO", "namespace HarnessSecurity.JournalIO",
    "def rollback (op : Op → Program) : Program := " + program(repair.body, true),
    "def append (op : Op → Program) : Program := " + program(append.body, false),
    "end HarnessSecurity.JournalIO", ""
  ].join("\n"));
  // Project cursor arithmetic for a validated non-empty batch. The awaited
  // persistBatch call above must have returned before this expression runs.
  const cursor = persist.body.statements.at(-3).expression;
  assert.equal(cursor.operatorToken.kind, ts.SyntaxKind.PlusEqualsToken);
  fs.writeFileSync(path.join(out, "JournalCursorProgram.ts"),
    "function afterJournalAppend(cursor: number, count: number): number { return cursor " +
    cursor.operatorToken.getText().slice(0, -1) + " count; }\n");
};
