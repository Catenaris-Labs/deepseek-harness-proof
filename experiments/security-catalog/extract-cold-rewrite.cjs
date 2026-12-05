const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = function extract(compiler, root, out) {
  const {ts, decl, only, pinned} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file} = require("./source-fixture.cjs")(compiler, root);
  const engine = file("session/session-persistence-jsonl/src/index.ts");
  const storage = file("session/session-persistence-jsonl/src/storage.ts");
  const open = pinned(decl(engine, "open"), "743808f298d2746bb3f54dc84e09e28860ea359c462e3f07214f3301f98a10ac");
  const persist = pinned(decl(storage, "persistContiguous"), "8177fccf6e14eedd8989474266ab89da7920a66f2df144be366aeb7e2a43abbd");
  pinned(decl(engine, "repair"), "cfb243eb70876564b5f998aa527333d0eb92f0b3e7ed89cf4045855d0e37c072");
  pinned(decl(engine, "truncateTornTail"), "f2a2d2405ee1f6745785050d3c7715f241459d4c9e9ca467f6fe66ce9f4fb977");
  const handle = only(open, n => ts.isNewExpression(n) && n.expression.getText() === "JsonlSessionHandle" &&
    n.arguments[3].text === "write");
  const fields = Object.fromEntries(handle.arguments[4].properties.map(p => [p.name.getText(), p.initializer.getText()]));
  assert.deepEqual([fields.cursor,fields.tornTruncateTo,fields.recoveredTail,fields.materialized],
    ["stored.events.length","stored.tornTruncateTo","stored.recoveredTail","true"]);
  const guards = ["batch.length", "this.state.recoveredTail.length"].map(expr =>
    only(persist, n => ts.isIfStatement(n) && n.expression.left?.getText() === expr).expression);
  const functions = guards.map((g, i) => "function " + ["coldSkipAppend","coldRewritePending"][i] +
    "(count: number): boolean { return count " + g.operatorToken.getText() + " " + g.right.getText() + "; }");
  const validate = pinned(decl(file("session/session-persistence/src/storage-contract.ts"),"assertContiguous"),
    "27acb7c2928a87a8970b9a8f2441851860f78928d5571af8affc5d71fc1aa31e");
  const mismatch = only(validate, ts.isIfStatement).expression;
  assert.equal(mismatch.left.getText(),"event.seq");
  assert.equal(mismatch.right.getText(),"cursor + index");
  functions.push("function coldBadSeq(seq: number, cursor: number, index: number): boolean { return seq " +
    mismatch.operatorToken.getText() + " " + mismatch.right.getText() + "; }");
  fs.writeFileSync(path.join(out,"ColdRewriteProgram.ts"), functions.join("\n") + "\n");

  const stages = [];
  for (const stmt of persist.body.statements) {
    if (ts.isIfStatement(stmt) && stmt.expression.getText().endsWith("!== undefined")) {
      const body = stmt.thenStatement.statements;
      const field = stmt.expression.left.getText();
      const name = {"this.state.tornTruncateTo":"trim","this.state.recoveredTail":"replay"}[field];
      assert.ok(name);
      assert.equal(body[1].getText(), field + " = undefined");
      const action = ts.isIfStatement(body[0]) ? body[0].thenStatement.statements[0] : body[0];
      assert.equal(action.expression.expression.expression.getText(),
        name === "trim" ? "this.storage.truncateTornTail" : "this.storage.persistBatch");
      stages.push(name);
    } else if (stmt.expression?.expression?.expression?.getText() === "this.storage.persistBatch") {
      assert.equal(stmt.expression.expression.arguments[1].getText(), "batch");
      stages.push("fresh");
    }
  }
  assert.deepEqual(stages, ["trim","replay","fresh"]);
  fs.writeFileSync(path.join(out,"ColdRewriteOrder.lean"), [
    "namespace HarnessSecurity.ColdRewrite",
    "def order (bind : (α → β) → (α → β) → (α → β)) (trim replay fresh : α → β) : α → β :=",
    "  " + stages.reduceRight((rest, x) => rest ? "(bind " + x + " " + rest + ")" : x, ""),
    "end HarnessSecurity.ColdRewrite", ""
  ].join("\n"));
};
