const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");

module.exports = function extract(compiler, pi, out) {
  const {ts, parse, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const pins = require("./sources.json");
  function source(file) {
    const key = "packages/coding-agent/src/" + file + ".ts";
    const bytes = fs.readFileSync(path.join(pi,key));
    assert.equal(createHash("sha256").update(bytes).digest("hex"),pins["pi:" + key]);
    return parse(bytes.toString());
  }
  const text = n => n.getText();
  const call = (n,name) => only(n,x => ts.isCallExpression(x) && text(x.expression) === name);
  const write = source("core/tools/write"), queue = source("core/tools/file-mutation-queue");
  const factory = decl(write,"createWriteToolDefinition");
  assert.equal(text(decl(factory,"ops").initializer),"options?.operations ?? defaultWriteOperations");
  const factoryFields = factory.body.statements.at(-1).expression.properties;
  const entry = factoryFields.find(f => f.name?.text === "execute");
  assert.deepEqual(entry.parameters[1].name.elements.map(text),["path","content"]);
  const absolute = decl(entry,"absolutePath").initializer;
  assert.equal(text(absolute),"resolveToCwd(path, ctx?.cwd || cwd)");
  assert.equal(text(decl(entry,"dir").initializer),"dirname(absolutePath)");
  const lock = call(entry,"withFileMutationQueue");
  assert.equal(text(lock.arguments[0]),"absolutePath");
  const body = lock.arguments[1].body.statements;
  const abort = decl(body[0],"throwIfAborted").initializer.body.statements[0];
  assert.ok(ts.isIfStatement(abort) && ts.isThrowStatement(abort.thenStatement));
  const abortPredicate = text(abort.expression);
  assert.equal(abortPredicate,"signal?.aborted");
  const ops = decl(write,"defaultWriteOperations").initializer;
  const mkdir = call(ops,"fsMkdir"), store = call(ops,"fsWriteFile");
  assert.deepEqual(mkdir.arguments.map(text),["dir","{ recursive: true }"]);
  assert.deepEqual(store.arguments.map(text),["path","content",'"utf-8"']);
  // Resolve the concrete local delegate, including the object spread that
  // follows execute. Both operations must have a single, known native sink.
  const renderers = source("core/tools/renderers/write");
  const spread = factoryFields.filter(ts.isSpreadAssignment);
  assert.deepEqual(spread.map(f => text(f.expression)),["writeRenderers"]);
  const presentation = decl(renderers,"writeRenderers").initializer.properties;
  assert.ok(presentation.every(ts.isMethodDeclaration));
  assert.deepEqual(presentation.map(f => text(f.name)),["renderCall","renderResult"]);
  assert.equal(factoryFields.filter(f => f.name && text(f.name) === "execute").length,1);
  function imported(local) {
    const spec = only(write, n => ts.isImportSpecifier(n) && n.name.text === local);
    return [spec.parent.parent.parent.moduleSpecifier.text, (spec.propertyName ?? spec.name).text];
  }
  assert.deepEqual(imported("writeRenderers"),["./renderers/write.ts","writeRenderers"]);
  assert.deepEqual(imported("fsMkdir"),["fs/promises","mkdir"]);
  assert.deepEqual(imported("fsWriteFile"),["fs/promises","writeFile"]);
  assert.deepEqual(ops.properties.map(f => text(f.name)),["writeFile","mkdir"]);
  const [writeDelegate, dirDelegate] = ops.properties.map(f => f.initializer);
  assert.ok(ts.isArrowFunction(writeDelegate) && ts.isArrowFunction(dirDelegate));
  assert.equal(writeDelegate.body,store);
  assert.equal(writeDelegate.parameters.length,2);
  assert.equal(dirDelegate.parameters.length,1);
  const chain = dirDelegate.body;
  assert.ok(ts.isCallExpression(chain) && ts.isPropertyAccessExpression(chain.expression));
  assert.equal(chain.expression.expression,mkdir);
  assert.equal(chain.expression.name.text,"then");
  assert.equal(chain.arguments.length,1);
  const continuation = chain.arguments[0];
  assert.ok(ts.isArrowFunction(continuation) && !continuation.parameters.length &&
    ts.isBlock(continuation.body) && !continuation.body.statements.length);
  function localOperand(node, parameters, leanNames) {
    assert.ok(ts.isIdentifier(node));
    const index = parameters.findIndex(p => ts.isIdentifier(p.name) && p.name.text === node.text);
    assert.ok(index >= 0, "Unbound native operand " + node.text);
    return leanNames[index];
  }
  const fileArgs = store.arguments.slice(0,2).map(n =>
    localOperand(n,writeDelegate.parameters,["destination","content"]));
  const dirArg = localOperand(mkdir.arguments[0],dirDelegate.parameters,["directory"]);
  const opts = mkdir.arguments[1].properties;
  assert.equal(opts.length,1);
  assert.equal(text(opts[0].name),"recursive");
  assert.ok([ts.SyntaxKind.TrueKeyword,ts.SyntaxKind.FalseKeyword].includes(opts[0].initializer.kind));
  assert.ok(ts.isStringLiteral(store.arguments[2]));
  const native = ["import PiStockWrite","namespace HarnessSecurity.PiWriteNativeSource",
    "inductive Request | realpath (path : String) | mkdir (path : String) (recursive : Bool)",
    "  | writeFile (path content encoding : String) deriving DecidableEq, Repr",
    "def delegate : PiStockWrite.Request → Request",
    "  | .mkdir directory => .mkdir "+dirArg+" "+text(opts[0].initializer),
    "  | .write destination content _ => .writeFile "+fileArgs.join(" ")+" "+JSON.stringify(store.arguments[2].text),
    "end HarnessSecurity.PiWriteNativeSource",""];
  fs.writeFileSync(path.join(out,"PiWriteNativeSource.lean"),native.join("\n"));
  let sample = 0;
  const plan = body.slice(1).map(stmt => {
    if (ts.isReturnStatement(stmt)) {
      const template = only(stmt,ts.isTemplateExpression);
      assert.equal(text(template.templateSpans[0].expression),"path");
      assert.equal(template.templateSpans[0].literal.text,"");
      return ".report " + JSON.stringify(template.head.text);
    }
    const expr = stmt.expression;
    if (ts.isCallExpression(expr)) {
      assert.equal(text(expr),"throwIfAborted()");
      return ".poll " + sample++;
    }
    assert.ok(ts.isAwaitExpression(expr));
    const c = expr.expression;
    if (text(c.expression) === "ops.mkdir") {
      assert.deepEqual(c.arguments.map(text),["dir"]);
      return ".mkdir";
    }
    assert.equal(text(c.expression),"ops.writeFile");
    assert.deepEqual(c.arguments.map(text),["absolutePath","content"]);
    return ".write";
  });
  const key = decl(queue,"getMutationQueueKey");
  assert.equal(text(decl(key,"resolvedPath").initializer),"resolve(filePath)");
  const attempt = key.body.statements.at(-1);
  assert.equal(text(attempt.tryBlock.statements[0].expression),"await realpath(resolvedPath)");
  const recovery = attempt.catchClause.block.statements;
  assert.equal(text(recovery[0].expression),"isMissingPathError(error)");
  assert.equal(text(recovery[0].thenStatement.statements[0].expression),"resolvedPath");
  assert.ok(ts.isThrowStatement(recovery[1]));
  const missing = text(decl(queue,"isMissingPathError").body.statements[0].expression)
    .replace('typeof error === "object"',"object").replace("error !== null","present")
    .replace('"code" in error',"hasCode").replaceAll("error.code","code");
  // Lower the complete queue-key method for the pinned string/IO fragment.
  // Bind operands through the source identifiers, rejecting unsupported forms.
  assert.equal(key.parameters.length,1);
  assert.equal(key.body.statements.length,2);
  const local = key.body.statements[0].declarationList.declarations;
  assert.equal(local.length,1);
  assert.equal(attempt.tryBlock.statements.length,1);
  assert.equal(recovery.length,2);
  assert.equal(recovery[0].thenStatement.statements.length,1);
  const param = text(key.parameters[0].name), binding = text(local[0].name);
  function operand(node,locals) {
    assert.ok(ts.isIdentifier(node) && locals.has(node.text));
    return locals.get(node.text);
  }
  function argument(expr,name,locals) {
    assert.ok(ts.isCallExpression(expr) && text(expr.expression)===name);
    assert.equal(expr.arguments.length,1);
    return operand(expr.arguments[0],locals);
  }
  const resolveArg = argument(local[0].initializer,"resolve",new Map([[param,"filePath"]]));
  const frame = new Map([[param,"filePath"],[binding,"resolved"]]);
  const readArg = argument(attempt.tryBlock.statements[0].expression.expression,"realpath",frame);
  const errorBinding = text(attempt.catchClause.variableDeclaration.name);
  const errors = new Map([[errorBinding,"error"]]);
  assert.equal(argument(recovery[0].expression,"isMissingPathError",errors),"error");
  assert.equal(operand(recovery[1].expression,errors),"error");
  const fallback = operand(recovery[0].thenStatement.statements[0].expression,frame);
  const program = ["import PiStockWrite", "namespace HarnessSecurity.PiWriteKeyProgram",
    "def getKey (resolve : String → String) (read : String → PiStockWrite.Resolution)",
    "    (filePath : String) : String × Option String :=",
    "  let resolved := resolve "+resolveArg,
    "  ("+readArg+", match read "+readArg+" with",
    "    | .canonical key => some key",
    "    | .failed obj present hasCode code =>",
    "      if Pure.piWriteMissing obj present hasCode code then some "+fallback+" else none)",
    "end HarnessSecurity.PiWriteKeyProgram",""];
  fs.writeFileSync(path.join(out,"PiWriteKeyProgram.lean"),program.join("\n"));
  const registered = decl(queue,"withFileMutationQueue");
  assert.equal(text(decl(registered,"currentQueue").initializer),"fileMutationQueues.get(key) ?? Promise.resolve()");
  assert.equal(text(decl(registered,"chainedQueue").initializer),"currentQueue.then(() => nextQueue)");
  assert.deepEqual(call(registered,"fileMutationQueues.set").arguments.map(text),["key","chainedQueue"]);
  assert.equal(text(decl(registered,"registration").initializer.expression),"registrationQueue.then");
  assert.equal(text(decl(registered,"key").initializer),"await getMutationQueueKey(filePath)");
  assert.equal(text(registered.body.statements.at(-2)),"await currentQueue;");
  const held = registered.body.statements.at(-1);
  assert.equal(text(held.tryBlock.statements[0].expression),"await fn()");
  assert.equal(text(held.finallyBlock.statements[0]),"releaseNext();");
  const cleanup=held.finallyBlock.statements[1];
  assert.equal(text(cleanup.expression),"fileMutationQueues.get(key) === chainedQueue");
  assert.deepEqual(call(cleanup,"fileMutationQueues.delete").arguments.map(text),["key"]);
  const paths=source("utils/paths");
  const resolution=decl(paths,"resolvePath").body.statements;
  assert.equal(text(resolution.at(-1).expression),"isAbsolute(normalized) ? nodeResolvePath(normalized) : nodeResolvePath(normalizedBaseDir, normalized)");
  assert.equal(text(decl(paths,"normalizedBaseDir").initializer),"normalizePath(baseDir)");
  const wrapper = decl(source("core/tools/path-utils"),"resolveToCwd");
  assert.equal(text(wrapper.body.statements[0].expression),"resolvePath(filePath, cwd, { normalizeUnicodeSpaces: true, stripAtPrefix: true })");
  const provider = source("core/tools/index"), session = source("core/agent-session");
  assert.equal(text(call(decl(provider,"createAllToolDefinitions"),"createWriteToolDefinition")),"createWriteToolDefinition(cwd, options?.write)");
  const opsDefault = decl(write,"writeSchema").initializer.arguments[0];
  assert.deepEqual(opsDefault.properties.map(f => [f.name.text,text(f.initializer.expression)]),[["path","Type.String"],["content","Type.String"]]);
  const options = call(session,"createAllToolDefinitions").arguments[1];
  assert.ok(!options.properties.some(p => ts.isSpreadAssignment(p) || p.name.text === "write"));
  const pure = [
    "function piWriteAborted(aborted: boolean): boolean { return " + abortPredicate.replace("signal?.aborted","aborted") + "; }",
    "function piWriteMissing(object: boolean, present: boolean, hasCode: boolean, code: string): boolean { return " + missing + "; }",
    "function piWriteCwd(ctx: string, cwd: string): string { if (ctx !== '') return ctx; return cwd; }"
  ];
  const data = ["namespace HarnessSecurity.PiStockWriteData",
    "inductive Action | poll (sample : Nat) | mkdir | write | report (prefixText : String) deriving DecidableEq, Repr",
    "def plan : List Action := [" + plan.join(",") + "]",
    "def writeEncoding := " + text(store.arguments[2]),
    "end HarnessSecurity.PiStockWriteData"];
  fs.writeFileSync(path.join(out,"PiStockWriteProgram.ts"),pure.join("\n") + "\n");
  fs.writeFileSync(path.join(out,"PiStockWriteData.lean"),data.join("\n") + "\n");
};
