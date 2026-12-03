// Project the public, fixed-base Messages endpoint. URL parsing of this single
// literal is a host operation; the fetch suffix and request fields come from TS.
const assert = require("node:assert/strict");

module.exports = function extractInference({ts, dsh, decl, only, call, field, write}) {
  const proto = name => dsh("llm/llm-deepseek/src/" + name + ".ts");
  const config = proto("config");
  const base = decl(config, "PUBLIC_BASE_URL").initializer.text;
  assert.equal(decl(decl(config, "resolveAdapterOptions"), "baseURL").initializer.getText(),
    "config.baseURL ?? environment?.get(BASE_URL_ENV)?.value ?? PUBLIC_BASE_URL");
  const api = proto("messages-api");
  const root = decl(api, "messagesApiRoot");
  const trim = decl(root, "base").initializer;
  assert.equal(trim.getText(), "baseURL.replace(/\\/+$/u, '')");
  const branch = root.body.statements.at(-1).expression;
  assert.equal(branch.condition.expression.getText(), "new URL(base).pathname.endsWith");
  assert.equal(branch.whenTrue.getText(), "base");
  assert.equal(branch.whenFalse.head.text, "");
  assert.equal(branch.whenFalse.templateSpans[0].expression.getText(), "base");
  const normalized = base.replace(/\/+$/u, "");
  const version = branch.condition.arguments[0].text;
  const apiRoot = new URL(normalized).pathname.endsWith(version) ? normalized :
    normalized + branch.whenFalse.templateSpans[0].literal.text;

  const adapter = proto("adapter");
  const request = decl(adapter, "request");
  const authorize = call(request, "this.dependencies.resolveAuth");
  assert.deepEqual(authorize.arguments.map(x => x.getText()), ["connection","connection.baseURL"]);
  assert.equal(request.body.statements[3].getText(),
    "if (auth === undefined) throw this.missingCredential(connection, options.provider)");
  const live = decl(request, "live");
  assert.equal(live.initializer.getText(), "auth.revoked === undefined ? signal : AbortSignal.any([signal, auth.revoked])");
  const loop = only(request, ts.isWhileStatement);
  const send = call(loop, "fetch");
  const attempt = loop.statement.statements.map(n => n.getText());
  assert.equal(attempt[0], "live.throwIfAborted()");
  assert.equal(attempt[attempt.findIndex(s => s.startsWith("const betas =")) - 1], "live.throwIfAborted()");
  assert.ok(only(loop, n => ts.isContinueStatement(n) && n.parent.getText().startsWith("if (await files.retry(detail))")).pos > send.pos);
  assert.ok(authorize.end < loop.pos);
  const [url, init] = send.arguments;
  assert.equal(url.head.text, "");
  assert.equal(url.templateSpans.length, 1);
  assert.equal(url.templateSpans[0].expression.getText(), "messagesApiRoot(connection.baseURL)");
  assert.deepEqual(init.properties.map(p => p.name.getText()), ["method","signal","body","redirect","headers"]);
  assert.equal(field(init,"signal").getText(), "live");
  assert.equal(field(init,"body").getText(), "extensions.payload");
  const headers = field(init, "headers").properties;
  assert.deepEqual(headers.map(p => p.name?.text ?? p.expression.getText()), [
    "attributionHeaders()", "content-type", "accept", "auth.headers", "anthropic-version",
    "betas.length === 0 ? {} : { 'anthropic-beta': betas.join(',') }",
    "x-deepseek-harness-user-id", "options.sessionId === undefined ? {} : { 'x-deepseek-harness-session-id': String(options.sessionId) }",
    "requestIdentity.purpose === 'compaction' ? { 'x-deepseek-harness-compact': '1' } : {}"]);
  assert.equal(headers[6].initializer.getText(), "this.dependencies.resolveUserId()");
  assert.ok(call(decl(adapter,"generate"), "this.request").arguments[1].getText() === "connection");
  for (const method of ["prepareCall","stream"]) {
    assert.equal(call(decl(adapter,method),"this.generate").arguments[1].getText(), "connection");
  }
  const injected = only(decl(proto("host"),"registerDeepSeekProvider"),
    n => ts.isNewExpression(n) && n.expression.getText() === "DeepSeekAdapter").arguments[0].properties;
  assert.equal(injected[0].getText(), "...dependencies");
  assert.ok(injected.slice(1).every(p => p.name && p.name.getText() !== "resolveAuth"));
  for (const route of ["account","api-key"]) {
    const plugin = dsh("llm/llm-deepseek-" + route + "/src/index.ts");
    const options = call(decl(plugin,"apply"),"registerDeepSeekProvider").arguments[2];
    assert.equal(options.properties.find(p => p.name?.text === "resolveAuth").getText(), "resolveAuth");
    if (route === "account") {
      const resolve = decl(plugin,"resolveAuth");
      assert.deepEqual(call(resolve,"requestCredential").arguments.map(x=>x.getText()),["connection.baseURL","endpoint"]);
      assert.equal(resolve.initializer.body.statements.at(-1).expression.properties[0].getText(), "...credential");
    }
  }
  const requestFiles = only(proto("request-files"), n => ts.isClassDeclaration(n) && n.name?.text === "RequestFiles");
  assert.equal(only(requestFiles,n => ts.isPropertyDeclaration(n) && n.name.text === "retried").initializer.getText(), "false");
  const retry = decl(requestFiles,"retry").body.statements;
  assert.deepEqual(retry.slice(-3).map(n=>n.getText()), ["if (this.retried) return false","this.retried = true","return true"]);
  assert.equal(retry[0].getText(), "if (this.used.length === 0 || !providerRejectedFileId(detail)) return false");
  assert.equal(retry.length,5);
  assert.equal(call(retry[1],"this.files.invalidate").parent.kind,ts.SyntaxKind.AwaitExpression);
  const fileState = decl(request,"files");
  assert.equal(fileState.initializer.expression.getText(),"RequestFiles");
  assert.ok(fileState.end < loop.pos);
  const constants = {inferenceBase:base, inferenceApiRoot:apiRoot, inferenceUrl:apiRoot + url.templateSpans[0].literal.text,
    inferenceVerb:field(init,"method").text, inferenceRedirect:field(init,"redirect").text,
    inferenceContent:headers[1].initializer.text, inferenceAccept:headers[2].initializer.text,
    inferenceVersion:headers[4].initializer.text};
  write(Object.entries(constants).map(([k,v]) => "function " + k + "(): string { return " + JSON.stringify(v) + "; }").join("\n") + "\n");
};
