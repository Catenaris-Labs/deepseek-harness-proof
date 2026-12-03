// Read the pinned route, method, upload checks and form/header keys. The
// accompanying Lean model handles UTF-8 encoding and Headers value conversion.
const assert = require("node:assert/strict");

module.exports = function extractFiles({dsh,decl,call,ts,field,write}) {
  const tree = name => dsh("llm/llm-deepseek/src/" + name + ".ts");
  const source = tree("files-api");
  const cls = source.statements.find(n => ts.isClassDeclaration(n) && n.name?.text === "DeepSeekFilesClient");
  const text = n => n.getText();
  const ctor = cls.members.find(ts.isConstructorDeclaration);
  assert.deepEqual(ctor.body.statements.map(text), ["this.authHeaders = options.headers",
    "this.fetchImpl = options.fetch ?? globalThis.fetch","this.baseURL = messagesApiRoot(options.baseURL)"]);
  const request = decl(cls,"request");
  const [destination,init] = call(request,"this.fetchImpl").arguments;
  assert.deepEqual(destination.templateSpans.map(x => [text(x.expression),x.literal.text]), [["this.baseURL",""],["path",""]]);
  assert.deepEqual(init.properties.map(p => text(p.name ?? p.expression)),["init","redirect","headers","signal === undefined ? {} : { signal }"]);
  const steps = request.body.statements[1].tryBlock.statements;
  assert.equal(text(steps[0].declarationList.declarations[0].initializer),"new Headers(attributionHeaders())");
  assert.equal(text(steps[1]),"for (const [name, value] of Object.entries(this.authHeaders)) headers.set(name, value)");
  const [version,beta] = steps.slice(2,4).map(n=>call(n,"headers.set").arguments);
  assert.equal(text(beta[1]),"MESSAGES_FILES_BETA");
  const constants = {filesRedirect:field(init,"redirect").text,filesVersionKey:version[0].text,filesVersion:version[1].text,
    filesBetaKey:beta[0].text,filesBeta:decl(tree("messages-api"),"MESSAGES_FILES_BETA").initializer.text};
  const operations = {};
  for (const name of ["upload","list","retrieve","delete"]) {
    const method = decl(cls,name);
    const [url,options,signal] = call(method,"this.request").arguments;
    operations[name] = method;
    constants["file" + name + "Method"] = field(options,"method").text;
    constants["file" + name + "Path"] = url.text ?? url.head.text;
    if (name !== "upload") {
      assert.equal(url.templateSpans.length,1);
      assert.equal(url.templateSpans[0].literal.text,"");
      assert.equal(text(url.templateSpans[0].expression), name === "list" ? "query.toString()" : "encodeURIComponent(fileId)");
      assert.equal(options.properties.length,1);
    } else {
      assert.equal(options.properties.length,2);
      assert.equal(text(field(options,"body")),"form");
    }
    assert.equal(text(signal),({upload:"input.signal",list:"options.signal"})[name] ?? "signal");
  }
  const list = operations.list.body.statements;
  assert.deepEqual(list.slice(0,3).map(text),["const query = new URLSearchParams()",
    "if (options.after !== undefined) query.set('after_id', options.after)",
    "if (options.limit !== undefined) query.set('limit', String(options.limit))"]);
  const upload = operations.upload.body.statements;
  const sets = upload.slice(3,6).map(n => call(n,"form.set").arguments);
  constants.fileAnchorKey = sets[0][0].text;
  constants.fileAnchor = sets[0][1].text;
  constants.fileSecondsKey = sets[1][0].text;
  constants.filePart = sets[2][0].text;
  assert.equal(text(sets[1][1]),"String(input.expiresAfterSeconds)");
  assert.deepEqual(sets[2].slice(1).map(text),["new Blob([Uint8Array.from(input.data).buffer], { type: input.mediaType })","input.filename"]);
  const limits = ["MAX_FILE_UPLOAD_BYTES","MIN_FILE_EXPIRY_SECONDS","MAX_FILE_EXPIRY_SECONDS"];
  let invalid = upload.slice(0,2).map(n=>text(n.expression)).join(" || ")
    .replaceAll("input.data.byteLength","bytes").replaceAll("input.expiresAfterSeconds","seconds")
    .replace("Number.isSafeInteger(seconds)","safe");
  for (const name of limits) invalid = invalid.replace(name,"(" + text(decl(source,name).initializer).replaceAll("_","") + ")");
  const requestFiles = decl(decl(tree("adapter"),"request"),"files").initializer;
  assert.deepEqual(requestFiles.arguments[1].properties.map(text),["baseURL: connection.baseURL","headers: auth.headers"]);
  assert.deepEqual(call(decl(tree("request-files"),"resolveAll"),"this.files.ensureUploaded").arguments.slice(0,2).map(text),["version","this.connection"]);
  const store = tree("file-store");
  const storeClass = store.statements.find(n => ts.isClassDeclaration(n) && n.name?.text === "DeepSeekFileStore");
  const client = storeClass.members.find(n => ts.isMethodDeclaration(n) && n.name.text === "client").body.statements[0].expression;
  assert.equal(text(client.expression),"DeepSeekFilesClient");
  assert.deepEqual(client.arguments[0].properties.slice(0,2).map(text),["baseURL: connection.baseURL","headers: connection.headers"]);
  const once = decl(store,"uploadOnce");
  assert.equal(text(decl(once,"client").initializer),"this.client(connection)");
  assert.deepEqual(call(once,"client.upload").arguments[0].properties.map(text),["data: version.data","mediaType: version.mediaType",
    "filename: filename(version)","expiresAfterSeconds: policy.expiresAfterSeconds","signal"]);
  const reclaim = decl(store,"reclaimOldestOwned");
  const loop = reclaim.body.statements.find(ts.isWhileStatement);
  const actions = loop.statement.statements;
  const files = actions.find(ts.isForOfStatement);
  assert.equal(text(files.expression),"page.data");
  assert.equal(text(files.statement.statements[0]),"if (!file.filename.startsWith(OWNED_FILE_PREFIX)) continue");
  assert.equal(text(call(files,"owned.push").arguments[0]),"{ id: file.id, createdAt: file.createdAt }");
  assert.equal(text(call(loop,"owned.sort").arguments[0]),"(left, right) => left.createdAt - right.createdAt");
  assert.equal(text(call(loop,"owned.splice").arguments[0]),"count");
  assert.equal(text(actions.at(-1)),"after = page.lastId");
  assert.ok(ts.isBreakStatement(actions.at(-2).thenStatement));
  assert.equal(text(reclaim.body.statements.at(-2)),"for (const file of owned) await client.delete(file.id, signal)");
  const stop = text(actions.at(-2).expression);
  assert.equal(stop,"!page.hasMore || page.lastId === undefined || page.lastId === after");
  constants.cleanupPrefix = decl(store,"OWNED_FILE_PREFIX").initializer.text;
  // The native cache fixture uses the real namespace digest as an opaque key.
  assert.ok(text(decl(tree("upload-index"),"deepSeekFileScope")).includes("createHash('sha256')"));
  const lines = Object.entries(constants).map(([k,v]) => {
    assert.equal(typeof v,"string",k);
    return "function " + k + "(): string { return " + JSON.stringify(v) + "; }";
  });
  lines.push("function fileEligible(bytes: number, seconds: number, safe: boolean): boolean { return !(" + invalid + "); }");
  lines.push("function cleanupMore(more: boolean, missing: boolean, same: boolean): boolean { return !(" +
    stop.replace("page.hasMore","more").replace("page.lastId === undefined","missing").replace("page.lastId === after","same") + "); }");
  write(lines.join("\n") + "\n");
};
