// Compile the source's string constructors and branch predicates. The loops over
// provider blocks and the asynchronous HTTP continuation are interpreted in Lean.
const assert = require("node:assert/strict");
module.exports = ({ts, dsh, decl, only, write}) => {
  const provider = dsh("web/web-search-deepseek/src/provider.ts");
  const search = decl(provider, "search");
  const mapper = decl(provider, "mapAnthropicResponse");
  const tool = dsh("web/tool-web/src/search.ts");
  for (const src of ["web/web/src/index.ts","web/web/src/types.ts","util/error/src/index.ts"]) dsh(src);
  const format = decl(tool, "formatSearchOutput");
  const program = [];
  const add = (name, params, type, body) =>
    program.push("function " + name + "(" + params + "): " + type + " { return " + body + "; }");
  const ctor = node => only(node, n => ts.isNewExpression(n) && n.expression.getText() === "WebError");
  const text = (node, holes = {}) => {
    if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node)) return JSON.stringify(node.text);
    if (Object.hasOwn(holes, node.getText())) return holes[node.getText()];
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.PlusToken)
      return "(" + text(node.left, holes) + " + " + text(node.right, holes) + ")";
    if (ts.isTemplateExpression(node))
      return [JSON.stringify(node.head.text), ...node.templateSpans.flatMap(s =>
        [text(s.expression, holes), JSON.stringify(s.literal.text)])].join(" + ");
    throw Error("Unsupported search result text: " + node.getText());
  };
  const template = (root, prefix) => only(root, n => ts.isTemplateExpression(n) && n.head.text.startsWith(prefix));
  for (const [fn, name, params, holes] of [
    ["searchAborted","srAborted","",{}], ["accountSignedOutError","srSignedOut","",{}],
    ["accountRejectedError","srRejected","msg: string",{message:"msg"}],
    ["searchEndpointError","srEndpoint","msg: string, quoted: string",{message:"msg","JSON.stringify(endpoint)":"quoted"}],
  ]) {
    const args = ctor(decl(provider, fn)).arguments;
    add(name, params, "string", text(args[0], holes));
    add(name + "Code", "", "string", text(args[1]));
  }
  add("srNoResultsBlock","","string",text(ctor(mapper).arguments[0]));
  for (const [name, prefix, arg, hole] of [
    ["srFetchFailed","DeepSeek search request failed","String(error)","cause"],
    ["srHttp","DeepSeek API error","status","statusText"],
    ["srDetail",": ","detail","detail"],["srBadBody","DeepSeek returned an unprocessable","String(error)","cause"]
  ]) add(name, hole + ": string", "string", text(template(search,prefix),{[arg]:hole}));
  // Account for every use of the credential local, and require the sole raw
  // header read to be the spread inside the actual fetch init.
  const accesses = [];
  const authName=decl(search,"auth").name;
  function visit(node) {
    if (ts.isIdentifier(node) && node.text === "auth" && node !== authName) {
      assert.ok(ts.isPropertyAccessExpression(node.parent) && node.parent.expression === node);
      accesses.push(node.parent);
    }
    ts.forEachChild(node,visit);
  }
  visit(search.body);
  assert.deepEqual(accesses.map(a=>a.name.text).sort(),["headers","kind","reject","revoked","revoked"]);
  const headerRead=accesses.find(a=>a.name.text==="headers");
  assert.ok(ts.isSpreadAssignment(headerRead.parent));
  const headersObject=headerRead.parent.parent.parent;
  const fetchCall=only(search,n=>ts.isCallExpression(n)&&n.expression.getText()==="fetch");
  assert.equal(headersObject.name.text,"headers");
  assert.equal(headersObject.parent,fetchCall.arguments[1]);
  const skip = only(mapper,n=>ts.isIfStatement(n) && ts.isContinueStatement(n.thenStatement));
  add("srSkip","tag: string, url: string, seen: boolean","boolean",
    skip.expression.getText().replace("item.type","tag").replace("seen.has(item.url)","seen").replace("item.url","url"));
  const accountGuard = only(search, n => ts.isIfStatement(n) && n.expression.getText().includes("status === 401"));
  add("srReject","status: number, kind: string","boolean",accountGuard.expression.getText().replace("auth.kind","kind"));
  add("srNotice","","string",text(decl(dsh("web/tool-web/src/trust.ts"),"EXTERNAL_WEB_CONTENT_NOTICE").initializer));
  for (const [name,prefix] of [["srEmpty","No results found."],["srCite","Cite the relevant URLs"]])
    add(name,"","string",text(only(format,n=>ts.isStringLiteral(n)&&n.text.startsWith(prefix))));
  for (const [name,prefix,params,holes] of [
    ["srLine","- [","label: string, url: string, suffix: string",{label:"label","source.url":"url",suffix:"suffix"}],
    ["srSources","Sources:\n","lines: string",{"lines.join('\\n')":"lines"}],
    ["srTruncated","(Showing the first ","size: string",{"result.sources.length":"size"}],
    ["srPublished","(","date: string",{"source.publishedAt":"date"}],
    ["srSuffix"," — ","detailText: string",{"meta.join(' ')":"detailText"}],
  ]) {
    const node = only(format,n => ts.isTemplateExpression(n) && n.head.text === prefix);
    add(name,params,"string",text(node,holes));
  }
  const parseArgs = decl(tool, "parseSearchArgs");
  const batch = decl(tool, "runSearchQueries");
  const merge = decl(tool, "mergeSearchResults");
  const guard = (root, prefix) => only(root, n => ts.isIfStatement(n) && n.expression.getText().startsWith(prefix));
  const literals = (root,s) => only(root,n=>ts.isStringLiteral(n)&&n.text.startsWith(s));
  add("sbEmptyArgs","","string",text(literals(parseArgs,"queries must contain at least")));
  add("sbBlankArgs","","string",text(literals(parseArgs,"each query must be")));
  add("sbTooMany","countText: string, noun: string","string",
    text(template(parseArgs,"queries must contain at most "),{maxQueries:"countText",noun:"noun"}));
  add("sbNoun","maxQueries: number","string",decl(parseArgs,"noun").initializer.getText());
  add("sbExcess","size: number, maxQueries: number","boolean",
    guard(parseArgs,"queries.length >").expression.getText().replace("queries.length","size"));
  add("sbSingle","size: number","boolean",guard(batch,"queries.length ===").expression.getText().replace("queries.length","size"));
  add("sbClipped","anyClipped: boolean, droppedSource: boolean","boolean",
    only(merge,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="truncated").initializer.getText()
      .replace("results.some(result => result.truncated)","anyClipped"));
  const schemaFile=dsh("core/tools/src/schema.ts");
  const argsClass=only(schemaFile,n=>ts.isClassDeclaration(n)&&n.name?.text==="ToolArgsError");
  const superCall=only(argsClass,n=>ts.isCallExpression(n)&&n.expression.kind===ts.SyntaxKind.SuperKeyword);
  add("sbInvalidMsg","violation: string","string",text(superCall.arguments[0],{"violations.join('; ')":"violation"}));
  add("sbInvalidCode","","string",text(superCall.arguments[1]));
  add("sbInvalidName","","string",text(literals(argsClass,"ToolArgsError")));
  // The manual scheduler below relies on both array indexing and allSettled.
  const compact=node=>node.getText().replace(/\s+/g,"");
  for(const part of ["queries.map(async(query,index)=>", "results[index]=awaitctx.web.search(",
    "if(firstFailure===undefined)firstFailure={error}", "controller.abort(error)", "awaitPromise.allSettled(searches)",
    "if(firstFailure!==undefined)throwfirstFailure.error","returnmergeSearchResults(queries,results,maxResults)"])
    assert.ok(compact(batch).includes(part),part);
  assert.ok(compact(parseArgs).includes("return[...newSet(queries)]"));
  for(const part of ["for(letrank=0;rank<sourceRanks;rank++)", "for(constresultofresults)", "constsource=result.sources[rank]",
    "!seen.has(source.url)", "seen.add(source.url)", "if(sources.length===maxResults)", "droppedSource=true", "breakmerge"])
    assert.ok(compact(merge).includes(part),part);
  const pipeline = dsh("core/tools/src/pipeline.ts");
  for (const src of ["core/tools/src/schema.ts","core/tools/src/json-schema.ts","util/values/src/index.ts"])
    dsh(src);
  const contracts=dsh("core/tools/src/contracts.ts");
  for(const [fn,id,constant] of [["toolAbortedResult","sbAbort","TOOL_ABORTED"],
    ["toolAbortedBeforeDispatchResult","sbPreAbort","TOOL_ABORTED_BEFORE_DISPATCH"]]) {
    const body=decl(pipeline,fn);
    for(const [key,suffix] of [["message","Msg"],["text","Content"],["name","Name"]])
      add(id+suffix,"","string",text(only(body,n=>ts.isPropertyAssignment(n)&&n.name.getText()===key).initializer));
    add(id+"Code","","string",text(decl(contracts,constant).initializer));
  }
  add("srErrorContent","msg: string","string",text(template(decl(pipeline,"toolErrorResult"),"Error: "),{message:"msg"}));
  write(program.join("\n")+"\n");
};
