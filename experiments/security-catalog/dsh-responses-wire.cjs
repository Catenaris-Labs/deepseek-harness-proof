// Exercise DSH's patched pi-ai package and its locked OpenAI HTTP encoder offline.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const { createHash } = require("node:crypto");
const { createRequire } = require("node:module");
const pins = require("./dsh-responses-pins.json");
const hash = data => createHash("sha256").update(data).digest("hex");

function packageRoot(override, from, name) {
  if (override) return path.resolve(override);
  let dir = path.dirname(createRequire(path.join(from, "package.json")).resolve(name));
  while (!fs.existsSync(path.join(dir, "package.json")) ||
      JSON.parse(fs.readFileSync(path.join(dir, "package.json"))).name !== name) {
    const parent = path.dirname(dir);
    if (parent === dir) throw Error("Missing package root for " + name);
    dir = parent;
  }
  return dir;
}

module.exports = function wireFixture(compiler, dsh, out) {
  const root = packageRoot(process.env.DSH_PI_AI_ROOT, path.join(dsh,"packages/llm/llm-pi-ai"), "@earendil-works/pi-ai");
  const openai = packageRoot(process.env.DSH_OPENAI_ROOT, root, "openai");
  assert.equal(JSON.parse(fs.readFileSync(path.join(root,"package.json"))).version,"1.3.0");
  assert.equal(JSON.parse(fs.readFileSync(path.join(openai,"package.json"))).version,"7.19.0");
  const { ts, parse, decl, only } = require("../lemmascript-catalog/source.cjs")(compiler);
  const { load, declarations } = require("./source-fixture.cjs")(compiler,dsh);
  const api = {};
  function tree(name) {
    const raw = fs.readFileSync(path.join(root,"dist",name+".js"));
    assert.equal(hash(raw),pins.pi[name],name);
    return parse(raw.toString());
  }
  function loadModule(name, names) {
    const ast = tree(name);
    if (names) return load(declarations(ast,names),"({"+names.join(",")+"})",api);
    const code = ast.statements.filter(n => !ts.isImportDeclaration(n)).map(n => n.getText()).join("\n");
    return load(code,"exports",api);
  }
  // Pin all CommonJS implementation files that can be reached via the package entry.
  const files = [];
  function collect(dir) {
    for (const entry of fs.readdirSync(path.join(openai,dir),{withFileTypes:true})) {
      const name = path.join(dir,entry.name);
      if (entry.isDirectory() && entry.name !== "node_modules") collect(name);
      else if (entry.isFile() && name.endsWith(".js")) files.push(name);
    }
  }
  collect("");
  const manifest = files.sort().map(name => name+" "+hash(fs.readFileSync(path.join(openai,name)))).join("\n");
  assert.equal(hash(manifest),pins.openaiCommonJS,"OpenAI SDK JavaScript");
  api.OpenAI = require(openai).OpenAI;
  for (const name of ["utils/text","utils/estimate","utils/transcript","utils/hash","utils/sanitize-unicode","utils/provider-env",
      "utils/provider-retry","utils/error-body","utils/event-stream","utils/headers","utils/pi-user-agent",
      "api/github-copilot-headers","api/constrained-sampling","api/transform-messages","api/openai-prompt-cache","api/openai-responses-shared"]) {
    Object.assign(api,loadModule(name));
  }
  Object.assign(api,loadModule("models",["EXTENDED_THINKING_LEVELS","getSupportedThinkingLevels","clampThinkingLevel"]));
  Object.assign(api,loadModule("api/simple-options"));
  const provider = loadModule("api/openai-responses");
  const sdk = tree("api/openai-responses-shared");
  function imageShape(parent) {
    const obj = only(parent,n => ts.isObjectLiteralExpression(n) && n.properties.some(p=>p.name?.getText()==="image_url"));
    const props = Object.fromEntries(obj.properties.map(p=>[p.name.getText(),p.initializer]));
    assert.deepEqual(Object.keys(props),["type","detail","image_url"]);
    const url = props.image_url;
    assert.ok(ts.isTemplateExpression(url));
    assert.deepEqual(url.templateSpans.map(s=>s.expression.name.text),["mimeType","data"]);
    assert.ok(url.templateSpans.every(s=>s.expression.expression.text===url.templateSpans[0].expression.expression.text));
    return [props.type.text,props.detail.text,url.head.text,...url.templateSpans.map(s=>s.literal.text)];
  }
  const convert = decl(sdk,"convertResponsesMessages");
  const toolTest = only(convert,n=>ts.isIfStatement(n) && ts.isBinaryExpression(n.expression) &&
    n.expression.left.getText()==="msg.role" && n.expression.right.text==="toolResult").expression;
  const shape = imageShape(convert);
  assert.deepEqual(shape,imageShape(decl(sdk,"convertToolResultOutput")));
  const [tag, detail, head, middle, tail] = shape.map(s=>JSON.stringify(s));
  fs.writeFileSync(path.join(out,"DshResponsesImageProgram.ts"), [
    'function driIsTool(role: string): boolean { return '+toolTest.getText().replace("msg.role","role")+'; }',
    'function driTag(): string { return '+tag+'; }',
    'function driDetail(): string { return '+detail+'; }',
    'function driUrl(mime: string, data: string): string { return '+head+' + mime + '+middle+' + data + '+tail+'; }'
  ].join("\n")+"\n");
  return async function capture(model, context, opts={}) {
    const bodies = [];
    const fetch = async (url, init) => {
      assert.equal(String(url),"https://fixture.invalid/responses");
      assert.equal(init.method,"POST");
      bodies.push(JSON.parse(init.body));
      return Response.json({error:{message:"offline wire capture"}},{status:400});
    };
    const result = await provider.streamSimple({contextWindow:128000,maxTokens:256,...model},api.normalizeContext(context),
      {...opts,apiKey:"offline",fetch,maxRetries:0,env:{}}).result();
    assert.match(result.errorMessage,/offline wire capture/);
    assert.equal(bodies.length,1);
    return bodies[0];
  };
};

module.exports.packageRoot = packageRoot;
