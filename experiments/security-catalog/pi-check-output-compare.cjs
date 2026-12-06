// Run the pinned CLI with private process streams and synthetic credential storage.
const fs = require("node:fs"), path = require("node:path"), assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const { file, declarations, load } = require("./source-fixture.cjs")(compiler, pi);
const src = name => file("coding-agent/src/" + name + ".ts");
const get = (name, names, bindings = {}) => load(declarations(src(name), names), "{" + names.join(",") + "}", bindings);
const cli = get("cli/auth-command", ["AuthCommandError","getAuthCommandName","parseAuthCommand",
  "isAuthCommandHelp","validateAuthCommandArgs","getAuthCredential"], { APP_NAME: "pi" });
const argv = get("cli/args", ["RESUME_FLAGS","parseArgs"]);
const failure = () => { throw Error("synthetic private failure"); };
const auth = (key, headers = {}) => ({ auth: { apiKey: key, headers } });
const str = s => !/[\x00-\x1f]/u.test(s) ? JSON.stringify(s) :
  "(String.ofList [" + [...s].map(c => "Char.ofNat " + c.codePointAt(0)).join(",") + "])";
const opt = s => s === undefined ? "none" : "(some " + str(s) + ")";
function material(v) {
  const stored = v.readError ? ".error" : v.access === undefined ? ".other" : "(.oauth " + str(v.access) + ")";
  const headers = Object.entries(v.headers ?? {}).map(([k,x]) => "(" + str(k) + ", " + opt(x) + ")");
  const resolved = v.resolveError ? ".error" : "(.returned ⟨" + str(v.key ?? "") + ", [" + headers.join(",") + "]⟩)";
  return "⟨" + stored + ", " + resolved + "⟩";
}
const cases = [
  {}, { model: true }, { failedSetup: true }, { model: true, badModel: true },
  { configError: true }, { missing: true }, { probe: "error" }, { probe: "absent" },
  { first: "error" }, { first: "absent" }, { readError: true, model: true }, { resolveError: true },
  { access: "", key: undefined }, { access: "stored-token", key: "new-token" },
  { access: "stored-token", resolveError: true }, { key: undefined, headers: { aUtHoRiZaTiOn: "Bearer header token" } },
  { key: undefined, headers: { Authorization: "Basic opaque", authorization: "Bearer second" } },
  { key: "say \"ok\"\n钥🔑", type: "api_key", headers: { Authorization: "Bearer second" } },
  { key: undefined, headers: {} }, { model: true, configError: true }, { model: true, resolveError: true },
];
const lines = ["import PiCheckOutput","open HarnessSecurity.PiCheckOutput",
  "def fixtureView (args : List String) (c : Checks) (material : String → Material) := " +
  "let r := run (flags args) c material; (stdout (flags args).json r, Pure.pcExit r.state.label)"];
async function compare(index, variant, json, disclose, noRefresh) {
  const v = { key: "resolved-key", type: "oauth", first: "present", ...variant };
  const args = [v.model ? "--model" : "--provider", v.model ? "requested-model" : "service",
    ...(json ? ["--json"] : []), ...(noRefresh ? ["--no-refresh"] : []),
    ...(disclose ? ["--credentials","--credentials"] : [])];
  const stdout = [], stderr = [], reads = [], calls = [];
  let resolvingValue = false;
  const proc = { stdout: { write: s => stdout.push(s) } };
  const check = get("cli/auth-check", ["checkProviderAuth","getProviderCredential"], {
    ...cli, resolveCliModel: () => v.badModel ? { error: "lookup failed" } : { model: { provider: "service" } },
  });
  const store = { async read(id) {
    reads.push(id); resolvingValue = true;
    if (v.readError) failure();
    return v.access === undefined ? { type: "api_key", key: "separate store value" } : { type: "oauth", access: v.access };
  }};
  const runtime = {
    getError: () => v.configError, getProvider: () => !v.missing,
    async checkAuth(id) {
      calls.push(id);
      if (v.probe === "error") failure();
      return v.probe === "absent" ? undefined : { type: v.type, source: "nonpublic-probe-detail" };
    },
    async getAuth(id) {
      calls.push(id);
      if (resolvingValue) {
        if (v.resolveError) failure();
        return auth(v.key,v.headers);
      }
      if (v.first === "error") failure();
      return v.first === "absent" ? undefined : auth("probe-only-" + index);
    },
  };
  const run = get("main", ["runAuthCommand"], {
    ...cli,...argv,...check, process: proc, console: { error: s => stderr.push(s) }, chalk: { red: s => s },
    ReadOnlyAuthStorage: class { constructor() { return store; } }, AuthStorage: { create: () => store },
    createAuthCheckModelRuntime: async () => v.failedSetup ? failure() : runtime,
  }).runAuthCommand;
  assert.equal(await run(["auth","check",...args]), true);
  assert.equal(stdout.length,1); assert.deepEqual(stderr,[]);
  assert.ok([...reads,...calls].every(id => id === "service"));
  const expectedRead = disclose && !v.failedSetup && !v.badModel && !v.configError && !v.missing &&
    !v.probe && (noRefresh || v.first === "present");
  assert.deepEqual(reads,expectedRead ? ["service"] : []);
  const selected = v.failedSetup || v.badModel ? undefined : "service";
  const c = "⟨" + [str(v.model ? "requested-model" : "service"),opt(selected),!!v.configError,!v.missing,
    v.probe ? "." + v.probe : "(.configured " + str(v.type) + ")", "." + v.first].join(", ") + "⟩";
  const query = "(fun id => if id = \"service\" then " + material(v) + " else ⟨.error,.error⟩)";
  lines.push("#guard fixtureView [" + args.map(str).join(",") + "] " + c + " " + query +
    " == (" + str(stdout[0]) + ", " + proc.exitCode + ")");
}

async function fileCases() {
  const { methods } = require("./source-fixture.cjs")(compiler,pi);
  const { RuntimeCredentials } = get("core/runtime-credentials",["RuntimeCredentials"]);
  const signals = load(declarations(file("ai/src/utils/abort.ts"),["abortReason","operationSignal","raceWithAbortSignal"]),
    "{abortReason,operationSignal,raceWithAbortSignal}");
  const modelsTree = file("ai/src/models.ts"), { ts, only } = require("../lemmascript-catalog/source.cjs")(compiler);
  const names = ["readCredential","checkProviderAuth","checkAuth"];
  const bodies = names.map(name => only(modelsTree,n => ts.isMethodDeclaration(n) && n.body && n.name.getText() === name).getText());
  const Models = load("class Models {" + bodies.join("\n") + "}", "Models", { ...signals, ModelsError: Error });
  const Runtime = methods(src("core/model-runtime"),["checkAuth"],{});
  const { stripBom } = get("utils/text",["splitBom","stripBom"]);
  const check = get("cli/auth-check",["checkProviderAuth","getProviderCredential","createAuthCheckModelRuntime"],{
    ...cli,ModelRuntime:{create: opts => makeRuntime(opts)},InMemoryCodingAgentModelsStore: class {},
  });
  const directory = fs.mkdtempSync(path.join(path.resolve(out),"pi-check-"));
  const authPath = path.join(directory,"auth.json");
  let ioReads, runtimeReads, writes, stderr, proc, test;
  const { ReadOnlyAuthStorage } = get("core/auth-storage",["ReadOnlyAuthStorage"],{
    join:path.join, getAgentDir:() => directory, normalizePath:path.resolve, stripBom,
    readFileSync: (p,encoding) => { assert.equal(p,authPath); ioReads++; return fs.readFileSync(p,encoding); },
  });
  function makeRuntime(opts) {
    assert.equal(opts.allowModelNetwork,false); assert.equal(opts.refreshOnCreate,false);
    const m = new Models();
    m.providers = new Map([["service",{auth:{ oauth:test.supported ? {} : undefined }}]]);
    m.credentials = new RuntimeCredentials(opts.credentials);
    const runtime = Object.assign(new Runtime(),{ models:m,getError:()=>undefined,getProvider:id=>m.providers.get(id) });
    const probe = runtime.checkAuth.bind(runtime);
    runtime.checkAuth = async id => {
      runtimeReads.push(id);
      const result = await probe(id);
      // Between the probe and export the file can be replaced. The check
      // transaction continues using the same instance's validated snapshot.
      fs.writeFileSync(authPath,JSON.stringify({service:{type:"oauth",access:"later",refresh:"later-r",expires:2000}}));
      return result;
    };
    return runtime;
  }
  const oauth = (access,refresh,expires) => ({type:"oauth",access,refresh,expires});
  const entries = [
    {service:oauth("手动\nkey","r",-99),other:oauth("unrelated","r2",100)},
    {service:oauth("","r",0),other:{type:"api_key",env:{A:"b"}}},
    {service:oauth("from-service","r",3000),other:{type:"api_key",key:7}},
    {service:oauth("from-service","r",500),other:{type:"api_key",env:{bad:5}}},
    {service:oauth("a",null,1)}, {service:oauth(7,"r",1)}, {service:oauth("a","r","1")},
    {service:oauth("from-service","r",1),other:[]},
    {service:oauth("second","new refresh",100),other:{type:"api_key",key:"unused"}},
  ];
  const slot = v => {
    if (v.type === "oauth") return "(.oauth " + opt(typeof v.access === "string" ? v.access : undefined) + " " +
      opt(typeof v.refresh === "string" ? v.refresh : undefined) + " " +
      (typeof v.expires === "number" ? "(some " + Number.isFinite(v.expires) + ")" : "none") + ")";
    if (v.type !== "api_key") return ".invalid";
    return "(.api " + (v.key === undefined || typeof v.key === "string") + " " +
      (v.env === undefined || (!!v.env && typeof v.env === "object" && !Array.isArray(v.env) &&
      Object.values(v.env).every(x => typeof x === "string"))) + ")";
  };
  let count = 0;
  try {
    for (const rows of entries) for (const supported of [false,true])
      for (const json of [false,true]) for (const disclose of [false,true]) {
        test = { supported }; ioReads = 0; runtimeReads = []; writes = []; stderr = [];
        proc = {stdout:{write:s=>writes.push(s)}};
        fs.writeFileSync(authPath,"\uFEFF"+JSON.stringify(rows));
        const run = get("main",["runAuthCommand"],{...cli,...argv,...check,ReadOnlyAuthStorage,
          process:proc, console:{error:s=>stderr.push(s)}, chalk:{red:s=>s}}).runAuthCommand;
        await run(["auth","check","--no-refresh","--provider","service",...(json?["--json"]:[]),
          ...(disclose?["--credentials"]:[])]);
        assert.equal(ioReads,1); assert.deepEqual(runtimeReads,["service"]); assert.deepEqual(stderr,[]);
        assert.equal(writes.length,1);
        if (rows.service.access === "手动\nkey" && supported) {
          assert.equal(proc.exitCode,0);
          const value = disclose ? rows.service.access : "ready";
          if (json) assert.deepEqual(JSON.parse(writes[0]),{ status:"ready",provider:"service",authType:"oauth",
            ...(disclose ? {credentials:rows.service.access} : {}) });
          else assert.equal(writes[0],value+"\n");
        }
        const terms = Object.entries(rows).map(([k,v]) => "(" + str(k) + "," + slot(v) + ")");
        const query = "fileCheck \"service\" " + [disclose,json,supported].join(" ") + " [" + terms.join(",") + "]";
        lines.push("#guard (" + query + ").map (fun r => (stdout " + json + " r, Pure.pcExit r.state.label)) == some (" +
          str(writes[0]) + ", " + proc.exitCode + ")");
        count++;
      }
  } finally { fs.rmSync(directory,{force:true,recursive:true}); }
  return count;
}

async function main() {
  for (const [index,variant] of cases.entries())
    for (const json of [false,true]) for (const disclose of [false,true]) for (const noRefresh of [false,true])
      await compare(index,variant,json,disclose,noRefresh);
  const diskChecks = await fileCases();
  fs.writeFileSync(path.join(out,"PiCheckOutputObservations.lean"),lines.join("\n")+"\n");
  console.log("Pi auth check: " + (lines.length-3) + " CLI stdout and exit-code comparisons, including " + diskChecks + " file-backed checks");
}
main().catch(e => { console.error(e); process.exitCode = 1; });
