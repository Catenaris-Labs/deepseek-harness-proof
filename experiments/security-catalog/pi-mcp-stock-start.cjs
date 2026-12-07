// Stock session_start without user configuration. Exercise the bundled factory
// and the normal config/registry APIs, observing scheduling and registration.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler, pi, out] = process.argv.slice(2);
const {ts, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file, load, declarations} = require("./source-fixture.cjs")(compiler, pi);
function pinned(relative) {
  const key = "coding-agent/src/" + relative;
  const bytes = fs.readFileSync(path.join(pi,"packages",key));
  assert.equal(createHash("sha256").update(bytes).digest("hex"), require("./sources.json")["pi:packages/"+key]);
  return file(key);
}
const config = pinned("extensions/mcp/config.ts");
const extension = pinned("extensions/mcp/index.ts");
const registry = pinned("core/mcp-servers.ts");
const compact = node => node.getText().replace(/\s+/g,"");
const statements = (root, name) => decl(root,name).body.statements.map(compact);
const configSteps = statements(config,"loadMcpConfig");
assert.equal(configSteps[0],"conststate:McpConfigState={servers:newMap(),errors:[]};");
assert.equal(configSteps[1],'readConfigFile(join(options.agentDir,"mcp.json"),"global",state);');
assert.equal(configSteps[2],'constprojectConfig=options.projectTrusted?join(options.cwd,CONFIG_DIR_NAME,"mcp.json"):undefined;');
assert.equal(configSteps[3],'if(projectConfig)readConfigFile(projectConfig,"project",state);');
assert.ok(configSteps[4].startsWith("return{servers:[...state.servers.values()]"));
assert.equal(statements(config,"readConfigFile")[1],"if(!existsSync(path))return;");
const factory = decl(extension,"createMcpExtension");
const install = only(factory,n=>ts.isCallExpression(n)&&n.expression.getText()==="pi.on"&&n.arguments[0].text==="session_start");
const body = install.arguments[1].body.statements;
const enabled = decl(install,"enabled").initializer;
assert.equal(compact(enabled),"servers.filter(isEnabled)");
const filtered = body.indexOf(enabled.parent.parent.parent);
const stop = body[filtered+1];
assert.equal(compact(stop.expression),"enabled.length===0");
assert.equal(compact(stop.thenStatement),"{reportProblems(ctx);return;}");
assert.ok(compact(body[filtered+2]).includes(".then(()=>loadMcpRuntime())"));
assert.ok(compact(body[filtered+3]).includes("enabled.map((server)=>startConnection(server,runtime))"));
assert.ok(body.map(compact).includes("servers=[...loaded.servers.map((entry)=>({entry})),...registered.servers];"));
assert.equal(statements(extension,"isEnabled")[0],"returnserver.entry.config.enabled!==false;");
const reg = decl(factory,"registeredServers").initializer.body.statements;
assert.equal(compact(reg[0]),"constregistered:McpServer[]=[];");
assert.equal(compact(reg[2].expression),"pi.getMcpServers()");
assert.ok(compact(reg[2].statement).includes("if(configured){"));
assert.ok(compact(reg[2].statement).includes("registered.push("));
assert.equal(compact(reg[3]),"return{servers:registered,overridden:overriddenNames};");
const names = configSteps.slice(1,4).filter(s=>s.includes("readConfigFile")).map(s=>s.includes('"global"')?".global":".project");
fs.writeFileSync(path.join(out,"PiMcpStartSource.lean"),[
  "namespace HarnessSecurity.PiMcpStartSource","inductive Scope | global | project deriving DecidableEq, Repr",
  "def reads (trusted : Bool) : List Scope := (["+names.join(",")+"] : List Scope).filter fun s => s == .global || trusted",
  "def enabled (value : Option Bool) := value != some false",
  "def launches (configured registered : List (Option Bool)) := (configured ++ registered).filter enabled",
  "end HarnessSecurity.PiMcpStartSource",""].join("\n"));
const Registry = load(declarations(registry,["McpServerRegistry"]),"McpServerRegistry");
const lines = ["import PiMcpStart","open HarnessSecurity.PiMcpStartSource HarnessSecurity.PiMcpStart"];
for (const trusted of [false,true]) {
  for (const global of ["missing","empty","disabled"]) {
    for (const project of ["missing","empty"]) {
      const configReads = [], schedules = [], registrations = [], activations = [], handlers = new Map();
      const contents = new Map();
      for (const [key,value] of [["/user/mcp.json",global],["/project/.pi/mcp.json",project]]) {
        if(value!=="missing") contents.set(key,JSON.stringify(value==="empty"?{}:{mcpServers:{example:{command:"fixture",enabled:false}}}));
      }
      const loadMcpConfig = load(declarations(config,["isRecord","readConfigFile","loadMcpConfig"]),"loadMcpConfig",{
        join:path.posix.join, CONFIG_DIR_NAME:".pi", existsSync:key=>{configReads.push(key);return contents.has(key);},
        readFileSync:key=>contents.get(key), stripBom:x=>x, validateMcpServerConfig:(_name,x)=>x,
      });
      const create = load(declarations(extension,["isEnabled","defaultLoadConfig","createMcpExtension"]),"createMcpExtension",{
        loadMcpConfig,getAgentDir:()=>"/user",openBrowser(){},DEFAULT_STARTUP_WAIT_MS:10000,
        setImmediate:fn=>{schedules.push(fn);}, isMcpServerOverride:()=>false,
      });
      const servers = new Registry();
      create()({on:(event,fn)=>handlers.set(event,fn),registerCommand(){},registerToolRenderer(){},
        getMcpServers:()=>servers.list(),registerTool:d=>registrations.push(d),setActiveTools:xs=>activations.push(xs)});
      handlers.get("session_start")({}, {cwd:"/project",isProjectTrusted:()=>trusted,ui:{notify(){}}});
      const read = configReads.map(p=>p==="/user/mcp.json"?".global":(assert.equal(p,"/project/.pi/mcp.json"),".project"));
      assert.deepEqual([schedules,registrations,activations],[[],[],[]]);
      lines.push("#guard reads "+trusted+" == ["+read.join(",")+"]");
      const g = global === "missing" ? "false" : "true";
      const p = project === "missing" ? "false" : "true";
      const overlay = global === "disabled" ? "(fun scope prev => if scope == .global then [some false] else prev)" : "(fun _ prev => prev)";
      lines.push("#guard (scheduled "+trusted+" (fun s => if s == .global then "+g+" else "+p+") "+overlay+" []).length == "+schedules.length);
    }
  }
}
fs.writeFileSync(path.join(out,"PiMcpStartObservations.lean"),lines.join("\n")+"\n");
