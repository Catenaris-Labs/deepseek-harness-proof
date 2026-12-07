// Execute the pinned registry, dispatch loop, resolver, wrapper, and shared backend.
// Substitute recorders at spawnSync, accessSync, fsAccess and spawn.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
module.exports = async function compare({file, load, declarations, loop, env, out, bashSchema}) {
  const ps = file("coding-agent/src/core/tools/powershell.ts");
  const shell = file("coding-agent/src/utils/shell.ts");
  const bash = file("coding-agent/src/core/tools/bash.ts");
  const psDecl = declarations(ps, ["UTF8_OUTPUT_PREFIX","WINDOWS_POWERSHELL_EXIT_SUFFIX",
    "powershellToolSystemPromptContribution","createLocalPowerShellOperations","powershellToolConfig","createPowerShellToolDefinition"]);
  const resolveDecl = declarations(shell, ["shellPathExists","findExecutableOnPath","POWERSHELL_ARGS","getPowerShellConfig"]);
  const sharedDecl = declarations(bash, ["MAX_TIMEOUT_MS","MAX_TIMEOUT_SECONDS","resolveTimeoutMs",
    "createLocalShellOperations","resolveSpawnContext","createShellToolDefinition"]);
  const lines = ["import PiPowerShellAuthority", "open HarnessSecurity PiPowerShellAuthority",
    'private def joinWin (d : String) (ps : List String) := String.intercalate "\\\\" (d :: ps)',
    'private def lowerName (p : String) := ((p.splitOn "\\\\").getLast?.getD "").toLower'];
  const q = JSON.stringify;
  let count = 0, processes = 0;
  for (const route of ["model","nested"]) for (const mode of ["modern","legacy","legacyBacktick",
    "installation","system","missing","unix","whereError","emptyOutput","notAccessible",
    "inactive","veto","invalid","timeout","abort","cwdError","rewrite"]) {
    const windows = mode !== "unix";
    const dir = "C:\\session";
    const dirs = {ProgramFiles:"C:\\Apps", SystemRoot:"D:\\Windows"};
    const modern = "E:\\tools\\pwsh.exe", legacy = "E:\\old\\PowerShell.EXE";
    const installed = path.win32.join(dirs.ProgramFiles, "PowerShell","7","pwsh.exe");
    const system = path.win32.join(dirs.SystemRoot, "System32","WindowsPowerShell","v1.0","powershell.exe");
    const modernOnPath = !["installation","legacy","legacyBacktick","system","missing","whereError","emptyOutput"].includes(mode);
    const legacyOnPath = ["legacy","legacyBacktick"].includes(mode);
    const accessible = new Set();
    if (modernOnPath && mode !== "notAccessible") accessible.add(modern);
    if (legacyOnPath) accessible.add(legacy);
    if (mode === "installation") accessible.add(installed);
    if (mode === "system") accessible.add(system);
    const ctl = new AbortController();
    const trace = [];
    const platform = {platform:windows?"win32":"linux",env:dirs};
    const resolver = load(resolveDecl, "getPowerShellConfig", {
      process:platform, win32:path.win32, constants:fs.constants,
      spawnSync(image, [arg], options) {
        assert.equal(image,"where");
        assert.ok(["pwsh.exe","powershell.exe"].includes(arg));
        assert.deepEqual(options,{encoding:"utf-8",timeout:5000,windowsHide:true});
        trace.push(".whereExe " + q(arg));
        if (mode === "whereError") throw Error("where");
        const hit = arg === "pwsh.exe" ? modernOnPath && modern : legacyOnPath && legacy;
        if (mode === "emptyOutput") return {status:0,stdout:"   "};
        return hit ? {status:0,stdout:" "+hit+"\r\nignored\r\n"} : {status:1,stdout:"ignored"};
      },
      accessSync(p, flag) {
        assert.equal(flag, fs.constants.F_OK);
        trace.push(".access " + q(p));
        if (!accessible.has(p)) throw Error("unavailable");
      }
    });
    const shared = load(sharedDecl, "({createLocalShellOperations,createShellToolDefinition})", {
      process:platform,constants:fs.constants,bashSchema,bashOutputSchema:{},DEFAULT_MAX_LINES:10,
      DEFAULT_MAX_BYTES:1024,BASH_UPDATE_THROTTLE_MS:100,createShellRenderers:()=>({}),getShellEnv:()=>({}),
      OutputAccumulator:class {
        constructor() {if (mode === "abort") ctl.abort();}
        finish() {} async closeTempFile() {} snapshot(){return {content:"",truncation:{truncated:false}};}
      },
      fsAccess:async (p, flag)=>{
        assert.equal(flag, fs.constants.F_OK);
        trace.push(".cwdAccess " + q(p));
        if (mode === "cwdError") throw Error("cwd");
      },
      spawn(image, argv, options) {
        assert.equal(options.detached,false);
        assert.deepEqual(options.stdio,["ignore","pipe","pipe"]);
        assert.equal(options.windowsHide,true);
        trace.push(".spawn ⟨"+q(image)+",["+argv.map(q).join(",")+"],"+q(options.cwd)+",none,false⟩");
        processes++;
        throw Error("recorded submission");
      }
    });
    const make = load(psDecl,"createPowerShellToolDefinition",{...shared,getPowerShellConfig:resolver,win32:path.win32});
    const {s} = env([make(dir)],[]);
    const tools = s._applyToolLoadout(mode === "inactive" ? [] : ["powershell"]);
    s._extensionRunner.createToolContext=()=>({cwd:dir,sessionManager:{getSessionId:()=>"s",getSessionFile:()=>undefined}});
    delete s._beforeToolCall;
    s._extensionRunner.hasHandlers=t=>t==="tool_call";
    s._extensionRunner.emitToolCall=async event=>{
      if (mode==="rewrite") event.input.command="updated";
      return {block:mode==="veto"};
    };
    s._installAgentToolHooks();
    const cmd = mode === "legacyBacktick" ? "text`" : "fixture λ";
    const args = {command:mode==="invalid"?{}:cmd};
    if (mode==="timeout") args.timeout=-1;
    if (route==="nested") await s._executeNestedToolCall("parent","powershell",args,{signal:ctl.signal});
    else await loop.executeToolCalls({tools},{content:[{type:"toolCall",id:"occ",name:"powershell",arguments:args}]},
      {toolExecution:"parallel",beforeToolCall:s.agent.beforeToolCall},ctl.signal,async()=>{});
    const first = "(fun n => if n == \"pwsh.exe\" then "+(modernOnPath?"some "+q(modern):"none")+
      " else "+(legacyOnPath?"some "+q(legacy):"none")+")";
    const os = "⟨"+windows+","+first+",(fun k => if k == \"ProgramFiles\" then "+q(dirs.ProgramFiles)+
      " else "+q(dirs.SystemRoot)+"),joinWin,(fun x => (["+Array.from(accessible,q).join(",")+"] : List String).contains x),lowerName⟩";
    const entered = !["inactive","veto","invalid"].includes(mode);
    const run = "run "+os+" "+q(dir)+" "+q(mode==="rewrite"?"updated":cmd)+" "+entered+" "+(mode!=="timeout")+" "+(mode==="abort")+" "+(mode!=="cwdError");
    lines.push("#guard "+run+" == ["+trace.join(",")+"]");
    count++;
  }
  assert.ok(processes > 0);
  fs.writeFileSync(path.join(out,"PiPowerShellObservations.lean"),lines.join("\n")+"\n");
  console.log(count+" stock PowerShell invocations, "+processes+" recorded shell submissions");
};
