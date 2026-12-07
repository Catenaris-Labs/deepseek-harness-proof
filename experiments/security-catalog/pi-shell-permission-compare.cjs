// Run the real registry, schema validator, scheduler, stock tool and local
// executor. Substitute an observation sink for Node spawn.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
module.exports = async function compare({file, load, methods, declarations, loop, env, out}) {
  const tree = file("coding-agent/src/core/tools/bash.ts");
  const names = ["MAX_TIMEOUT_MS","MAX_TIMEOUT_SECONDS","resolveTimeoutMs","createLocalShellOperations",
    "createLocalBashOperations","resolveSpawnContext","createShellToolDefinition","bashToolConfig","createBashToolDefinition"];
  // Interpret just the four TypeBox constructors in the upstream Bash input
  // schema. The original Pi validator consumes the resulting JSON schema.
  const optional = new WeakSet();
  const Type = {
    String: attributes => ({type:"string", ...attributes}),
    Number: attributes => ({type:"number", ...attributes}),
    Optional: value => { optional.add(value); return value; },
    Object: properties => ({type:"object",properties,
      required:Object.keys(properties).filter(k => !optional.has(properties[k]))}),
  };
  const bashSchema = load(declarations(tree,["bashSchema"]),"bashSchema",{Type});
  await require("./pi-powershell-compare.cjs")({file,load,declarations,loop,env,out,bashSchema});
  await require("./pi-shell-output-compare.cjs")({file,load,declarations,loop,env,out,bashSchema});
  const shellFile = file("coding-agent/src/utils/shell.ts");
  const envKey = load(declarations(shellFile,["SHELL_COMMAND_ENV_VAR"]),"SHELL_COMMAND_ENV_VAR");
  const Runner = methods(file("coding-agent/src/core/extensions/runner.ts"), ["createToolContext","createContext","assertActive"]);
  const lines = ["import PiShellAuthority", "open HarnessSecurity PiInvocation PiShellAuthority"];
  const q = JSON.stringify;
  const list = xs => "[" + xs.map(x=>q(x)).join(",") + "]";
  let count = 0, starts = 0;
  const routes = ["serial","parallel","nested"];
  for (const route of routes) for (const transport of [undefined,"argv","stdin","env"]) {
    for (const mode of ["normal","empty","prefix","context","rewrite","veto","hookAbort","hookThrows",
      "owner","staleOwner","emptyOwner","inactive","invalid","earlyAbort","backendAbort","badTimeout","fractional","configError","cwdError"]) {
      const ctl = new AbortController();
      const flags = ["fixed flag","λ"], cwd = "/fixture/session", ctxCwd = mode === "context" ? "/fixture/context" : "";
      const command = mode === "empty" ? "" : "fixture text\n雪";
      const prefix = mode === "prefix" ? "configured prefix" : "";
      const traces = [], writes = [];
      const stop = new Error("recorded at process boundary");
      const make = load(declarations(tree,names),"createBashToolDefinition",{
        bashSchema,
        bashOutputSchema:{},bashToolSystemPromptContribution:{},createShellRenderers:()=>({}),
        DEFAULT_MAX_LINES:10,DEFAULT_MAX_BYTES:1024,BASH_UPDATE_THROTTLE_MS:1000,
        getShellEnv:()=>({}), SHELL_COMMAND_ENV_VAR:envKey, constants:{F_OK:0},
        getShellConfig:()=>{
          if (mode === "configError") throw Error("fixture resolver");
          return {shell:"fixture-shell",args:flags,commandTransport:transport};
        },
        fsAccess:async dir=>{
          assert.equal(dir,owner ? directory : (ctxCwd || cwd));
          if (mode === "cwdError") throw Error("fixture cwd");
        },
        OutputAccumulator:class {
          constructor() { if (mode === "backendAbort") ctl.abort(); }
          finish() {} async closeTempFile() {} snapshot() { return {truncation:{truncated:false},content:""}; }
        },
        spawn(image,argv,options) {
          traces.push("⟨"+q(image)+","+list(argv)+","+q(options.cwd)+","+
            (Object.hasOwn(options.env,envKey) ? "(some ("+q(envKey)+","+q(options.env[envKey])+"))" : "none")+
            ","+(options.stdio[0] === "pipe")+"⟩");
          return {stdin:{on(){},end(text){writes.push(text);}},once(){throw stop;}};
        },
      });
      const owner = ["owner","staleOwner","emptyOwner"].includes(mode);
      const directory = mode === "emptyOwner" ? "" : cwd;
      const stale = mode === "staleOwner" ? "session replaced" : "";
      const {s} = env([make(owner ? directory : cwd,{commandPrefix:prefix})],[]);
      s._extensionRunner.createToolContext=()=>({cwd:ctxCwd,sessionManager:{getSessionId:()=>"fixture",getSessionFile:()=>undefined}});
      if (owner) {
        const r = Object.assign(new Runner(), {cwd:directory,staleMessage:stale,getModel:()=>undefined,
          runtime:{getThinkingLevel:()=>undefined},sessionManager:{getSessionId:()=>"fixture",getSessionFile:()=>undefined}});
        s._extensionRunner.createToolContext=r.createToolContext.bind(r);
      }
      const active = mode !== "inactive";
      s._applyToolLoadout(active ? ["bash"] : []);
      s.agent.state.model={api:"fixture-local"};
      s.sessionManager={buildSessionProjection:()=>({messages:[]})};
      s._installAgentRequestProjection();
      const request = await s.agent.prepareRequest({context:{tools:[],messages:[]}});
      delete s._beforeToolCall;
      s._extensionRunner.hasHandlers=type=>type==="tool_call";
      s._extensionRunner.emitToolCall=async e=>{
        if (mode==="hookThrows") throw Error("fixture hook");
        if (mode==="hookAbort") ctl.abort();
        if (mode==="rewrite") e.input.command="hook value";
        return {block:mode==="veto"};
      };
      s._installAgentToolHooks();
      if (mode==="earlyAbort") ctl.abort();
      const args={command:mode==="invalid"?{}:command};
      if (mode==="badTimeout") args.timeout=-2;
      if (mode==="fractional") args.timeout=0.125;
      const call={type:"toolCall",name:"bash",arguments:args,id:"occ"};
      if (route==="nested") await s._executeNestedToolCall("outer","bash",args,{signal:ctl.signal});
      else await loop.executeToolCalls(request.context,{content:[call]},
        {toolExecution:route==="serial"?"sequential":"parallel",beforeToolCall:s.agent.beforeToolCall},ctl.signal,async()=>{});
      assert.ok(traces.length<=1);
      const capable = ["normal","empty","prefix","context","rewrite","fractional","owner","emptyOwner"].includes(mode);
      assert.equal(traces.length,Number(capable),route+"/"+transport+"/"+mode);
      const field = mode==="rewrite"?"hook value":command;
      const shellText = prefix ? prefix+"\n"+field : field;
      assert.deepEqual(writes,capable && transport==="stdin"?[shellText]:[]);
      const gates = "⟨"+[mode==="earlyAbort",true,mode!=="hookThrows",mode==="hookAbort",mode==="veto",false].join(",")+"⟩";
      const host = "⟨"+[q(cwd),q(ctxCwd),q(prefix),true,mode!=="badTimeout",mode==="backendAbort",
        mode!=="configError",mode!=="cwdError",q("fixture-shell"),list(flags),q(transport??"argv")].join(",")+"⟩";
      const tools=active?'[⟨"bash",3,1⟩]':"[]";
      const codec="⟨fun _ x => some x, fun _ _ => "+(mode==="invalid"?"none":"some 2")+"⟩";
      const term="dispatched 3 ."+(route==="nested"?"direct":route)+" "+tools+' ⟨"bash",0,"occ"⟩ '+gates+
        " "+codec+" true (fun _ => "+q(field)+") "+host;
      if (owner) {
        lines.push("#guard ("+term.replace(/^dispatched /,"sessionRequest ")+" "+q(directory)+" "+q(stale)+").toList == ["+traces.join(",")+"]");
      } else {
        lines.push("#guard ("+term+").toList == ["+traces.join(",")+"]");
      }
      if (!owner) lines.push("#guard ("+term.replace(/^dispatched /,"stdinWrite ")+" true).toList == "+list(writes));
      count++; starts+=traces.length;
    }
  }
  fs.writeFileSync(path.join(out,"PiShellAuthorityObservations.lean"),lines.join("\n")+"\n");
  console.log(count+" stock Pi bash dispatches; "+starts+" captured spawn requests");
};
