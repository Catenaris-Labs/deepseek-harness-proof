// Run the actual shell executors and local provider selection. A recording
// subprocess service accepts the handoff; no OS command or native probe runs.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

module.exports = function fixture(compiler,dsh,out) {
  require("./extract-shell-launch.cjs")(compiler,dsh,out);
  require("./extract-shell-profiles.cjs")(compiler,dsh,out);
  const profiles=require("./shell-profile-fixture.cjs")(compiler,dsh);
  const {file,methods,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const provider = file("sandbox/sandbox-local/src/index.ts");
  const values = (tree,names,env={}) => load(declarations(tree,names),"({"+names.join(",")+"})",env);
  const table = values(provider,["PLATFORM_CHAINS","STATIC_ENFORCEMENT","DENIAL_SIGNATURES",
    "WINDOWS_ACL_RUNNER_FAILURE_EXIT","RUNNER_FAILURE_RULES"],{LAUNCHER_FAILURE_EXIT:125,LAUNCHER_BIN:"fixture"});
  const lean = ["import ShellProfiles", "open HarnessSecurity HarnessSecurity.ShellLaunch",
    'private def canonical (s : String) := if s == "/work" then "/physical-work" else s',
    'private def fsHost : FileWrite.Host := ⟨fun _ => none,canonical,fun p => if p == "/missing" || p != canonical p then none else some p,"/tmp/fixture-home",fun _ _ => none⟩',
    'private def resources (bad : Bool) : ShellProfiles.Resources := ⟨fsHost,"fixture-landlock","sandbox-exec",["fixture-node","fixture-acl"],fun ro rw => ["fixture-read"] ++ ro ++ ["fixture-write"] ++ rw,fun r => "ws:" ++ r,fun s r => if bad then none else some ("private:" ++ s,"sid:" ++ r ++ ":" ++ s)⟩'];
  const q=JSON.stringify, list=xs=>"["+xs.map(q).join(",")+"]";
  const policy=p=>"⟨"+[q(p.mode),q(p.workspaceRoot),p.additionalWritableRoots?"some "+list(p.additionalWritableRoots):"none",
    p.sessionId===undefined?"none":"some "+q(p.sessionId)].join(",")+"⟩";
  const backend=b=>"⟨"+q(b.runner)+","+q(b.enforcement)+"⟩";
  const cache=b=>b===undefined?"none":b==="unavailable"?"(some none)":"(some (some "+backend(b)+"))";
  const codes = ["bash","pwsh"].map(shell=>{
    const local=file("shell/"+shell+"-local/src/index.ts"), boxed=file("shell/"+shell+"-sandbox/src/index.ts");
    const base=shell==="bash"?"LocalBashExecutor":"PwshLocalExecutor", sub=shell==="bash"?"SandboxBashExecutor":"SandboxPwshExecutor";
    const pick=(tree,name)=>only(tree,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name).getText();
    const check=shell==="bash"?"assertServiceableBashConfig":"assertServiceablePwshConfig";
    const baseMethods=["resolve","execute","executeArgv","spawnSpec","collected","onProcessDone",...(shell==="pwsh"?["argv"]:[])];
    const subMethods=["resolve","execute","confine","decorateResult","onProcessDone"];
    return [shell, declarations(local,["ENV_OVERRIDES","assertPositiveFinite",check,"finalOutput",...(shell==="pwsh"?["ENCODING_PREAMBLE"]:[])])+
      "\nclass "+base+" {"+baseMethods.map(n=>pick(local,n)).join("\n")+"}\nclass "+sub+" extends "+base+" {"+
      subMethods.map(n=>pick(boxed,n)).join("\n")+"}",sub];
  });
  let checks=0,serial=0;
  function guard(term,expected){lean.push("#guard ("+term+") == "+expected);checks++;}
  function session(platform) {
    const fault = new Error("fixture boundary");
    let trace, opts, cancel;
    const actual=profiles(()=>opts);
    const Provider=methods(provider,["confine","selectRunner","chainVerdict","probeRunner","landlockLauncher"],{
      ...table,SandboxUnavailableError:class extends Error {},
      canonicalPath:root=>{if(opts.badRoot)throw fault;return actual.canonical(root);}
    });
    const local=new Provider();
    local.internals={platform,landlockLauncher:"fixture-landlock",
      probeBwrap:()=>{trace.probes.push("bwrap");if(opts.bwrap==="throw")throw fault;return opts.bwrap==="full";},
      probeLandlock:()=>{trace.probes.push("landlock");if(opts.landlock==="throw")throw fault;return opts.landlock;}};
    local.runnerArgv=(runner,p)=>{
      trace.profile={runner,p};
      if(opts.badProfile)throw fault;
      try { return actual.prefix(runner,p); } catch(error) { trace.failed=error; throw error; }
    };
    const shell=platform==="win32"?"pwsh":"bash";
    const [,code,type]=codes.find(([name])=>name===shell);
    const Executor=load(code,type,{
      MAX_TIMER_DELAY_MS:2147483647,clampTimeout:(given,defaultMs,max)=>Math.min(given??defaultMs,max),
      deadline:(_signal,_ms)=>({signal:cancel.signal,[Symbol.dispose](){}}),
      timeoutOf:()=>opts.timing==="timeout"?"timeout":undefined,
      classifyRunnerFailure:()=>undefined,matchesSignature:()=>false,isRunnerSpawnFailure:()=>false
    });
    const executor=new Executor();
    executor.processFacts=new WeakMap();
    executor.pwshPath="fixture-pwsh";
    executor.config=Object.fromEntries(["timeoutMs","maxTimeoutMs","maxOutputBytes","maxSpillBytes","graceMs","cwd"]
      .map(key=>[key,{get:()=>key==="cwd"?"/default-cwd":1000}]));
    const reader={readFrom:()=>({text:"",lossy:false,nextOffset:0})};
    executor.ctx={
      sandboxPolicy:{resolve(){throw Error("unexpected deployment policy fallback");}},
      sandbox:{async confine(argv,p,signal) {
        trace.input=argv;
        const prepared=await local.confine(argv,p,signal);
        if(opts.timing==="late"||opts.timing==="timeout")cancel.abort(fault);
        return prepared;
      }},
      subprocess:{spawn(spec) {
        trace.spawn.push(spec);
        if(opts.spawnError)throw fault;
        return {done:Promise.resolve({exitCode:0,signal:null}),collected:{stdout:reader,stderr:reader}};
      }}
    };
    let prior="none";
    return async function run(request, composition, options={}) {
      opts={bwrap:"full",landlock:"partial",timing:"normal",...options};
      trace={probes:[],spawn:[]};cancel=new AbortController();
      const selectedBefore=local.selectedRunner;
      const id="launch"+serial++;
      const rootFn=opts.badRoot?"fun _ => none":'fun root => some (canonical root)';
      const option=x=>x==="throw"?"none":"some "+q(x);
      lean.push("private def "+id+"H : Host := ⟨"+q(platform)+", (fun r => if r == \"bwrap\" then "+
        option(opts.bwrap)+" else "+option(opts.landlock)+"), ("+rootFn+"), "+
        (opts.badProfile?"(fun _ _ => none)":"(ShellProfiles.prefixFor (resources "+Boolean(opts.badGrant)+"))")+"⟩");
      const cwd=request?.workdir??"/default-cwd";
      const command=request?.command??"fixture";
      const time="⟨"+(opts.timing!=="early")+","+(opts.timing==="normal")+"⟩";
      const cmd="⟨"+[q(command),q(cwd),q("fixture-pwsh")].join(",")+"⟩";
      const term=composition?"tool "+id+"H "+composition+" "+cmd+" "+prior+" "+time:
        "prepared "+id+"H "+policy(request.sandboxPolicy)+" "+cmd+" "+prior+" "+time;
      lean.push("private def "+id+" := "+term);
      if(request) {
        if(opts.timing==="early")cancel.abort(fault);
        const spec=executor.resolve({...request,onExpiry:opts.timing==="timeout"?"kill":composition?request.onExpiry:"none",signal:cancel.signal});
        try {
          const execution=await executor.execute(spec);
          await execution.done;
        } catch(error) {
          if(error!==fault && error!==trace.failed && !(error instanceof Error && error.constructor.name==="SandboxUnavailableError"))throw error;
        }
      }
      assert.ok(trace.spawn.length<=1);
      let spawn="none";
      if(trace.spawn.length) {
        const spec=trace.spawn[0], r=trace.profile;
        const source=r?"(.confined "+backend(local.selectedRunner)+" "+policy(r.p)+")":".direct";
        spawn="(some ⟨"+source+","+list(spec.argv)+","+q(spec.cwd)+"⟩)";
        if(r) assert.deepEqual(spec.argv.slice(-trace.input.length),trace.input);
      }
      guard(id+".spawn",spawn); guard(id+".cache",cache(local.selectedRunner));
      if(selectedBefore!==undefined) assert.deepEqual(trace.probes,[]);
      prior=id+".cache";
    };
  }
  const boundSessions={bash:session("linux"),pwsh:session("win32")};
  async function bound(shell,request,composition){await boundSessions[shell](request,composition);}
  async function finish() {
    const call=(mode,text="display fixture")=>({command:text,workdir:"/fixture/cwd",
      sandboxPolicy:{mode,workspaceRoot:"/work",additionalWritableRoots:["/shared","/space dir"],sessionId:"S"}});
    for(const platform of ["linux","win32","darwin","fixture-unsupported"]) {
      for(const opt of [{},{bwrap:"unusable",landlock:"partial"},{bwrap:"unusable",landlock:"full"},
        {bwrap:"unusable",landlock:"unusable"},{bwrap:"throw"},{bwrap:"unusable",landlock:"throw"}]) {
        const run=session(platform);
        await run(call("read-only"),null,opt);
        await run(call("workspace-write","多行\n带空格"),null,{});
      }
      for(const mode of ["read-only","workspace-write","danger-full-access"]) {
        const run=session(platform);
        const custom=call(mode);
        custom.sandboxPolicy.additionalWritableRoots=["/shared","/shared","/quote\"slash\\end","/tmp"];
        await run(custom,null);
        for(const extra of ["/work","/missing"]) await run({...custom,sandboxPolicy:{...custom.sandboxPolicy,additionalWritableRoots:[extra]}},null);
        await run({...custom,sandboxPolicy:{...custom.sandboxPolicy,sessionId:undefined}},null,{badGrant:true});
        for(const opts of [{badGrant:true},{timing:"early"},{badRoot:true},{badProfile:true},{timing:"late"},
          {timing:"timeout"},{spawnError:true},{}]) await run(call(mode),null,opts);
      }
    }
    fs.writeFileSync(path.join(out,"ShellLaunchObservations.lean"),lean.join("\n")+"\n");
    console.log("Shell policy, runner-cache and subprocess observations:",checks,"across",serial,"calls");
  }
  return {bound,finish};
};
