// Observe node-pty after the real batch, owner cache, policy resolver, local
// provider and PTY backend. Filesystem, native probes and process allocation
// are in-memory IO boundaries.
const assert=require("node:assert/strict");
const fs=require("node:fs"), path=require("node:path");
const [compiler,root,out]=process.argv.slice(2);
const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,root);
const {backend,Terminal,nativeAllocator,runSlot}=require("./pty-launch-compare.cjs");
const policyFile=file("sandbox/sandbox-policy/src/index.ts"),local=file("sandbox/sandbox-local/src/index.ts");
const helpers=["resolveAdditionalWritableRoots","isExecutionWorldPath"];
const validation=load(declarations(policyFile,helpers),"({"+helpers.join(",")+"})",{isAbsolute:path.posix.isAbsolute});
const Policy=methods(policyFile,["resolve","overrideOf","sessionWorkspaceRoot","registerWritableRoot"],
  {...validation,SandboxInvalidRootError:Error});
const tables=["PLATFORM_CHAINS","STATIC_ENFORCEMENT","DENIAL_SIGNATURES","WINDOWS_ACL_RUNNER_FAILURE_EXIT","RUNNER_FAILURE_RULES"];
const values=load(declarations(local,tables),"({"+tables.join(",")+"})",{LAUNCHER_FAILURE_EXIT:125,LAUNCHER_BIN:"fixture"});
const makeProfiles=require("./shell-profile-fixture.cjs")(compiler,root);
const q=JSON.stringify, list=xs=>"["+xs.map(q).join(",")+"]", opt=(x,format=q)=>x===undefined?"none":"(some "+format(x)+")";
const lines=["import PtyProvider","open HarnessSecurity PtyProvider",
  'private def canonical (s : String) := if s == "/work" then "/physical-work" else s',
  'private def resources (bad : Bool) : ShellProfiles.Resources := ⟨⟨fun _ => none,canonical,fun p => if p == "/missing" || p != canonical p then none else some p,"/tmp/fixture-home",fun _ _ => none⟩,"fixture-landlock","sandbox-exec",["fixture-node","fixture-acl"],fun ro rw => ["fixture-read"] ++ ro ++ ["fixture-write"] ++ rw,fun r => "ws:" ++ r,fun s r => if bad then none else some ("private:" ++ s,"sid:" ++ r ++ ":" ++ s)⟩',
  'private def host : PtyLaunch.Host := ⟨fun _ => some 1,fun _ => false,id,fun _ => 5,fun _ => ⟨"",0⟩,fun _ => some "/delivery",none⟩',
  'private def st : Approval.Stages := ⟨true,false,false,false,false,false,true,false,true⟩',
  'private def question : Approval.Question := ⟨true,true,"ask",false,false,false,"allowed-once"⟩'];
async function run(){
  let count=0,issued=0;
  for(const platform of ["linux","darwin","win32","other"]){
    const win=platform==="win32",dialect=win?"pwsh":"bash",scoped=platform==="linux";
    const tool=file("shell/tool-"+dialect+"-persistent/src/index.ts");
    const factory=win?"registerPersistentPwsh":"registerPersistentBash";
    const register=load(declarations(tool,["TIMEOUT_CODE","persistentShells","executeCommand",factory]),factory,
      {defineTool:x=>x,deadline:signal=>({signal,[Symbol.dispose](){}})});
    for(const test of ["stock","default","read","direct","header","fallback","invalidCwd","invalidGrant","deny","ask",
      "removed","partial","unavailable","cachedPass","cachedMiss","partialCache","firstProbeThrows","badGrant"]){
      if(!scoped && ["partial","unavailable","cachedPass","cachedMiss","partialCache","firstProbeThrows"].includes(test))continue;
      if(test==="badGrant"&&!win)continue;
      const mode=test==="read"?"read-only":test==="direct"?"danger-full-access":undefined;
      const cwd=test==="invalidCwd"?"relative":["header","fallback"].includes(test)?undefined:"/work";
      const header=test==="fallback"?undefined:"/original";
      const session={id:"same-public-id",header:{cwd:header}};
      const foreign={id:session.id,header:{cwd:"/foreign"}};
      const actor={id:"actor",session,ctx:{effect(){},on(){}}};
      const profiles=makeProfiles(()=>({badGrant:test==="badGrant"}));
      const Provider=methods(local,["confine","selectRunner","chainVerdict","probeRunner","landlockLauncher"],
        {...values,canonicalPath:profiles.canonical,SandboxUnavailableError:Error});
      const probeState={b:true,land:"partial"};
      const provider=Object.assign(new Provider(),{internals:{platform,landlockLauncher:"fixture-landlock",
        probeBwrap:()=>{if(probeState.b===null)throw Error("fixture probe");return probeState.b;},probeLandlock:()=>probeState.land},
        runnerArgv:(r,p)=>profiles.prefix(r,p)});
      let past=[];
      const probe=(b,l)=>"(fun k => if k == \"bwrap\" then "+(b===null?"none":'some '+q(b?"full":"unusable"))+" else some "+q(l)+")";
      if(["cachedPass","cachedMiss","partialCache","firstProbeThrows"].includes(test)){
        probeState.b=test==="cachedPass"?true:test==="firstProbeThrows"?null:false;
        probeState.land=test==="partialCache"?"partial":"unusable";
        past.push(probe(probeState.b,probeState.land));
        try {await provider.confine(["prior"],{mode:"read-only",workspaceRoot:"/first"});}
        catch(e){assert.ok(["cachedMiss","firstProbeThrows"].includes(test));}
      }
      probeState.b=!["partial","unavailable","cachedPass"].includes(test);
      probeState.land=["unavailable","cachedPass"].includes(test)?"unusable":"partial";
      const cfg=test==="stock"?undefined:["/permitted"],grant=test==="invalidGrant"?"/missing":"/grant";
      const policy=new Policy();
      Object.assign(policy,{defaultMode:"workspace-write",workspaceRoot:"/base",additionalWritableRoots:cfg,
        writableRootRegistrations:new WeakMap(),sandboxModeProjectionHandle:{stateOf:s=>s===session?mode:"danger-full-access"},
        ctx:{get:()=>({get:s=>s===session?cwd:"/foreign"}),effect:fn=>fn()}});
      policy.registerWritableRoot(foreign,"/foreign-only");
      const drop=test==="stock"?undefined:policy.registerWritableRoot(session,grant);
      if(test==="removed")drop();else if(drop)policy.registerWritableRoot(session,"/permitted");
      const grants=!drop||test==="removed"?undefined:[grant,"/permitted"];
      const gate=test==="deny"?"deny":test==="ask"?"ask":"allow";
      const native=[],allocator=nativeAllocator(scoped,dialect,native);
      let toolDef;
      const ctx={effect(){},tools:{register:t=>{toolDef=t;}},get:k=>k==="agents"?new Map([[actor.id,actor]]):provider,
        workingDirectory:{ensure:o=>{assert.strictEqual(o,actor);return "/delivery";}},sandboxPolicy:policy,subprocess:allocator};
      const config={shellDialect:dialect,shellPath:"/fixture/"+dialect,shellArgs:["-arg","space separated"],backendType:"shell",timeoutMs:1000};
      ctx.terminals=Object.assign(new Terminal(),{ctx,nextId:0,backends:new Map([["shell",new backend(ctx,config)]]),
        ownerCleanups:new Map(),sessions:new Map(),pendingSpawns:new Map(),reservedNames:new Map(),disposedOwners:new Set()});
      register(ctx,config);
      await runSlot(toolDef,actor,new AbortController().signal,gate,"allowed-once",false);
      const expected=gate!=="deny" && test!=="invalidCwd" && (mode==="danger-full-access" ||
        (platform!=="other" && !(test==="invalidGrant" && !win) && !["unavailable","cachedMiss","badGrant"].includes(test)));
      assert.equal(native.length,Number(expected),platform+" "+test);
      if(native.length)assert.ok(!native.flat(Infinity).some(v=>typeof v==="string"&&v.includes("/foreign-only")));
      const policyArg="⟨PtyPolicySource.baseMode,\"/base\","+opt(cfg,list)+",fun _ => \"same-public-id\",fun _ => "+opt(mode)+
        ",fun _ => "+opt(cwd)+",fun _ => "+opt(header)+",fun _ => "+opt(grants,list)+",fun p => p.startsWith \"/\"⟩";
      const localArg="⟨"+q(platform)+",resources "+(test==="badGrant")+",["+past.join(",")+"],"+probe(probeState.b,probeState.land)+",fun _ => true⟩";
      const frame="(fun _ => ⟨true,true,true,true,true,7,"+q(config.shellPath)+","+list(config.shellArgs)+"⟩)";
      const scope=scoped?'(some ⟨"fixture",["--expand-environment=no"],["runner","bootstrap"],"/launcher"⟩)':'none';
      const result=native.length?"some ⟨"+q(native[0][0])+","+list(native[0][1])+","+q(native[0][2])+","+opt(native[0][3])+"⟩":"none";
      lines.push("#guard finalCall "+win+" 1 2 3 4 [⟨\"1\","+q(dialect)+"⟩] 0 "+q(gate)+" question st "+
        frame+" "+policyArg+" "+localArg+" host "+scope+" true == "+result);
      count++;issued+=native.length;
    }
  }
  fs.writeFileSync(path.join(out,"PtyProviderObservations.lean"),lines.join("\n")+"\n");
  console.log(count+" local policy-to-allocation comparisons, "+issued+" node-pty calls");
}
run().catch(e=>{console.error(e);process.exitCode=1;});
