// Run the registered tool body, real owner cache, registry and local backend,
// ending at an in-memory subprocess service. No OS process is started.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const [compiler,root,out] = process.argv.slice(2);
const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,root);
const src=file("terminal/terminal-bash/src/index.ts");
const backend=load(declarations(src,["sandboxModeFences","ensureSandboxModeFence","childEnvironment","spawnArgv","BashTerminalBackend"]),
  "BashTerminalBackend",{CONTROLLED_PROMPT:"fixture",TerminalError:Error,SubprocessError:Error});
const Terminal=methods(file("terminal/terminal/src/index.ts"),["spawn","assertActive","ensureOwnerCleanup",
  "isLiveOwner","reserveName","reserveSpawn","removePendingSpawn","hasOwnerActivity"],{
  TerminalError:Error,TerminalBackendCleanupError:class extends Error{},brandString:s=>s});
const local=file("subprocess/subprocess-local/src/index.ts");
const integration=file("subprocess/subprocess-local/src/shell-activity.ts");
const prepareShellActivity=load(declarations(integration,["prepareShellActivity"]),"prepareShellActivity");
const scopeFile=file("subprocess/subprocess-local/src/linux-scope.ts");
function nativeAllocator(scoped,dialect,record) {
  let saved;
  const prepareLinuxTerminalScope=load(declarations(scopeFile,["scopeArgs","prepareLinuxTerminalScope"]),"prepareLinuxTerminalScope",{
    spawnRunnerInvocation:()=>["runner","bootstrap"],unitStem:()=>"fixture",LinuxScopeStartup:class{},
    createLinuxLaunchFiles:request=>{saved=request;return {requestPath:"memory"};},
    runnerEnvironment:()=>({}),cleanupLinuxLaunchFiles(){},process:{cwd:()=>"/launcher"}
  });
  const Provider=methods(local,["spawnTerminal"],{SubprocessError:Error,prepareShellActivity,prepareLinuxTerminalScope,
    targetEnvironment:r=>r.env,loadNodePty:()=>({spawn(file,args,opts){
      assert.equal(opts.useConptyDll,!scoped && dialect==="pwsh"?true:undefined);
      record.push([file,args,opts.cwd,saved?.cwd]);
      throw Error("fixture: captured allocation");
    }})});
  return Object.assign(new Provider(),{terminalInspector:{},internals:{platform:scoped?"linux":dialect==="pwsh"?"win32":"darwin"},
    selectContainmentMode:()=>scoped?"linux-scope":"fallback",linuxScopeDecision:{literalArgv:["--expand-environment=no"]}});
}
// Observe the same registered definition under the real batch/prepare/dispatch path.
const {ts,decl}=require("../lemmascript-catalog/source.cjs")(compiler);
const batch=file("core/tools/src/batch.ts"),pipeline=file("core/tools/src/pipeline.ts");
const executeBatch=load(batch.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n"),
  "executeToolBatch",{ToolBatchExecutionError:Error});
const guards=["isAborted","fuseToolSignals","toolAbortedBeforeDispatchResult","approvalDenial","isUnclassifiedCancellation"];
const stages=["get","resolveExecution","prepare","serviceAsk","dispatch","dispatchToolBody","callerCancelled","wrapperFailureResult"];
const Slot=load(guards.map(n=>decl(pipeline,n).getText()).join("\n")+"\nclass Slot {"+
  stages.map(n=>decl(pipeline,n).getText()).join("\n")+"}","Slot",{
    scopeTarget:()=>undefined,toolErrorResult:()=>({content:[],isError:true}),toolAbortedResult:()=>({content:[],isError:true}),
    APPROVAL_ERROR_NAME:"ApprovalError",APPROVAL_REJECTED:"rejected",APPROVAL_CANCELLED:"cancelled",
    APPROVAL_UNAVAILABLE:"unavailable",TOOL_ABORTED:"aborted",TOOL_ABORTED_BEFORE_DISPATCH:"aborted"});
async function runSlot(tool,actor,signal,gate,answer,veto,args={command:"fixture"},lookup=()=>tool,toolSet) {
  const slot=new Slot(),errorResult={isError:true,content:[]};
  let lookups=0;
  Object.assign(slot,{executionMode:()=>({kind:"exclusive"}),cancellationStates:new WeakMap(),deferredContexts:new WeakMap(),
    createExecution(exec){this.cancellationStates.set(exec,{callerSignal:signal,bodyInvoked:false});this.deferredContexts.set(exec,[]);return {kind:"ready",exec};},
    ctx:{get:()=>({request:async({agent,callId})=>{assert.strictEqual(agent,actor);assert.equal(callId,"1");return answer;}}),
      waterfall:async(_carrier,event,exec,next)=>event==="tools/execute"?next():{kind:gate,reason:"fixture"}},
    source:{}, tools:{checkGuards:()=>veto?{reason:"fixture"}:undefined,executable(name,owner,set){
      assert.strictEqual(owner,actor);assert.equal(name,tool.name);lookups++;return lookup(name,owner,set);}},
    createSuccessResult:()=>({content:[]}),normalizeDispatchResult:(_e,r)=>r,materializeFinalResult:r=>r,
    cancellationResult:()=>errorResult,complete:async(_exec,o)=>o.result});
  await executeBatch({agent:actor,signal,toolSet,calls:[{id:"1",name:tool.name,arguments:JSON.stringify(args)}]},slot,()=>1);
  assert.equal(lookups,Number(gate!=="deny" && answer!=="rejected" && !veto));
}
const q=JSON.stringify;
const lines=["import PtyAllocation","open HarnessSecurity HarnessSecurity.PtyAllocation","open HarnessSecurity.PtyLaunch HarnessSecurity.PtyLaunchSource",
  'private def host (mode : String) (same disposed dir : Bool) (conf : Option (List String)) : Host :=',
  '  ⟨fun _ => some (if same then 1 else 2),fun _ => disposed,id,fun n => n+4,fun _ => ⟨mode,8⟩,',
  '   fun _ => if dir then some "/workspace" else none,conf.map fun argv => fun _ _ _ => some argv⟩',
  'private def question (answer : String) : Approval.Question := ⟨true,true,"ask",false,false,false,answer⟩',
  'private def stages (veto : Bool) : Approval.Stages := ⟨true,false,veto,false,false,false,true,false,true⟩',
  'private def seen (r : Option Request) := r.map fun a => (a.argv,a.cwd,a.signal)'];
async function run(){
  let submits=0,allocations=0;
  for(const dialect of ["bash","pwsh"]) {
    const code=file("shell/tool-"+dialect+"-persistent/src/index.ts");
    const name=dialect==="bash"?"registerPersistentBash":"registerPersistentPwsh";
    const register=load(declarations(code,["TIMEOUT_CODE","persistentShells","executeCommand",name]),name,
      {defineTool:x=>x,deadline:signal=>({signal,[Symbol.dispose]() {}})});
    for(const scoped of [false,true])for(const mode of ["read-only","workspace-write","danger-full-access"]) {
      for(const scenario of ["normal","deny","guard","askAllowed","askDenied","noProvider","reject","empty","emptyProgram","ownerChanged","disposed","noDirectory","noBackend","cancelInConfine"]){
        const actor={id:"one",session:{},ctx:{effect(){},on(){}}};
        const foreign={id:actor.id,session:{}};
        const policy={mode,network:false,extra:{marker:8}};
        const executable=dialect==="bash"?"/fixture/bash":"/fixture/pwsh";
        const shellArgs=["-arg","space separated"];
        const configured=[executable,...shellArgs],wrapped=["/sandbox",...configured];
        const signalOwner=new AbortController();
        let tool,trace=[],native=[],observedSignal,calls=0;
        const provider=nativeAllocator(scoped,dialect,native);
        const ctx={effect(){},tools:{register:t=>{tool=t;}},get(k){
          if(k==="agents")return new Map([[actor.id,scenario==="ownerChanged"?foreign:actor]]);
          assert.equal(k,"sandbox");
          if(scenario==="noProvider")return;
          return {confine:async(argv,p,sig)=>{
            calls++;
            assert.deepEqual(argv,configured);assert.deepEqual(p,policy);assert.strictEqual(p.extra,policy.extra);
            assert.strictEqual(sig,observedSignal);
            if(scenario==="reject")throw Error("fixture: confine");
            if(scenario==="cancelInConfine")signalOwner.abort(Error("fixture: canceled"));
            return {argv:scenario==="empty"?[]:scenario==="emptyProgram"?["","x"]:wrapped};
          }};
        },workingDirectory:{ensure(o){assert.strictEqual(o,actor);
          if(scenario==="noDirectory")throw Error("fixture: dir");return "/workspace";}},
        sandboxPolicy:{resolve({session}){assert.strictEqual(session,actor.session);
          assert.equal(ctx.terminals.hasOwnerActivity(actor),true);
          return policy;}},
        subprocess:{spawnTerminal(req){
          assert.strictEqual(req.signal,observedSignal);
          assert.equal(req.env.DSH_SESSION_ID,actor.id);
          trace.push([req.argv,req.cwd,7]);return provider.spawnTerminal(req);
        }}};
        const conf={shellDialect:dialect,shellPath:executable,shellArgs,backendType:"shell",timeoutMs:1000};
        const b=new backend(ctx,conf);
        const receiver={spawn(spec){assert.strictEqual(spec.owner,actor);observedSignal=spec.signal;return b.spawn(spec);}};
        ctx.terminals=Object.assign(new Terminal(),{ctx,nextId:0,backends:new Map(
          scenario==="noBackend"?[]:[["shell",receiver]]),ownerCleanups:new Map(),sessions:new Map(),
          pendingSpawns:new Map(),reservedNames:new Map(),disposedOwners:new Set(scenario==="disposed"?[actor]:[])});
        register(ctx,conf);
        const gate=scenario==="deny"?"deny":scenario.startsWith("ask")?"ask":"allow";
        const answer=scenario==="askDenied"?"rejected":"allowed-once";
        await runSlot(tool,actor,signalOwner.signal,gate,answer,scenario==="guard");
        assert.equal(ctx.terminals.hasOwnerActivity(actor),false);
        const canEnter= !["deny","askDenied","guard","ownerChanged","disposed","noDirectory","noBackend"].includes(scenario);
        const direct=mode==="danger-full-access";
        assert.equal(calls,Number(canEnter && !direct && scenario!=="noProvider"));
        const sent=canEnter && (direct || scenario==="normal" || scenario==="askAllowed" || scenario==="emptyProgram");
        const argv=direct?configured:scenario==="emptyProgram"?["","x"]:wrapped;
        assert.deepEqual(trace,sent?[[argv,"/workspace",7]]:[]);
        const allocated=sent && argv[0]!=="";
        const alloc=scoped?["systemd-run",["--user","--scope","--quiet","--collect","--expand-environment=no",
          "--unit=fixture","--","runner","bootstrap","--",...argv],"/launcher","/workspace"]:[argv[0],argv.slice(1),"/workspace",undefined];
        assert.deepEqual(native,allocated?[alloc]:[]);
        submits+=Number(sent);allocations+=Number(allocated);
        const arr=a=>"["+a.map(q).join(",")+"]";
        const reply=scenario==="empty"?"(some [])":scenario==="emptyProgram"?'(some ["","x"])':["reject","noProvider"].includes(scenario)?"none":"(some "+arr(wrapped)+")";
        const h="(host "+q(mode)+" "+(scenario!=="ownerChanged")+" "+(scenario==="disposed")+" "+(scenario!=="noDirectory")+" "+reply+")";
        const frame="⟨true,true,"+(scenario!=="noBackend")+",true,"+(direct||scenario!=="cancelInConfine")+",7,"+q(executable)+","+arr(shellArgs)+"⟩";
        const model=(dialect==="pwsh")+" 1 2 3 4 [⟨\"1\","+q(dialect)+"⟩] 0 "+q(gate)+
          " (question "+q(answer)+") (stages "+(scenario==="guard")+") (fun _ => "+frame+") "+h;
        lines.push("#guard seen (fromModel "+model+") == "+(sent?'some ('+arr(argv)+',"/workspace",7)':"none"));
        const scope=scoped?'(some ⟨"fixture",["--expand-environment=no"],["runner","bootstrap"],"/launcher"⟩)':'none';
        const expected=allocated?"some ⟨"+q(alloc[0])+","+arr(alloc[1])+","+q(alloc[2])+","+
          (scoped?'some "/workspace"':'none')+"⟩":"none";
        lines.push("#guard finalCall "+model+" "+scope+" true == "+expected);
      }
    }
  }
  fs.writeFileSync(path.join(out,"PtyLaunchObservations.lean"),lines.join("\n")+"\n");
  console.log("168 batch-to-subprocess cases, "+submits+" provider requests, "+allocations+" captured node-pty calls");
}
module.exports={backend,Terminal,nativeAllocator,runSlot};
if (require.main===module) run().catch(e=>{console.error(e);process.exitCode=1;});
