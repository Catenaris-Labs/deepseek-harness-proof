// Execute the original fence inside the Cordis pre-dispatch callback, then
// inspect the actual Session log. Host storage, attachment, unrelated surface
// validation and listeners are fixtures. No terminal process is launched.
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {ts,parse,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const service=file("terminal/terminal/src/index.ts");
const local=file("terminal/terminal-bash/src/index.ts");
const log=file("core/session/src/index.ts");
const cordis=parse(fs.readFileSync(path.join(dsh,"vendor/cordis/src/events.ts"),"utf8"));
const Pty=methods(service,["hasOwnerActivity"]);
const Events=methods(cordis,["_resolve","emit","dispatch"],{Context:{filter:Symbol("scope")}});
const fence=load(declarations(local,["sandboxModeFences","ensureSandboxModeFence"]),"ensureSandboxModeFence");
const setMode=load(declarations(file("sandbox/sandbox-policy/src/session-mode.ts"),["setSandboxMode"]),"setSandboxMode");
const calls=declarations(log,["snapshotAppend","createAppendEvent","collectSessionCallbacks","invokeContainedSessionObservers"]);
const selected=["append","#appendEvents","commit"].map(name=>only(log,n=>ts.isMethodDeclaration(n)&&
  n.name.getText()===name && !!n.body).getText());
const Session=load(calls+"\nclass Actual {"+selected.join("\n")+"}","Actual",{
  SessionSeq:n=>n,snapshotJsonValue:structuredClone,deepFreeze:Object.freeze,validateSessionEventData(){},
});
const q=JSON.stringify,rows=["import PtyMode","open HarnessSecurity.PtyMode"];
function literal(entries){return "["+entries.map(([kind,mode])=>"⟨"+q(kind)+","+q(mode)+"⟩").join(",")+"]";}
let count=0, vetoes=0;
for(const pending of [0,1])for(const published of [false,true])for(const same of [false,true])
for(const folded of [undefined,"workspace-write"])for(const form of ["single","mixed","unchanged","other","detached"]) {
  const bus=Object.assign(new Events(),{_hooks:{}});
  const session=new Session(),foreign=new Session();
  const prior=folded?[["sandbox/mode",folded]]:[];
  for(const s of [session,foreign]){
    const entry={carrier:{},emitCtx:{events:bus,logger:{warn(){}}},id:"same-public-name"};
    s.publicationEntry=()=>form==="detached"?undefined:entry;
    s.log=prior.map(([type,mode])=>({type,data:{mode}}));
    s.surfaceManager={validateNext(){},prepareBatch(){return ()=>{};}};
  }
  const agent={id:"identical",session,ctx:{on(name,callback,opts){
    (bus._hooks[name]??=[]).push({callback,global:opts.global});
  }}};
  const another={id:agent.id,session:foreign};
  const terminal=Object.assign(new Pty(),{pendingSpawns:new Map([[agent,new Set(Array.from({length:pending},(_,i)=>i))]]),
    sessions:new Map([[3,{owner:published?agent:another}]])});
  const policy={defaultMode:"read-only",overrideOf:s=>s.log.findLast(e=>e.type==="sandbox/mode")?.data.mode};
  fence({terminals:terminal,sandboxPolicy:policy},agent);
  const target=same?session:foreign;
  const requested=form==="unchanged"?(folded??policy.defaultMode):"danger-full-access";
  const batch=form==="mixed"?[["note",""],["sandbox/mode",requested]]:
    form==="other"?[["note",""]]:[["sandbox/mode",requested]];
  let rejected=false;
  try {
    if(form==="mixed")target.append(batch.map(([kind,mode])=>[kind,{mode}]));
    else if(form==="other")target.append("note",{mode:""});
    else setMode(target,requested);
  } catch(error){
    assert.match(error.message,/cannot change sandbox mode/);
    rejected=true;
  }
  const expected=same && (pending>0||published) && ["single","mixed"].includes(form);
  assert.equal(rejected,expected);
  const stored=target.log.map(e=>[e.type,e.data.mode]);
  assert.deepEqual(stored,expected?prior:[...prior,...batch]);
  const f='⟨1,1,'+pending+',['+(published?1:2)+'],"read-only"⟩';
  rows.push("#guard (publish "+f+" "+(form!=="detached")+" true "+(same?1:2)+" none "+
    literal(prior)+" "+literal(batch)+").map (fun e => (e.kind,e.mode)) == ["+
    stored.map(([k,m])=>"("+q(k)+","+q(m)+")").join(",")+"]");
  count++;vetoes+=Number(rejected);
}
fs.writeFileSync(path.join(out,"PtyModeObservations.lean"),rows.join("\n")+"\n");
console.log(count+" session publications including "+vetoes+" pre-commit vetoes");
