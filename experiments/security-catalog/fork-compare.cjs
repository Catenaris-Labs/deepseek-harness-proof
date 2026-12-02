// Execute gateway -> controller -> fork command -> real seed and repair.
// The child create service only captures its input. No persistent sessions.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {literal,oracle}=require("./oracle.cjs");
const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {Gateway,Policy,FixtureError}=require("./gateway-fixture.cjs")(compiler,dsh);
const defs=["open Fork Lean HarnessSecurity.Remote",
  'private def json (s : String) := (Json.parse s).toOption.getD .null'];
const check=oracle(out,"ForkObservations","Fork",defs);
const repair=file("core/session/src/repair.ts"), commands=file("api/session-controller/src/commands.ts");
const int=n=>{if(!Number.isSafeInteger(n)||n<0)throw Error("invalid sequence");return n;};
const helpers=["CLOSER_TEXT","TOOL_OUTCOME_UNKNOWN","TOOL_NOT_STARTED","openTurnClosers"];
const cls=repair.statements.find(n=>n.name?.text==="ToolCallRecovery");
const close=load(declarations(repair,helpers)+cls.getText(),"openTurnClosers",{SessionSeq:int,brandString:x=>x,deepFreeze:x=>x});
const seed=load(declarations(file("core/session/src/fork.ts"),["buildForkSeed"]),"buildForkSeed",{SessionSeq:int,openTurnClosers:close});
const Controller=methods(file("api/session-controller/src/index.ts"),["fork"],{Remote:()=>()=>{},RemoteError:FixtureError});
const Readers=methods(file("api/session-controller/src/agent.ts"),["presetForObservation"],{});
const Commands=methods(commands,["fork","forkWorkspace"],{buildForkSeed:seed,SessionSeq:int,SessionLogOffset:int,
  randomUUID:()=>"child",brandString:x=>x,RemoteError:FixtureError,SessionQueryError:FixtureError,
  latestCompletedPrefixBoundary:load(declarations(commands,["latestCompletedPrefixBoundary"]),"latestCompletedPrefixBoundary")});
const resolveSessionResource=load(declarations(file("api/session-controller/src/session-resource.ts"),["resolveSessionResource"]),"resolveSessionResource");
function log(rows){
  return rows.map(([type,data,op],seq)=>({type,seq,time:100+seq,data,...(op?{surfaceOp:op}:{})}));
}
const asks=(...ids)=>["assistant/message",{turn:1,step:2,message:{content:ids.map(id=>({type:"tool-call",id}))}},"append"];
const end=(id,step,op)=>["tool/result",{turn:1,step,message:{source:{callId:id}}},op];
const records=[
  log([]),log([["session/title",{title:"only metadata"}]]),
  log([["turn/start",{turn:1}],["step/start",{step:2}],asks("a","b"),["tool/call",{callId:"a"}],end("a",3,"append"),
    end("b",2,"replace"),end("a",2,"append"),["approval/asked",{id:"pending"}],["step/end",{}],["turn/end",{}],
    ["session/title",{title:"public"}],["agent/inbox/moved",{}],["session/title",{title:"tail"}]]),
  log([["turn/start",{turn:1}],asks("x","y","x"),["tool/call",{callId:"x"}],asks("x"),["tool/call",{callId:"y"}]]),
  log([["turn/start",{turn:1}],["turn/end",{}],["session/title",{title:"new"}],["user/message",{},"append"]])
];
const opts=(n)=>n===undefined?"none":"(some "+n+")";
const json=e=>"json "+literal(JSON.stringify(e));
for(const [i,events] of records.entries())defs.push("private def events"+i+" : List Json := ["+events.map(json).join(",")+"]");
let n=0;
async function compare({which=2,cut,mode="allow",live=true,migration=false,persisted,preset="stock",exists=true}){
  const events=records[which];
  const sid="source",seen=[],created=[];
  const command=new Commands(),controller=new Controller(),reader=new Readers();
  const observation={header:{id:sid,cwd:"fixture"},events,projections:{values:{agentPreset:preset}},
    persistedEventCount:persisted,[Symbol.dispose](){}};
  const env={sessions:{get:()=>live?{}:undefined},sessionQuery:{observeSession:async k=>{
    seen.push(k);if(!exists)throw new FixtureError("SESSION_QUERY_SESSION_NOT_FOUND","fixture");return observation;}},
    get:()=>({stat:async()=>({formatStatus:migration?"migration-required":"current"})}),
    workspaceRegistry:{list:()=>[]},agentDefaultModel:{currentSelection:()=>({provider:"local",model:"model"})},
    agents:{create:async spec=>{created.push(spec);return {};}}};
  reader.composeAgent=async v=>({agentPreset:v,setup:()=>{}});
  Object.assign(command,{ctx:env,agents:reader});Object.assign(controller,{ctx:env,commands:command});
  const gw=new Gateway(),pol=new Policy(),owner=mode==="owner",action="session/fork";
  const resource=mode==="other"?"unrelated":sid;
  pol.policies=new Map([["member",{policy:{bindings:()=>[{resource:{kind:"session",id:resource},role:{actions:[action]}}]}}]]);
  pol.report=()=>{};
  const descriptor={namespace:"session",method:"fork",implementation:"fork",service:"fixture",parameters:[{name:"request",wire:"request"}],invocation:{kind:"service"}};
  const ctx={get:()=>controller,extend:()=>ctx};gw.resolveReceiverContext=async()=>ctx;
  gw.resolveDescriptor=()=>descriptor;gw.resourceReaders=()=>undefined;gw.resolveParameter=async(p,args)=>args[p.wire];
  gw.ctx={typert:{resources:{entries:()=>[{kind:"session",resolve:resolveSessionResource}]}},remoteAccess:pol};
  const req={sessionId:sid,allowMigration:false,...(cut===undefined?{}:{atSeq:cut})};
  const result=await gw.invoke({namespace:"session",method:"fork",args:{request:req},peer:{principal:{kind:owner?"owner":"member"}},signal:new AbortController().signal})
    .then(value=>({value}),error=>({error}));
  if(result.error)assert.ok(["remote-access/denied","session/migration-required","session/fork-unavailable","session/not-found"].includes(result.error.code),String(result.error));
  assert.deepEqual(seen,(owner||mode==="allow")&&(live||!migration)?[sid]:[]);
  const i=n++;
  const snap='(fun _ _ => some [⟨"session",'+literal("id:"+resource)+',#["session/fork"],false,false,"allow"⟩])';
  const src="⟨events"+which+","+opts(persisted)+',some "fixture",some '+literal(preset)+"⟩";
  defs.push("private def forkCase"+i+" := Fork.remote "+owner+' true "source" '+opts(cut)+" [] [] "+snap+" "+(live||!migration)+
    ' (fun k => if k = "source" ∧ '+exists+" = true then some "+src+" else none)");
  const value="forkCase"+i;
  check.observe(value+".isSome",created.length===1);
  assert.equal(created.length,result.value?1:0);
  if(created.length){
    const c=created[0];assert.equal(result.value.sessionId,c.sessionId);
    check.observe('('+value+'.map (fun c => #[c.parentId,toString c.inherited,toString c.sharedEnd,c.cwd.getD "",c.preset.getD ""]) |>.getD #[])',
      [c.parentSource.sessionId,String(c.inheritedEventCount),String(c.parentSource.endSeq),c.meta.cwd,c.meta.agentPreset]);
    defs.push("private def expected"+i+" : List Json := ["+c.seed.map(json).join(",")+"]");
    check.observe("("+value+".map (·.seed) == some expected"+i+")",true);
  }
}
(async()=>{
  for(const [which,events] of records.entries())for(const cut of [undefined,...events.map(e=>e.seq),events.length])
    await compare({which,cut,persisted:Math.floor(events.length/2)});
  for(const mode of ["allow","owner","other"])for(const [live,migration,exists] of [[false,true,true],[false,false,true],[true,true,true],[true,false,false]])
    await compare({which:2,cut:3,mode,live,migration,exists,preset:"alternate"});
  console.log("Recorded "+check.write()+" fork admission, complete seed and metadata observations for Lean.");
})().catch(e=>{console.error(e);process.exitCode=1;});
