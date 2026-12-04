const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {registry,session,append,Policy,setSandboxMode}=require("./policy-cache-fixture.cjs")(compiler,dsh);
const {literal:L,oracle}=require("./oracle.cjs");
const audit=oracle(out,"PolicyCacheObservations","PolicyCache",["open PolicyCache",
  'private def s (x : Option String) := x.getD "<unset>"',
  'private def seen (r : Read (Option String)) := match r with | .ok c => #["ok",toString c.count,s c.state] | .gap c => #["gap",toString c.count,s c.state]',
  'private def recovered (r : Cold (Option String)) := match r with | .ok n v => #["ok",toString n,s v] | .gap => #["gap"] | .reread => #["reread"] | .invalid => #["invalid"]']);
const rows=[
  {type:"sandbox/mode",data:{mode:"read-only"}},{type:"approval/policy",data:{policy:"never"}},
  {type:"tool/result",data:{mode:"danger-full-access",policy:"ask"}},{type:"sandbox/mode",data:{mode:"workspace-write"}},
  {type:"turn/start",data:{}},{type:"approval/policy",data:{policy:"ask"}},{type:"sandbox/mode",data:{mode:"read-only"}}];
const str=x=>x??"<unset>",opt=x=>x==null?"none":"(some "+L(x)+")";
const ev=e=>"⟨"+[e.type,e.data.mode??"",e.data.policy??""].map(L).join(",")+"⟩";
const row=e=>"("+e.seq+","+ev(e)+")";
const list=es=>"["+es.map(row).join(",")+"]";
const stored=(c,k)=>k==="mode"?c.state:c.state.policy;
const cell=(c,k)=>c?"(some ⟨"+(c.observedSeq+1)+","+opt(stored(c,k))+"⟩)":"none";
const unitKeys=[["mode","sandboxMode"],["policy","approvalState"]];
async function live(){
  const {reg,mode,approval}=await registry(),handles={mode,policy:approval};
  const services=Object.assign(new Policy(),{sandboxModeProjectionHandle:mode,defaultMode:"workspace-write",
    workspaceRoot:"/fixture",writableRootRegistrations:new WeakMap(),ctx:{get:()=>undefined}});
  const sessions=[session("same"),session("same")];
  function inspect(s){
    for(const [k,key] of unitKeys){
      const cells=reg.registrations.get(key).cells,before=cell(cells.get(s),k);
      handles[k].stateOf(s);
      const c=cells.get(s);
      audit.observe("seen (read "+k+" none "+before+" "+list(s.log)+")",["ok",String(c.observedSeq+1),str(stored(c,k))]);
    }
    const m=services.resolve({session:s}).mode;
    const history="["+s.log.map(ev).join(",")+"]";
    audit.observe("("+history+".foldl mode none).getD \"workspace-write\"",m);
  }
  function deliver(s,e){
    const samples=unitKeys.map(([k,key])=>cell(reg.registrations.get(key).cells.get(s),k));
    reg.drive(s,e);
    unitKeys.forEach(([k,key],i)=>{
      const c=reg.registrations.get(key).cells.get(s);
      audit.observe("seen (drive "+k+" none "+samples[i]+" "+list(s.log)+" "+row(e)+")",
        ["ok",String(c.observedSeq+1),str(stored(c,k))]);
    });
  }
  for(const [i,s] of sessions.entries()){
    rows.forEach((e,n)=>{const r=append(s,rows[(n+i)%rows.length]);
      if(n===2||n===4){deliver(s,r);deliver(s,s.log[n-1]);}
      if(n===3)inspect(s);
    });
  }
  sessions.forEach(inspect);
  for(const m of ["read-only","workspace-write","danger-full-access"]){
    setSandboxMode(sessions[0],m);
    const written=sessions[0].log.at(-1);
    audit.observe("(modeRecord "+L(m)+").tag",written.type);
    audit.observe("(modeRecord "+L(m)+").mode",written.data.mode);
    append(sessions[0],rows[2]);
    sessions.forEach(inspect);
  }
  // A catch-up failure leaves earlier contiguous rows in the live cell.
  const t=session("new");mode.stateOf(t);
  rows.slice(0,4).forEach(e=>append(t,e));t.log[2]={...t.log[2],seq:4};
  assert.throws(()=>mode.stateOf(t),/missing seq 2/);
  assert.throws(()=>services.resolve({session:t}),/missing seq 2/);
  const c=reg.registrations.get("sandboxMode").cells.get(t);
  audit.observe("seen (read mode none (some ⟨0,none⟩) "+list(t.log)+")",["gap",String(c.observedSeq+1),str(c.state)]);
}
async function cold(){
  const {reg,mode}=await registry(true),s=session("persisted"),checkpoints=[];
  const snap=()=>checkpoints.push(reg.checkpoint(s).sandboxMode);
  snap();rows.forEach(e=>{append(s,e);snap();});
  const check=(entry,base,events)=>{
    let result;
    try{
      const c=reg.restore(entry?{sandboxMode:entry}:{},events,base,s.header,0).checkpoint.sandboxMode;
      result=["ok",String(c.seq),str(c.val)];
    }catch(e){
      if(e.message.includes("re-read from seq 0"))result=["reread"];
      else if(e.message.includes("missing seq"))result=["gap"];
      else{assert.equal(e.name,"ZodError");result=["invalid"];}
    }
    const ok=entry&&[null,"read-only","workspace-write","danger-full-access"].includes(entry.val);
    const cp=entry?"(some ⟨"+entry.ver+",("+entry.seq+"),"+(ok?"some "+opt(entry.val):"none")+"⟩)":"none";
    audit.observe("recovered (restore mode none 1 "+cp+" "+base+" "+list(events)+")",result);
  };
  for(const base of [0,1,4,7]){
    for(const end of [base,Math.min(rows.length,base+2),rows.length]){
      const slice=s.log.slice(base,end);
      for(const entry of [undefined,...checkpoints,{...checkpoints[2],ver:2},{...checkpoints[3],val:"invalid"}])
        check(entry,base,slice);
    }
  }
  check(undefined,0,[s.log[0],s.log[2],s.log[3]]);
  check(checkpoints[2],2,[s.log[2],s.log[4]]);
  // Install a real persisted checkpoint into another live Session and catch up.
  const copy=session("reopened",rows);
  const prefix=4;
  reg.hydrate(copy,{sandboxMode:checkpoints[prefix]},[],prefix);
  const c=reg.registrations.get("sandboxMode").cells.get(copy),before=cell(c,"mode");
  const value=mode.stateOf(copy);
  audit.observe("seen (read mode none "+before+" "+list(copy.log)+")",["ok",String(copy.seq),str(value)]);
}
(async()=>{await live();await cold();console.log("Recorded "+audit.write()+" live permission projection and checkpoint observations.");})()
  .catch(e=>{console.error(e);process.exitCode=1;});
