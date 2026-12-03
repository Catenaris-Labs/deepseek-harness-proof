const assert=require("node:assert/strict");
const {oracle,literal}=require("./oracle.cjs");
const immediate=()=>new Promise(resolve=>setImmediate(resolve));

module.exports=function cases(out) {
  const defs=["open ApprovalBinding BatchAdmission BatchAdmissionFixtures",
    'private def normalQ : Approval.Question := ⟨true,true,"ask",false,false,false,""⟩',
    'private def ready : Approval.Stages := ⟨true,false,false,false,false,false,true,false,true⟩',
    'private def wrapped := Waterfall.bundled "dispatch" true true true false true'];
  const check=oracle(out,"BatchApprovalObservations","BatchAdmissionFixtures",defs);
  let count=0;
  async function run({answers,execute,p,gw,client,peer,agent,tokens,frames,entered,audits}) {
    const prefix="multi"+count++;
    const events=[],reads=[],signal=new AbortController().signal;
    const calls=answers.map((_,i)=>({id:"shared",name:"fixture",arguments:JSON.stringify({nested:[i,{value:"initial"}]})}));
    let release;
    const held=new Promise(resolve=>{release=resolve;});
    const batch=execute({calls,agent,signal,maxParallelToolCalls:3},{
      executionMode:exec=>{reads.push(exec.arguments.nested[0]);return {kind:"parallel"};},
      prepare:exec=>{events.push("prepare:"+exec.arguments.nested[0]);return p.prepare(exec);},
      async dispatch(exec) {
        const i=exec.arguments.nested[0];
        events.push("dispatch:"+i);
        if(i===0)await held;
        return p.dispatch(exec);
      },
      complete:async(_exec,slot)=>slot.result
    },()=>3);
    const actions=[];
    try {
      for(const [i,answer] of answers.entries()) {
        await immediate();
        const f=frames[i],id="evt"+(i+1);
        assert.ok(f);assert.equal(f.eventId,id);
        assert.equal(f.request.callId,calls[i].id);
        assert.equal(client.deliveries.size,1);
        const cap=prefix+"c"+i;
        defs.push("private def "+cap+" : Capture String := ⟨\"agent\",\"signal\",\"fixture\",\"shared\","+
          i+","+literal(calls[i].arguments)+"⟩");
        actions.push(".register "+literal(id)+" ⟨"+cap+",normalQ,ready,[0]⟩",
          '.reply ⟨"owner","answer",false,some 0,0,0,'+literal(id)+'⟩ (.result '+literal(answer)+')');
        const response=await gw.dispatchRpc("answer",{args:{clientId:client.id,eventId:id,outcome:{kind:"result",value:answer}}},peer.signal,peer);
        assert.equal(response.ok,true);
      }
      await immediate();
    } finally { release(); }
    const settled=await batch;
    assert.equal(settled.results.length,calls.length);
    assert.equal(new Set(tokens).size,calls.length);
    assert.deepEqual(audits.filter(([tag])=>tag==="approval/decided").map(([,x])=>x.outcome),answers);
    const kinds=answers.map(a=>a==="allowed-once"?"dispatch":"post-result");
    const plan=prefix+"plan",hs=prefix+"history";
    defs.push("private def "+plan+' : Scenario := ⟨["parallel","parallel","parallel"],['+kinds.map(literal).join(",")+'],3,false,false,none,none,none,"",0⟩',
      "private def "+hs+" := ApprovalLifetime.history (["+actions.join(",")+"] : List (ApprovalLifetime.Action String)) (fun _ => ⟨0,none⟩)");
    check.observe("observe "+plan,["done","3",...reads.map(i=>"mode:"+i),...events]);
    const dispatches="((BatchAdmission.run 3 (.choose 0) (tape "+plan+").1).2.filterMap BatchAdmission.sent)";
    const scheduler="BatchAdmission.bodyIndices "+dispatches+" (fun _ => wrapped)";
    const approved=hs+".map (fun (_,e) => e.capture.token)";
    check.observe("("+scheduler+").toArray",events.filter(e=>e.startsWith("dispatch:")).map(e=>Number(e.slice(9))));
    check.observe("("+scheduler+") == ("+approved+")",true);
    // The first admitted continuation is held while the other admitted ones run.
    check.observe("(let es := "+hs+"; ((es.drop 1 ++ es.take 1).flatMap (fun (k,e) => "+
      "[k,toString e.capture.token,e.capture.tool,e.capture.callId,e.capture.args])).toArray)",
      entered.flatMap(e=>["evt"+(e.token+1),String(e.token),e.tool,e.cid,e.args]));
  }
  return {run,write:()=>check.write()};
};
