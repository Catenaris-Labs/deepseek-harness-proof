// Compare the model-facing run protocol at its first Host activation call or
// Client request publication. The activation stub records the accepted plan.
const assert=require("node:assert/strict");
const {literal:q}=require("./oracle.cjs");
module.exports=async function compare(Runner,defs,check){
  defs.push('private def routeLabel : Route → String | .refused s => s | .activate => "activate" | .request true => "request-approval" | .request false => "request-start"');
  let count=0;
  for(const current of [undefined,"v1","v2"])for(const mode of ["run","update"]){
    for(const flag of ["normal","foreign","absent","no-version","starting","pending","aborted","pending-aborted"]){
      for(const [client,approved,future] of [[false,false,false],[true,false,false],[true,true,false],[true,false,true]]){
        const owner=flag==="foreign"?"other":"owner",exists=flag!=="absent",has=flag!=="no-version";
        const starting=flag==="starting",pending=flag.startsWith("pending"),aborted=flag.endsWith("aborted");
        const pkg={name:"fixture",packageId:"v1",hostCode:"fixture",clientCode:client?"fixture":undefined};
        const plugin={pluginId:"plugin",sessionId:owner,packages:new Map(has?[["v1",pkg]]:[]),
          currentPackageId:current,approvedClientPackages:new Set(approved?["v1"]:[]),clientVersionUpdatesApproved:future};
        const runner=new Runner(),requests=[],events=[],starts=[];
        runner.registry={get:id=>id==="plugin"&&exists?plugin:undefined,pendingRequestFor:()=>pending?"prior":undefined,
          mintPluginRunId:()=>"run-id",mintApprovalRequestId:()=>"ask-id",armRequest:(id,ticket)=>requests.push({id,...ticket})};
        runner.starting=new Map(starting?[["plugin",{}]]:[]);
        runner.ctx={emit:(topic,event)=>events.push({topic,...event})};
        runner.activate=async(plan,id,attach,attempt)=>{
          assert.equal(plan.plugin,plugin);assert.equal(plan.definition,pkg);assert.equal(id,undefined);assert.equal(attach,false);
          starts.push(attempt);return {ok:true,packageId:"v1",pluginRunId:"run-id",waitingFor:[]};
        };
        const result=await runner.run({id:"owner"},"plugin","v1",mode,aborted?AbortSignal.abort():new AbortController().signal);
        let label=result.reason;
        if(starts.length){
          assert.equal(starts.length,1);assert.equal(result.status,"running");assert.equal(starts[0].packageId,"v1");label="activate";
        }else if(requests.length){
          const [req]=requests;
          assert.equal(events.length,1);assert.equal(req.id,"ask-id");assert.equal(req.agentId,"owner");assert.equal(req.pluginId,"plugin");
          assert.equal(req.packageId,"v1");assert.equal(req.mode,mode);assert.equal(req.pluginRunId,"run-id");
          assert.equal(events[0].topic,"cordis/request-run");assert.equal(events[0].requiresApproval,req.requiresApproval);
          label=req.requiresApproval?"request-approval":"request-start";
        }
        assert.equal(starts.length+requests.length,result.ok?1:0);
        const value=has?'(fun key => if key = "v1" then some ⟨'+client+','+approved+'⟩ else none)':'(fun _ => none)';
        const registry=exists?'(fun k => if k = "plugin" then some ⟨'+q(owner)+','+(current?'some '+q(current):'none')+','+value+','+future+'⟩ else none)':'(fun _ => none)';
        check.observe('routeLabel (modelRun '+registry+' "owner" "plugin" "v1" '+q(mode)+' '+starting+' '+aborted+' '+pending+')',label);
        count++;
      }
    }
  }
  console.log("Dynamic package run:",count,"source decisions");
};
