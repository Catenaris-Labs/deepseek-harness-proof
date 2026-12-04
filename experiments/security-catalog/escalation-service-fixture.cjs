module.exports=function escalationServices(compiler,dsh){
  const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,dsh);
  const get=(tree,names,env={})=>load(declarations(tree,names),"({"+names.join(",")+"})",env);
  const sandbox=file("sandbox/sandbox/src/escalation.ts");
  const approval=file("interaction/user-approval/src/index.ts");
  class Refusal extends Error {}
  const {escalationDisplayReason}=get(file("sandbox/sandbox/src/locales.ts"),["en","zh","ja","es","fr","de","ru","pt","escalationDisplayReason"]);
  const {approveEscalation,validateEscalationArgs}=get(sandbox,["WIDER_MODES","approveEscalation","validateEscalationArgs"],{
    SandboxEscalationError:Refusal, escalationDisplayReason,
    assertNever:()=>{throw Error("unexpected normalized outcome");}
  });
  const Approval=methods(approval,["request","decide","effectivePolicy","overrideOf","approvalStateOf"],{
    brandString:x=>x,randomUUID:()=>"audit-id",scopeTarget:a=>a,OUTCOMES:get(approval,["OUTCOMES"]).OUTCOMES,
  });
  const File=methods(file("fs/tool-fs/src/sandbox.ts"),["resolvePolicy"],{approveEscalation,validateEscalationArgs,ToolArgsError:Refusal});
  return {Approval,File,Refusal,approveEscalation,validateEscalationArgs};
};
