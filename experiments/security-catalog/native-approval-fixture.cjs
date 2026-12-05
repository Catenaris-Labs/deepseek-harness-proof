module.exports=function nativeApprovalFixture(compiler,dsh,scopeTarget=()=>undefined,randomUUID=()=>"fixture-request"){
  const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const serviceSource=file("interaction/user-approval/src/index.ts");
  const pipeline=file("core/tools/src/pipeline.ts");
  const Service=methods(serviceSource,["request","decide"],{
    brandString:x=>x,randomUUID,scopeTarget,
    OUTCOMES:load(declarations(serviceSource,["OUTCOMES"]),"OUTCOMES")
  });
  const helpers=["approvalDenial","isAborted","fuseToolSignals","toolAbortedBeforeDispatchResult"];
  const Slot=methods(pipeline,["prepare","serviceAsk","callerCancelled","dispatch","dispatchToolBody","wrapperFailureResult"],{
    ...load(declarations(pipeline,helpers),"({"+helpers.join(",")+"})",{
      APPROVAL_ERROR_NAME:"ApprovalError",TOOL_ABORTED_BEFORE_DISPATCH:"aborted",
      toolErrorResult:error=>({content:[],isError:true,error})
    }),
    scopeTarget,APPROVAL_REJECTED:"rejected",APPROVAL_CANCELLED:"cancelled",APPROVAL_UNAVAILABLE:"unavailable",
    ToolNotFoundError:class extends Error{},toolErrorResult:error=>({content:[],isError:true,error})
  });
  return {Service,Slot};
};
