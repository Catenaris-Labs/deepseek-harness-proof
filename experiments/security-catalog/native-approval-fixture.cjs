module.exports=function nativeApprovalFixture(compiler,dsh,scopeTarget=()=>undefined,randomUUID=()=>"fixture-request"){
  const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const serviceSource=file("interaction/user-approval/src/index.ts");
  const pipeline=file("core/tools/src/pipeline.ts");
  const Service=methods(serviceSource,["request","decide"],{
    brandString:x=>x,randomUUID,scopeTarget,
    OUTCOMES:load(declarations(serviceSource,["OUTCOMES"]),"OUTCOMES")
  });
  const codeNames=["APPROVAL_ERROR_NAME","APPROVAL_REJECTED","APPROVAL_CANCELLED","APPROVAL_UNAVAILABLE"];
  const codes=load(declarations(file("core/tools/src/error-codes.ts"),codeNames),"({"+codeNames.join(",")+"})");
  const helpers=["approvalDenial","isAborted","fuseToolSignals","toolAbortedBeforeDispatchResult"];
  const Slot=methods(pipeline,["prepare","serviceAsk","callerCancelled","dispatch","dispatchToolBody","wrapperFailureResult"],{
    ...load(declarations(pipeline,helpers),"({"+helpers.join(",")+"})",{
      ...codes,TOOL_ABORTED_BEFORE_DISPATCH:load(declarations(file("core/tools/src/contracts.ts"),["TOOL_ABORTED_BEFORE_DISPATCH"]),"TOOL_ABORTED_BEFORE_DISPATCH"),
      toolErrorResult:error=>({content:[],isError:true,error})
    }),
    scopeTarget,...codes,assertNever:load(declarations(file("util/values/src/index.ts"),["assertNever"]),"assertNever"),
    ToolNotFoundError:class extends Error{},toolErrorResult:error=>({content:[],isError:true,error})
  });
  return {Service,Slot};
};
