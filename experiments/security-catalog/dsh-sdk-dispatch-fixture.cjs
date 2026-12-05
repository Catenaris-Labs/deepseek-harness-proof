// Use the stock public service, batch planner, preparation and body entry.
// The fixture supplies a selected native provider, policy and recording tool.
const assert = require("node:assert/strict");

module.exports = function dispatchFixture(compiler, root, util, duplicateToolCallError, createToolResultMessage) {
  const {file,methods} = require("./source-fixture.cjs")(compiler,root);
  const {execute} = require("./waterfall-fixture.cjs")(compiler,root,createToolResultMessage);
  const {Slot} = require("./native-approval-fixture.cjs")(compiler,root);
  const Service = methods(file("core/tools/src/index.ts"),["execute"],{duplicateToolCallError});
  const Creator = methods(file("core/tools/src/pipeline.ts"),["createExecution"],{
    ...util,createExecutionToken:()=>({}),toolErrorResult:error=>({content:[],isError:true,error})
  });
  return function capture(executions,prepared,bodies,web) {
    const slot = Object.assign(new Slot(),{
      createExecution:Creator.prototype.createExecution,executionMode:()=>({kind:"parallel"}),
      source:{},get:()=>({}),contentFinalizers:new WeakMap(),contentProjectors:new WeakMap(),
      deferredContexts:new WeakMap(),cancellationStates:new WeakMap(),
      tools:{checkGuards:exec=>exec.callId===web?.guardID?{reason:"fixture guard"}:undefined},
      ctx:{get:()=>web?.service,waterfall:async(_carrier,event,exec,next)=>{
        if(event==="tools/execute")return web ? web.checkpoint(exec,next) : next();
        assert.equal(event,"tools/pre-execute");
        prepared.push([exec.callId,exec.name,exec.arguments]);
        return {kind:web?"ask":exec.arguments?.permit===false?"deny":"allow",reason:"fixture"};
      }},
      resolveExecution:()=>({execute(args,exec){
        assert.equal(args,exec.arguments);
        bodies.push([exec.callId,exec.name,args]);
        return {content:[]};
      }}),
      createSuccessResult:(_exec,_tool,v)=>({...v,isError:false}),normalizeDispatchResult:(_exec,v)=>v,
      materializeFinalResult:v=>v,complete:async(_exec,s)=>s.result
    });
    const provider={execute(input){
      executions.push(input.calls);
      return execute(input,slot,()=>1);
    }};
    return Object.assign(new Service(),{selectExecutor:()=>provider});
  };
};
