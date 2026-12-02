// Execute the actual maintenance callback from initializeAgent; replace driver
// lifecycle, agent registry and the event bus at their public boundaries.
module.exports = function registryFixture(compiler,dsh) {
  const {file,load,methods} = require("./source-fixture.cjs")(compiler,dsh);
  const {ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const tree = file("core/session/src/index.ts");
  const loop = file("core/agent-loop/src/index.ts");
  const attachments = new WeakMap();
  const storeClass = only(tree,n=>ts.isClassDeclaration(n)&&n.name?.text==="SessionStore");
  const Store = methods(storeClass,["enter","announce","liveEntryFor","detachEntered"],{
    attachments, scopeOf:x=>x, scopeTarget:x=>x,
    collectSessionCallbacks:(ctx,args)=>args[1]==="session/created"?[ctx.created]:[],
  });
  const cb = only(decl(loop,"initializeAgent"),n=>ts.isCallExpression(n)&&n.expression.getText()==="agent.runMaintenance").arguments[0];
  const execute = load("async function run(agent, session, stored, assertLive, after, readyHook) {"+
    'let publication, detachAgent, detachSession, ready=false; const callerSignal=undefined; const abort=new AbortController(); '+
    'const id=session.id, source="resume", dispose=()=>{}, onCallerAbort=()=>{}, setup=after, loopCtx={agents:{enter(){return ()=>{};},async announce(){}}}; '+
    'try { return await ('+cb.getText()+')(); } finally {readyHook(ready);} }', "run",
    {raceAbort:promise=>Promise.resolve(promise)});
  function create(onCreated) {
    const store = new Store();
    store.store = new Map();
    store.ctx = {created:onCreated,logger:{warn(){}}};
    store.emitDisposed = ()=>{};
    return store;
  }
  async function publish(store,session,stored,owner,{live=()=>{},after=()=>{}}={}) {
    return execute.call(owner,{ctx:{sessions:store},cancel(){}},session,stored,live,after,()=>{});
  }
  return {create,publish};
};
