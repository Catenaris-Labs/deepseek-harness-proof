// Shares the stock Session publication hooks, default JSONL writer and scheduled
// filesystem used by checkpoint-compare. Run it through that entry point.
const assert = require("node:assert/strict");
module.exports = function (compiler,dsh,out) {
  const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const {oracle,literal} = require("./oracle.cjs");
  const commands = file("api/session-controller/src/commands.ts");
  const sessionCode = file("core/session/src/index.ts");
  const inboxCode = file("core/agent-loop/src/inbox.ts");
  const messages = file("llm/llm/src/message.ts");
  const symbols = (tree,keys,env) => load(declarations(tree,keys),"({"+keys.join(",")+"})",env);
  const inboxProjection = inboxCode.statements.flatMap(n=>n.declarationList?.declarations || [])
    .find(n=>n.name.text==="inboxProjectionDefinition").initializer.expression.properties.find(n=>n.name?.text==="apply");
  const projection = load("const fold={"+inboxProjection.getText()+"}", "fold.apply");
  const resolve = symbols(commands,["resolvePromptFileReceipts"]);
  const SessionLogOffset = n=>n;
  const slice = methods(sessionCode,["snapshotEvents"],{SessionLogOffset}).prototype.snapshotEvents;
  const Inbox = methods(inboxCode,["splice","mutate"]);
  const Agent = methods(file("core/agent-loop/src/agent.ts"),["send","followup","steer","wakeDriver"],
    {abortedCancelCause:signal=>signal.aborted ? signal.reason : undefined});
  class RemoteError extends Error {}
  const defs = ["open PromptCheckpoint", "open PromptHistory Checkpoint", "set_option maxRecDepth 10000"];
  defs.push('private def textEnv : ReceiptBinding.Inputs String := ⟨false,false,true,fun _ => some ["fixture"],false,true,true,false,fun _ s => (s,true)⟩');
  const checks = oracle(out,"PromptCheckpointObservations","PromptCheckpoint",defs);
  const list = xs=>"["+xs.join(",")+"]";
  let serial = 0;
  async function run({c,session,store,writer,writes,ops,atHold,releaseHold}) {
    let messageId, state = {"next-turn":[],"next-step":[]};
    const {createUserMessage} = symbols(messages,["createUserMessage","createMessage"],
      {brandString:x=>x,deepFreeze:Object.freeze,randomUUID:()=>messageId});
    const Controller = methods(commands,["prompt","hasPromptRequest"],
      {...resolve,createUserMessage,SessionLogOffset,RemoteError,remoteErrorOf:e=>e instanceof RemoteError?e:undefined,AttachmentError:class extends Error {}});
    const controller = new Controller(), agent = new Agent(), inbox = new Inbox();
    const abort = new AbortController();
    if (c.aborted) abort.abort({kind:"user"});
    Object.assign(agent,{phase:{kind:"running",abort},session,id:session.id,inbox,lifetimeSignal:new AbortController().signal});
    Object.assign(inbox,{session,readState:()=>state,dispatch:{emit(){}}});
    session.inheritedEventCount=0;
    session.snapshotEvents=slice;
    Object.defineProperty(session,"seq",{get(){return this.log.length;}});
    const append = session.append;
    session.append = (type,data)=>{
      const e = append(type,data);
      state = projection(state,e);
      return e;
    };
    controller.promptReceipts=new WeakMap();
    controller.resolveAgent=async()=>agent;
    controller.ctx={agents:{get:()=>agent},attachments:{admitPromptContent:async ps=>ps},
      fileUploads:{bindPrompt:()=>({commit(){},[Symbol.dispose](){}})}};
    let memory="([] : List Event)",disk="({} : AuditQueue.State Event)";
    for (const [rid,id,mode] of [["A","a","steer"],["A","other","queue"],["B","b","queue"],["C","a","steer"]]) {
      messageId=id;
      const name="submission"+serial++;
      const lanes=["next-turn","next-step"].map(k=>list(state[k].map(m=>literal(m.id))));
      defs.push("private def "+name+" := submit 0 "+memory+" "+disk+" "+literal(rid)+" ⟨"+literal(id)+', "user",some '+literal(rid)+"⟩ "+
        lanes.join(" ")+" "+(mode==="steer")+' "running" '+!!c.aborted);
      const attempt=name+"Attempt";
      const place="(insertion "+lanes.join(" ")+" "+(mode==="steer")+' "running" '+!!c.aborted+" "+memory+".length ⟨"+literal(id)+', "user",some '+literal(rid)+"⟩)";
      defs.push("private def "+attempt+' := ReceiptBinding.admit {} {} [.plain "text" "fixture"] '+literal(rid)+
        " (connect textEnv 0 "+literal(rid)+" "+memory+" "+place+")");
      const prior=session.log.length;
      const accepted=await controller.prompt({requestId:rid,sessionId:session.id,mode,content:[{type:"text",text:"fixture"}]},
        {kind:"user",rpcId:rid}).then(v=>v.accepted,()=>false);
      checks.observe(name+".accepted",accepted);
      checks.observe(attempt+".accepted",accepted);
      checks.observe("("+name+".inserted.map Insertion.target).toList.toArray",session.log.slice(prior).map(e=>e.data.target));
      checks.observe("("+name+".inserted.map Insertion.start).toList.toArray",session.log.slice(prior).map(e=>e.data.start));
      memory=name+".memory";disk=name+".disk";
      checks.observe("("+memory+".map Event.seq).toArray",session.log.map(e=>e.seq));
      checks.observe("("+disk+".buffered.map Event.seq).toArray",writer.buffered.map(e=>e.seq));
      checks.observe(disk+".ack.length",writer.state.cursor);
      assert.deepEqual(ops,[]);
    }
    // Observe the same request by cold-scanning the actual acknowledged write
    // prefix. Failed or outstanding syncs do not advance the handle cursor.
    function inspect(status,trace) {
      const name="writer"+serial++;
      defs.push("private def "+name+" := diskState "+disk+" "+trace);
      const ack=writes.flat().slice(0,writer.state.cursor);
      const cold={log:ack,seq:ack.length,inheritedEventCount:0,snapshotEvents:slice};
      checks.observe(name+".ack.length",writer.state.cursor);
      checks.observe("("+name+".buffered.map Event.seq).toArray",writer.buffered.map(e=>e.seq));
      for(const rid of ["A","B","C"]) {
        checks.observe("(indexed 0 "+name+".ack).cache.known "+literal(rid),controller.hasPromptRequest(cold,rid));
        checks.observe("(indexed 0 "+memory+").cache.known "+literal(rid),controller.hasPromptRequest(session,rid));
      }
      if (status==="ok") assert.equal(ack.length,session.seq);
    }
    inspect("new","[]");
    const status=c.fail?"failed":"ok", point=c.fail||c.hold;
    const trace=(read)=>"[.beginWrite,.finishWrite "+c.existing+
      (point?" (fun tag => if tag = "+literal(point)+" then ."+read+" else .ok)":" (fun _ => .ok)")+"]";
    const flushed=store.flush(session).then(()=>"ok",()=>"failed");
    if(c.hold){await atHold;inspect("waiting",trace("waiting"));releaseHold();}
    assert.equal(await flushed,status);
    inspect(status,trace(status));
  }
  return {run,write:()=>checks.write()};
};
