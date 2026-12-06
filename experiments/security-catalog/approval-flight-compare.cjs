// Drive a real request through the asynchronous boundary of a Web approval.
// The first owner withholds its response until the requested registry change
// finishes. Each fixture has fresh buses, queues, peers and pending maps.
module.exports = async function compareFlight({
  out, table, bus, create, lifetime, gateway, feed, Slot, observe, oracle, literal,
}) {
  const assert = require("node:assert/strict");
  const ask = "approval/request";
  const proof = oracle(out,"ApprovalFlightObservations","ApprovalInFlight",[
    "open HarnessSecurity.ApprovalInFlight HarnessSecurity.WebApproval",
    'private def key (i : Nat) := "evt" ++ toString i',
    "private def scope (_ : Nat) : Scope := ⟨some 0,some 0,true⟩",
    "private def ids (xs : List Nat) := (xs.map toString).toArray",
    'private def attempt (i current : Nat) (deliveries : Option (List Nat)) (v : Replies.Answer) : Attempt := ⟨scope i,key i,⟨[(current,⟨"client",current,true⟩)],current+1,deliveries⟩,⟨"client",key i,i,"owner","answer",false,v⟩,.waiting⟩',
    'private def label : Phase → String | .ready => "ready" | .pending i => "pending " ++ toString i | .result i v => toString i ++ " " ++ v | .terminal => "terminal" | .failed => "failed"',
    'private def audits (rows : List Lean.Json) := rows.map (fun r => #[Fork.kind r,Fork.txt (Fork.data r) "id", if Fork.kind r == "approval/asked" then Fork.txt (Fork.data r) "toolName" else Fork.txt (Fork.data r) "outcome"]) |>.toArray',
  ]);
  const list = xs => "[" + xs.join(",") + "]";
  async function scenario(mode) {
    const events = bus(), sources = [], bindings = new Map();
    const history = [], edits = [], seen = [], captured = [], ticks = [], rows = [], checks = [];
    const controller = new AbortController();
    const agent = {id:"session",ctx:{effect:fn=>fn()},session:{append(tag,data){
      rows.push([tag,data.id,data.toolName ?? data.outcome]);
    }}};
    const hasSecond = ["replace-later","detach-later","keep-later"].includes(mode);
    let started = false, label, pendingCleanup;
    function currentRoster() {
      return (events._hooks[ask] ?? []).map(hook => bindings.get(hook.callback));
    }
    function change(action) {
      if (started) edits.push(".edit (" + action + ")");
      else history.push(action);
    }
    function makeSource(existingGateway) {
      const id = sources.length, eventKey = "evt" + id;
      const gw = existingGateway ?? new (gateway(()=>gw.fixtureEventKey))();
      gw.fixtureEventKey = eventKey;
      if (!existingGateway) {
        for (const method of ["registerRemoteEvents","consumeRemoteEvents","closeRemoteEvents"])
          gw[method] = lifetime.prototype[method];
        gw.pendingRemoteEvents = new Map();
        const settle = gw.settleRemoteEvent.bind(gw);
        gw.settleRemoteEvent = (pending,outcome) => {
          if (outcome.kind === "result") {
            const owner = sources.find(s=>s.gw === gw && s.eventKey === pending.id);
            assert.ok(owner);
            label = owner.id+" "+outcome.value;
          }
          return settle(pending,outcome);
        };
      }
      gw.remoteEventClients = new Map();
      const peer = feed.peer("owner"), arrived = Promise.withResolvers();
      const src = {gw,id,eventKey,peer,arrived};
      gw.remoteEventClients.set("client",{id:"client",peer,answers:true,deliveries:new Map(),queue:{
        end(){},push(frame){ if (frame.type === "waterfall") arrived.resolve(frame); },
      }});
      const source = create({on(name,handler){
        const callback = name !== ask ? handler : function(...args) {
          seen.push(id);
          edits.push(".enter");
          const result = handler.apply(this,args);
          if (mode === "close-buffered" && id === 0) pendingCleanup = close(src);
          return result;
        };
        const remove = events.on(name,callback);
        if (name === ask) {
          bindings.set(events._hooks[ask].at(-1).callback,id);
          src.detach = () => {remove(); change(".dispose "+id);};
        }
        return remove;
      }});
      src.remove = gw.registerRemoteEvents(source,{home:"local"});
      change(".mount "+id+" "+table.length);
      sources.push(src);
      return src;
    }
    async function close(src) {
      edits.push(".close "+src.id);
      await src.remove();
      change(".dispose "+src.id);
    }
    function state() {
      return "(ApprovalInFlight.run scope key (start "+list(history)+" false (fun _ => true)) "+list(edits)+")";
    }
    function checkpoint(src) {
      assert.equal(src.gw.pendingRemoteEvents.has(src.eventKey),true);
      proof.observe("label "+state()+".phase","pending "+src.id);
    }
    async function respond(src,value) {
      const outcome = value === "next" ? {kind:"next"} : {kind:"result",value};
      const encoded = value === "next" ? ".next" : "(.result "+literal(value)+")";
      const client = src.gw.remoteEventClients.get("client");
      const current = sources.find(s=>s.peer === client.peer).id;
      const pending = src.gw.pendingRemoteEvents.get(src.eventKey);
      const ds = pending ? "(some "+list(Array.from(pending.deliveries,c=>sources.find(s=>s.peer===c.peer).id))+")" : "none";
      edits.push(".reply "+src.id+" (attempt "+src.id+" "+current+" "+ds+" "+encoded+")");
      const rpc = src.gw.dispatchRpc("answer",{args:{clientId:"client",eventId:src.eventKey,outcome}},src.peer.signal,src.peer);
      return rpc;
    }
    let first = makeSource(), retired;
    if (mode === "fresh-after-close") {
      retired = first;
      await retired.remove();
      change(".dispose "+retired.id);
      first = makeSource(retired.gw);
    }
    const second = hasSecond ? makeSource() : undefined;
    const original = events.waterfall.bind(events);
    events.waterfall = (target,name,req,inner) => {
      assert.equal(name,ask);
      captured.push(...currentRoster());
      return original(target,name,req,()=>{edits.push(".enter"); label="terminal"; return inner();});
    };
    const Service = observe((marker,_input,v)=>{
      if (marker === "failed") label = "failed";
      ticks.push(["failed","answer"].includes(marker) ? "normalize" : marker);
      return v;
    },"audit",()=>agent);
    const svc = Object.assign(new Service(),{effectivePolicy:()=>"ask",approvalStateOf:()=>({turnOpen:true}),ctx:events});
    const slot = new Slot(), exec = {name:"probe",arguments:{},agent,signal:controller.signal,callId:"call"};
    slot.ctx = {get:()=>svc,waterfall:async()=>({kind:"ask"})};
    slot.createExecution = ()=>({kind:"ready",exec});
    slot.callerCancelled = ()=>{checks.push(controller.signal.aborted); return controller.signal.aborted;};
    slot.tools = {checkGuards:()=>mode === "guard" ? {reason:"guard"} : undefined};
    slot.materializeFinalResult = x=>x;
    started = true;
    const prepared = slot.prepare(exec);
    if (mode !== "close-buffered") {
      const frame = await first.arrived.promise;
      assert.equal(frame.eventId,first.eventKey);
      checkpoint(first);
      if (retired) {
        await respond(retired,"allowed-once");
        checkpoint(first);
      }
      if (mode === "close-current") {
        await close(first);
        makeSource(first.gw);
        await respond(first,"allowed-once");
      } else {
        if (mode === "detach-current") first.detach();
        if (mode === "replace-later") {await close(second); makeSource(second.gw);}
        if (mode === "detach-later") second.detach();
        if (mode === "mount-late") makeSource();
        const pass = hasSecond || mode === "mount-late";
        const reply = respond(first,pass ? "next" : mode === "deny" ? "rejected" : "allowed-once");
        if (mode === "close-after-answer") await close(first);
        assert.ok((await reply).ok);
        if (second && mode !== "replace-later") {
          await second.arrived.promise;
          checkpoint(second);
          assert.ok((await respond(second,"allowed-once")).ok);
        }
      }
    }
    const result = await prepared;
    await pendingCleanup;
    assert.deepEqual(seen,captured.slice(0,seen.length));
    assert.ok(label);
    const final = state();
    proof.observe("ids "+final+".remaining",captured.slice(seen.length).map(String));
    proof.observe("ids (ApprovalProfile.snapshot "+final+".live false (fun _ => true))",currentRoster().map(String));
    proof.observe("label "+final+".phase",label);
    const gates = '⟨true,true,true,true,true,false,'+(mode === "guard")+','+(checks[1]??false)+','+(checks[2]??false)+',"ask"⟩';
    const evaluated = "(ApprovalInFlight.prepare "+final+" "+list(ticks.map(t=>"."+t))+" "+gates+' [] [] ⟨"audit","probe",some "call",none⟩ .null .null)';
    proof.observe(evaluated+".2",result.kind === "dispatch");
    proof.observe("audits "+evaluated+".1",rows);
    for (const src of sources) await src.remove();
  }
  const modes = ["allow","deny","guard","detach-current","close-current","close-buffered","close-after-answer",
    "mount-late","keep-later","replace-later","detach-later","fresh-after-close"];
  for (const mode of modes) await scenario(mode);
  console.log("In-flight approval:",modes.length,"schedules,",proof.write(),"observations");
};
