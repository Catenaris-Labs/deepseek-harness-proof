// The logger records arguments, including reference identity; no logging backend
// or durable storage is assumed. Registration, report and invalidation run upstream.
const assert=require("node:assert/strict");
const {oracle}=require("./oracle.cjs");
module.exports=function warningChecks(compiler,root,out) {
  const {file,load,methods,declarations}=require("./source-fixture.cjs")(compiler,root);
  const tree=file("api/remote-access/src/index.ts");
  const Source=methods(tree,["registerPolicy","report","invalidate"],{
    canonicalJson:load(declarations(tree,["canonicalJson"]),"canonicalJson")});
  require("./extract-policy-warnings.cjs")(compiler,root,out);
  const check=oracle(out,"PolicyWarningObservations","PolicyWarnings",[
    "open PolicyWarnings PolicyWarningData Refusal","private def sess (s : String) := Remote.session s",
    'private def tags (ws : List (Warning String)) := ws.map (fun w => match w with | .heading s => "h:" ++ s | .payload s => "e:" ++ s)'
  ]);
  const q=JSON.stringify;
  function logger(pol,tags,token) {
    pol.report=Source.prototype.report;
    pol.reported=new Set();
    pol.ctx={logger:{warn:v=>tags.push(typeof v==="string"?"h:"+v:"e:"+token(v))}};
  }
  function attach(pol,thrown) {
    const tags=[];
    logger(pol,tags,v=>{assert.equal(v,thrown);return v.message;});
    return (owner,args)=>{
      const kind=owner?"owner":"member";
      check.observe('(tags (observeCall [] 0 '+q(kind)+' '+args+').2).toArray',tags);
    };
  }
  function history() {
    const pol=new Source(),tags=[],term=[],objects=[],refs=new Map(),tokens=new Map(),dispose=new Map();
    logger(pol,tags,v=>{assert.ok(tokens.has(v));return tokens.get(v);});
    pol.ctx.effect=fn=>fn(); pol.policies=new Map();pol.followers=new Set();
    function checkPrefix() {
      const replay='(run [] (['+term.join(",")+'] : List (Event String)))';
      check.observe('(tags '+replay+'.2).toArray',tags);
      check.observe('(('+JSON.stringify(objects.map((_,i)=>i))+' : List Nat).map '+replay+'.1.contains).toArray',
        objects.map(obj=>pol.reported.has(obj)));
    }
    function install(kind) {
      const stop=pol.registerPolicy(kind,{bindings:()=>[]});
      const entry=pol.policies.get(kind), id=objects.length;
      refs.set(entry,id);objects.push(entry);dispose.set(id,stop);
      term.push('.invalidate');checkPrefix();return id;
    }
    function fail(id,reason) {
      const obj=objects[id],err=Object.freeze({tag:reason});
      tokens.set(err,reason);pol.report(obj,"evaluate a condition for fixture/read",err);
      term.push('(.fault '+refs.get(obj)+' '+q(obj.kind)+' "evaluate a condition for fixture/read" '+q(reason)+')');
      checkPrefix();
    }
    const m=install("member"),other=install("other");
    fail(m,"first");fail(other,"second");fail(m,"repeat");fail(other,"repeat2");
    pol.invalidate({kind:"other"});term.push('.invalidate');checkPrefix();
    fail(m,"member after other invalidation");fail(other,"after other");fail(m,"repeat3");
    dispose.get(m)();term.push('.invalidate');checkPrefix();
    const newMember=install("member");
    assert.notEqual(objects[m],objects[newMember]);
    fail(newMember,"new registration");fail(other,"different registration");
    pol.invalidate();term.push('.invalidate');checkPrefix();
    fail(newMember,"again");fail(newMember,"last");
  }
  function mixedCalls() {
    const {Policy}=require("./gateway-fixture.cjs")(compiler,root);
    const pol=new Policy(), tags=[], history=[];
    const thrown=new Error("callback observation");
    logger(pol,tags,v=>{assert.equal(v,thrown);return v.message;});
    pol.followers=new Set();pol.policies=new Map();
    let mode="allow";
    const kind="member", id=0, endpoint="fixture/read";
    const entry={kind,policy:{
      bindings:()=>{
        if(mode==="listing")throw thrown;
        if(mode==="condition")return [{resource:{kind:"global"},role:{actions:[endpoint]},condition:()=>{throw thrown;}}];
        return mode==="allow"?[{resource:{kind:"global"},role:{actions:[endpoint]}}]:[];
      },
      explain:()=>{if(mode==="explanation")throw thrown;return "policy-failed";}
    }};
    pol.policies.set(kind,entry);
    for(const scenario of ["allow","explicit","listing","condition","reset","explicit","explanation","listing",
      "reset","owner","follow","condition","allow","condition"]) {
      mode=scenario;
      if(scenario==="reset"){
        Source.prototype.invalidate.call(pol,{kind:"different"});
        history.push(".invalidate");
      }else{
        const owner=scenario==="owner", a=scenario==="follow"?"remoteAccess/follow":endpoint;
        const principal={kind:owner?"owner":kind};
        pol.decide({principal,action:a,resources:[{kind:"global"}],args:{}});
        const rules=mode==="allow"?'[⟨Remote.global,#["fixture/read"],none⟩]':mode==="condition"?
          '[⟨Remote.global,#["fixture/read"],some (fun _ _ => .failed "callback observation")⟩]':'[]';
        const ex=mode==="explanation"?'(.failed "callback observation")':'(.reason "policy-failed")';
        const p=mode==="listing"?'(.failed "callback observation")':'(.installed '+rules+' '+ex+')';
        history.push('(.request '+id+' '+q(principal.kind)+' '+owner+' '+q(a)+' [] '+p+')');
      }
      const replay='(calls [] ['+history.join(",")+'])';
      check.observe('(tags '+replay+'.2).toArray',tags);
      check.observe(replay+'.1.contains 0',pol.reported.has(entry));
    }
  }
  return {attach,write(){history();mixedCalls();return check.write();}};
};
