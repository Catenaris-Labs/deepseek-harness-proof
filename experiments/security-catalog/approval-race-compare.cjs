// Preserve the production promise chain. Synchronous observers mark the
// existing normalization and resolution callbacks without adding an await.
const assert=require("node:assert/strict");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const {decl,ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const {oracle,literal:L}=require("./oracle.cjs");
const source=file("interaction/user-approval/src/index.ts");
const proof=oracle(out,"ApprovalRaceObservations","ApprovalRace",[
  "open HarnessSecurity.ApprovalRace",
  'private def view (x : Option String) := x.getD "<pending>"',
]);
const {Slot}=require("./native-approval-fixture.cjs")(compiler,dsh);
const decide=decl(source,"decide"),chain=decl(decide,"answer").initializer;
const callbacks=chain.arguments,fn=decide.getText();
const insertions=[
  [callbacks[0].body,'observe("answer",outcome,'+callbacks[0].body.getText()+')'],
  [callbacks[1].body,'observe("failed",undefined,'+callbacks[1].body.getText()+')'],
];
for(const [marker,value] of [["abort","'cancelled'"],["deliver","outcome"]]){
  const resolver=only(decide,n=>ts.isCallExpression(n)&&n.expression.getText()==="resolve"&&n.arguments[0].getText()===value);
  insertions.push([resolver.arguments[0],'observe("'+marker+'",undefined,'+value+')']);
}
let transformed=fn;
for(const [node,replacement] of insertions.sort((a,b)=>b[0].pos-a[0].pos)){
  const start=node.getStart()-decide.getStart(),end=node.end-decide.getStart();
  assert.equal(transformed.slice(start,end),node.getText());
  transformed=transformed.slice(0,start)+replacement+transformed.slice(end);
}
const vocab=load(declarations(source,["OUTCOMES"]),"OUTCOMES");
const classText="class Service {"+decl(source,"request").getText()+"\n"+transformed+"}";
const eventsTerm=events=>"["+events.map(([k,v])=>k==="answer"?".answer "+L(v):"."+k).join(",")+"]";
const drain=()=>new Promise(r=>setImmediate(r));
let cases=0;
async function exercise({raw="allowed-once",policy="ask",timing="normal",signal=true,service=true,agent=true,
  open=true,askOK=true,decisionOK=true,guard=false,kind="return",direct=false}={}){
  const ctl=new AbortController(),events=[],rows=[];
  const entered=Promise.withResolvers(),release=Promise.withResolvers();
  let between=false,completed=false,dispatched=false,resolution,prepared,svcReply,early=false;
  const Service=load(classText,"Service",{brandString:x=>x,randomUUID:()=>"uuid",scopeTarget:()=>undefined,OUTCOMES:vocab,
    observe(k,input,v){
      events.push([k,input]);
      if(k==="answer"&&timing==="between")queueMicrotask(()=>{between=true;ctl.abort();});
      return v;
    }});
  const session={append(tag,data){
    if(tag==="approval/asked"&&!askOK||tag==="approval/decided"&&!decisionOK)throw Error("fixture append failed");
    rows.push({tag,data});
    if(tag==="approval/decided"&&timing==="after")ctl.abort();
  }};
  const svc=new Service();
  svc.approvalStateOf=()=>({turnOpen:open});
  svc.effectivePolicy=()=>policy;
  svc.ctx={waterfall(_carrier,tag,req,next){
    assert.equal(tag,"approval/request");
    entered.resolve();
    if(kind==="syncThrow")throw Error("fixture");
    if(kind==="reject")return Promise.reject(Error("fixture"));
    if(kind==="fallback")return next();
    return release.promise;
  }};
  const request=async req=>{
    early=!!req.signal?.aborted;
    svcReply=await svc.request(req);
    return svcReply;
  };
  const seen={caller:false,late:false};
  async function run(){
    if(timing==="early"&&direct)ctl.abort();
    if(direct){await request({agent:{session},toolName:"probe",callId:"call",signal:signal?ctl.signal:undefined});return;}
    const exec={name:"probe",agent:agent?{session}:undefined,callId:"call",arguments:{},signal:ctl.signal};
    const slot=new Slot();
    slot.createExecution=()=>({kind:"ready",exec});
    slot.ctx={get:()=>service?{request}:undefined,waterfall:async(_carrier,event)=>{
      assert.equal(event,"tools/pre-execute");
      if(timing==="early")ctl.abort();
      return {kind:"ask"};
    }};
    slot.serviceAsk=async(...args)=>{resolution=await Slot.prototype.serviceAsk.apply(slot,args);return resolution;};
    let reads=0;
    slot.callerCancelled=()=>{const n=reads++;if(n===1)seen.caller=ctl.signal.aborted;if(n===2)seen.late=ctl.signal.aborted;return ctl.signal.aborted;};
    slot.tools={checkGuards:()=>guard?{reason:"test guard"}:undefined};
    slot.materializeFinalResult=x=>x;
    prepared=await slot.prepare(exec);
    dispatched=prepared.kind==="dispatch";
  }
  const op=run().catch(e=>{if(!direct||open&&askOK&&decisionOK)throw e;}).finally(()=>{completed=true;});
  const reaches=direct||service&&agent;
  const willAnswer=reaches&&open&&askOK&&!(timing==="early"&&signal)&&policy!=="never";
  if(willAnswer){
    await entered.promise;
    if(kind==="return"){
      // The audit question is visible while the answer is genuinely pending.
      assert.equal(completed,false);
      assert.deepEqual(rows.map(x=>x.tag),["approval/asked"]);
      proof.observe('view (decide '+signal+' false '+L(policy)+' [])',"<pending>");
      if(timing==="abortFirst"){
        ctl.abort();
        await op;
        assert.equal(svcReply,"cancelled");
      }
      release.resolve(raw);
    }
  }
  await op;
  await drain();
  if(timing==="between"){
    assert.ok(between);
    assert.deepEqual(events.map(([k])=>k),["answer","abort","deliver"]);
  }
  const settled="(decide "+signal+" "+early+" "+L(policy)+" "+eventsTerm(events)+")";
  const published="(publish [] [] ⟨\"uuid\",\"probe\",some \"call\",none⟩ .null .null "+open+" "+askOK+" "+decisionOK+" "+settled+")";
  if(reaches){
    proof.observe("view "+published+".2",svcReply??"<pending>");
    const actual=rows.map(({tag,data})=>[tag,data.id,data.outcome??data.toolName]);
    proof.observe("("+published+'.1.map (fun row => #[HarnessSecurity.Fork.kind row,HarnessSecurity.Fork.txt (HarnessSecurity.Fork.data row) "id", '+
      'if HarnessSecurity.Fork.kind row == "approval/asked" then HarnessSecurity.Fork.txt (HarnessSecurity.Fork.data row) "toolName" else HarnessSecurity.Fork.txt (HarnessSecurity.Fork.data row) "outcome"])).toArray',actual);
  }else assert.deepEqual(rows,[]);
  if(!direct){
    const r=reaches?published+".2":"none";
    proof.observe("dispatch "+service+" "+agent+" "+r+" "+guard+" "+seen.caller+" "+seen.late,dispatched);
    if(resolution){
      const args=[service,agent,L(svcReply??"")].join(" ");
      proof.observe("arKind "+args,resolution.decision.kind);
      proof.observe("arCancelled "+args,resolution.approvalCancelled);
      proof.observe("arCode "+args,resolution.decision.info?.code??"");
      if(resolution.decision.kind==="deny"){
        assert.equal(prepared.kind,"post-result");
        proof.observe("arDeniedCode "+seen.caller+" (arCancelled "+args+") (arCode "+args+")",prepared.result.error.info.code);
      }
    }
  }
  cases++;
}
async function main(){
  for(const raw of ["allowed-once","rejected","cancelled","unavailable","unrecognized"])
    for(const timing of ["normal","abortFirst","between","after"])await exercise({raw,timing});
  for(const cfg of [{policy:"never"},{timing:"early"},{policy:"never",timing:"early"},{service:false},{agent:false},
    {guard:true},{open:false},{askOK:false},{decisionOK:false},{kind:"syncThrow"},{kind:"reject"},{kind:"fallback"}])await exercise(cfg);
  for(const raw of ["allowed-once","rejected","other"])await exercise({direct:true,signal:false,raw});
  for(const kind of ["syncThrow","fallback","reject"])await exercise({direct:true,signal:false,kind});
  console.log("DSH approval callback chronology:",cases,"cases,",proof.write(),"source observations");
}
// Node can exit while awaiting a promise if no event-loop work remains.
function unfinished() {
  console.error("Approval comparison stopped before every scenario settled.");
  process.exitCode = 1;
}
process.once("beforeExit", unfinished);
main().catch(error => {
  console.error(error);
  process.exitCode = 1;
}).finally(() => process.off("beforeExit", unfinished));
