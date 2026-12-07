// Compare actual job_kill and LocalJobs methods at the callback boundary.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const {createHash} = require("node:crypto");
const [compiler, root, out] = process.argv.slice(2);
const {ts, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file, load, methods, declarations} = require("./source-fixture.cjs")(compiler, root);
const {Slot} = require("./native-approval-fixture.cjs")(compiler, root);
const pins = require("./sources.json");
function pinned(rel) {
  const bytes = fs.readFileSync(path.join(root,"packages",rel));
  assert.equal(createHash("sha256").update(bytes).digest("hex"), pins["dsh:packages/" + rel], rel);
  return file(rel);
}
const local = pinned("jobs/jobs-local/src/index.ts");
const tools = pinned("jobs/tool-jobs/src/index.ts");
const compact = n => n.getText().replace(/\s+/g, "");
const method = name => only(local,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name&&n.body);
assert.deepEqual(method("expect").body.statements.map(compact).map(x=>x.split("thrownewJobError")[0]),
  ["constjob=this.store.get(id)","if(job===undefined)","this.assertAccess(job,caller)","returnjob"]);
const check = method("assertAccess").body.statements;
assert.equal(check.length, 1);
assert.equal(compact(check[0].expression), "job.owner!==undefined&&job.owner.id!==caller");
assert.equal(compact(method("kill").body), "{returnthis.killJob(this.expect(id,caller),reason)}");
assert.equal(compact(method("killJob").body.statements[0]), "if(isTerminal(job.status))return'already-finished'");
assert.equal(compact(method("killJob").body.statements[1]), "job.cancel(reason)");
const terminalTest = decl(local,"isTerminal").body.statements[0].expression;
function statuses(expr) {
  assert.ok(ts.isBinaryExpression(expr));
  if (expr.operatorToken.kind === ts.SyntaxKind.BarBarToken) return [...statuses(expr.left),...statuses(expr.right)];
  assert.equal(expr.operatorToken.kind, ts.SyntaxKind.EqualsEqualsEqualsToken);
  assert.equal(expr.left.getText(), "status");
  assert.ok(ts.isStringLiteral(expr.right));
  return [expr.right.text];
}
const q = JSON.stringify;
fs.writeFileSync(path.join(out,"JobSource.lean"),[
  "namespace HarnessSecurity.JobSource",
  "def terminal (status : String) := [" + statuses(terminalTest).map(x=>q(x)).join(",") + "].contains status",
  "def visible (owner caller : Option String) := !(owner.isSome && owner != caller)",
  "end HarnessSecurity.JobSource",
].join("\n")+"\n");
const definition = only(tools,n=>ts.isObjectLiteralExpression(n)&&n.properties.some(p=>p.name?.getText()==="name"&&p.initializer?.text==="job_kill"));
const execute = definition.properties.find(p=>p.name?.getText()==="execute");
assert.equal(compact(execute.body.statements[0]), "constid=validateJobId(args.job_id)");
assert.equal(compact(execute.body.statements[2]), "constresult=jobs.kill(id,exec.agent?.id,args.reason)");
class JobError extends Error {}
const validateJobId = load(declarations(tools,["validateJobId"]),"validateJobId",{ToolArgsError:JobError,brandString:x=>x});
const isTerminal = load(declarations(local,["isTerminal"]),"isTerminal");
const Jobs = methods(local,["expect","assertAccess","kill","killJob","get"],{isTerminal,JobError});
const opt = (x, render=q) => x === undefined ? "none" : "(some "+render(x)+")";
async function main() {
  const lines = ["import JobAuthority","open HarnessSecurity JobAuthority",
    'private def st : Approval.Stages := ⟨true,false,false,false,false,false,true,false,true⟩',
    'private def ask (reply : String) : Approval.Question := ⟨true,true,"ask",false,false,false,reply⟩'];
  let count = 0;
  for (const owner of [undefined,"A"]) for (const caller of [undefined,"A","B"])
    for (const id of ["","missing","task"]) for (const status of ["running","stopping","completed","failed","killed"])
      for (const gate of ["allow","deny"]) {
        const observations = [];
        const reason = count++ % 2 ? "requested" : undefined;
        const row = {owner:owner === undefined ? undefined : {id:owner},status,cancel:why=>observations.push(why)};
        const jobs = Object.assign(new Jobs(), {store:new Map([["task",row]]),view:j=>j,emit:()=>{}});
        const body = load("const t={"+execute.getText()+"}","t",{ctx:{jobs},validateJobId,publicJob:j=>j,killedByModel:new Set()});
        const signal = new AbortController().signal;
        const frame = {name:"job_kill",arguments:{job_id:id,reason},agent:caller===undefined?undefined:{id:caller},signal,callId:"slot"};
        const host = Object.assign(new Slot(), {createExecution:()=>({kind:"ready",exec:frame}),
          deferredContexts:new WeakMap([[frame,[]]]),cancellationStates:new WeakMap([[frame,{callerSignal:signal,bodyInvoked:false}]]),
          materializeFinalResult:x=>x,createSuccessResult:(_e,_t,x)=>x,normalizeDispatchResult:(_e,x)=>x,
          resolveExecution:()=>body,tools:{checkGuards:()=>undefined},ctx:{waterfall:(_c,event,_frame,next)=>event==="tools/pre-execute"?{kind:gate}:next()}});
        const prep = await host.prepare(frame);
        if (prep.kind==="dispatch") await host.dispatch(prep.exec);
        assert.ok(observations.length<=1);
        const table = '(fun key => if key = "task" then some ⟨'+opt(owner)+',17,'+q(status)+'⟩ else none)';
        const req = observations.length ? '(some ⟨"task",17,'+opt(observations[0])+'⟩)' : 'none';
        lines.push('#guard dispatch '+q(gate)+' (ask "allowed-once") st true '+table+' ⟨'+[opt(caller),q(id),opt(reason)].join(",")+'⟩ == '+req);
      }
  fs.writeFileSync(path.join(out,"JobAuthorityObservations.lean"),lines.join("\n")+"\n");
  console.log("Job cancellation callback comparisons:",count);
}
main().catch(e=>{console.error(e);process.exitCode=1;});
