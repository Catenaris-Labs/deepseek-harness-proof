// Translate the two wrapper functions over representable strings. Also check
// the actual operand of the PTY write after the awaited foreground inspection.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const {file,methods,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
const q = JSON.stringify;
function pinned(p) {
  const bytes=fs.readFileSync(path.join(dsh,"packages",p));
  assert.equal(createHash("sha256").update(bytes).digest("hex"),require("./sources.json")["dsh:packages/"+p]);
  return file(p);
}
function lower(expr) {
  if(ts.isStringLiteral(expr)) return q(expr.text);
  if(ts.isIdentifier(expr) && ["value","body","command"].includes(expr.text)) return expr.text;
  if(ts.isPropertyAccessExpression(expr) && expr.expression.getText()==="marker") {
    return {start:"startMark",end:"endMark"}[expr.name.text] ?? assert.fail("unknown marker field");
  }
  if(ts.isTemplateExpression(expr)) return "("+[q(expr.head.text),...expr.templateSpans.flatMap(
    span=>[lower(span.expression),q(span.literal.text)])].join(" ++ ")+")";
  if(ts.isCallExpression(expr)) {
    if(expr.expression.name?.text==="replaceAll") {
      const [old,next]=expr.arguments;
      assert.ok(ts.isStringLiteral(old) && old.text.length===1 && ts.isStringLiteral(next));
      assert.doesNotMatch(next.text,/\$[&$`']/);
      return "("+lower(expr.expression.expression)+").replace "+q(old.text)+" "+q(next.text);
    }
    assert.ok(["quoteForBash","quoteForPwsh"].includes(expr.expression.getText()));
    return "("+expr.expression.getText()+" ("+lower(expr.arguments[0])+"))";
  }
  throw Error("unsupported string expression "+expr.getText());
}
const batch = decl(pinned("core/tools/src/batch.ts"),"executeToolBatch");
only(batch,n=>ts.isBindingElement(n) && n.name.getText()==="agent" &&
  n.parent.parent.initializer?.getText()==="input");
only(batch,n=>ts.isSpreadAssignment(n)&&n.expression.getText()==="agent === undefined ? {} : { agent }");
const pipeline = pinned("core/tools/src/pipeline.ts");
only(pipeline,n=>ts.isCallExpression(n)&&n.expression.getText()==="tool.execute"&&
  n.arguments.map(a=>a.getText()).join(",")==="exec.arguments,exec");
const gen=["namespace HarnessSecurity.PersistentInputSource"];
const wrappers={};
for(const [name,suffix] of [["bash","Bash"],["pwsh","Pwsh"]]) {
  const t=pinned("shell/tool-"+name+"-persistent/src/index.ts");
  for(const functionName of ["quoteFor"+suffix,"wrapCommand"]) {
    const fn=decl(t,functionName);
    const wrap=functionName==="wrapCommand";
    gen.push("def "+(wrap?"wrap"+suffix:functionName)+(wrap?" (command startMark endMark : String)":" (value : String)")+" : String :=");
    for(const stmt of fn.body.statements) {
      if(ts.isReturnStatement(stmt)) gen.push("  "+lower(stmt.expression));
      else {
        const entry=stmt.declarationList.declarations[0];
        assert.equal(entry.name.text,"body");
        gen.push("  let body := "+lower(entry.initializer));
      }
    }
  }
  const registered=only(t,n=>ts.isMethodDeclaration(n) && n.name.getText()==="execute");
  only(registered,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="owner"&&n.initializer?.getText()==="exec.agent");
  only(registered,n=>ts.isCallExpression(n)&&n.expression.getText()==="executeCommand"&&
    n.arguments.map(a=>a.getText()).join(",")==="ctx,shells,owner,args.command,config,exec.signal");
  const execute=decl(t,"executeCommand");
  const send=only(execute,n=>ts.isCallExpression(n)&&n.expression.getText()==="ctx.terminals.startSend");
  assert.deepEqual(send.arguments.slice(0,2).map(n=>n.getText()),["owner","id"]);
  const props=Object.fromEntries(send.arguments[2].properties.map(p=>[p.name.text,p.initializer.getText()]));
  assert.deepEqual(props,{text:"first ? wrapped : ''",submit:"first",signal:"commandDeadline.signal"});
  only(execute,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="wrapped"&&n.initializer.getText()==="wrapCommand(command, marker)");
  wrappers[name]=load(declarations(t,["quoteFor"+suffix,"wrapCommand"]),"wrapCommand");
}
const local=pinned("terminal/terminal-bash/src/session.ts");
const method=name=>only(local,n=>ts.isMethodDeclaration(n)&&n.name.getText()===name);
const begin=method("beginSend");
const write=only(begin,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.terminal.write");
assert.equal(write.arguments[0].getText(),"input");
const declInput=only(begin,n=>ts.isVariableDeclaration(n)&&n.name.getText()==="input");
const template=declInput.initializer;
assert.equal(template.head.text,"");
assert.deepEqual(template.templateSpans.map(s=>s.literal.text),["",""]);
assert.equal(template.templateSpans[0].expression.getText(),"request.text");
const e=template.templateSpans[1].expression;
assert.equal(e.condition.getText(),"request.submit");
gen.push("def input (text : String) (submit : Bool) := text ++ (if submit then "+lower(e.whenTrue)+" else "+lower(e.whenFalse)+")");
fs.writeFileSync(path.join(out,"PersistentInputSource.lean"),gen.concat("end HarnessSecurity.PersistentInputSource","").join("\n"));

async function compare() {
  const Begin=methods(local,["beginSend"]);
  const rows=["import PersistentInput","open HarnessSecurity.PersistentInput"];
  for(const win of [false,true]) for(const first of [false,true]) for(const mode of ["ready","changed","closing","interrupt","cancel","inspectionError"]) {
    const cmd="fixture '雪'\r\nline",marker={start:"start",end:"finish"};
    const req={text:first?wrappers[win?"pwsh":"bash"](cmd,marker):"",submit:first};
    const op={cancelRequested:mode==="cancel",setInitialForeground(){},settled:false};
    const trace=[],session=Object.assign(new Begin(),{
      terminal:{inspectForeground:async()=>{
          if(mode==="changed") session.active={};
          if(mode==="closing") session.closing=true;
          if(mode==="interrupt") session.interrupting=op;
          if(mode==="inspectionError") throw Error("foreground");
          return {};
        },write:async input=>{trace.push(input);}},
      protocolWorkPending:()=>false, protocolStateChanged:()=>false,
      active:op,closing:false,resetReadinessEvidence(){},failActive(){},poll(){},
    });
    await session.beginSend(op,req);
    assert.equal(trace.length,Number(first && mode==="ready"));
    rows.push("#guard bytes "+win+" "+q(cmd)+' "start" "finish" '+first+
      " ⟨"+[mode!=="inspectionError",mode!=="changed",mode==="closing",mode==="interrupt",mode==="cancel"].join(",")+"⟩ == "+
      (trace.length?"some "+q(trace[0]):"none"));
  }
  fs.writeFileSync(path.join(out,"PersistentInputObservations.lean"),rows.join("\n")+"\n");
  console.log((rows.length-2)+" stock persistent shell provider-write observations");
}
compare().catch(error=>{console.error(error);process.exitCode=1;});
