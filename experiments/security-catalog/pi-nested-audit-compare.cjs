// Execute Pi's recorder and runner with deterministic clocks and inert tool
// bodies. Parent result publication below goes through the stock session file.
const assert=require("node:assert/strict");
const fs=require("node:fs");
const path=require("node:path");
const [compiler,pi,out]=process.argv.slice(2);
require("./extract-pi-nested-audit.cjs")(compiler,pi,out);
const {file,load,declarations}=require("./source-fixture.cjs")(compiler,pi);
const {ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
const source=n=>file("coding-agent/src/core/"+n+".ts");
const tree=source("nested-tool-calls");
const q=JSON.stringify;
const list=xs=>"["+xs.join(",")+"]";
const opt=(v,f=String)=>v===undefined?"none":"(some "+f(v)+")";
const rec=xs=>"⟨"+xs.join(",")+"⟩";
const str=s=>q(s).replaceAll("\u2028","\\u2028").replaceAll("\u2029","\\u2029");
const units=s=>Array.from({length:s.length},(_,i)=>s.charCodeAt(i));
function text(s) {
  const m=/(.)\1{30,}/u.exec(s);
  if(!m)return str(s);
  return "("+str(s.slice(0,m.index))+" ++ String.ofList (List.replicate "+Array.from(m[0]).length+" "+str(m[1])+".toList.head!) ++ "+text(s.slice(m.index+m[0].length))+")";
}
function unitList(xs) {
  if(xs.length>32 && xs.slice(0,-1).every(x=>x===xs[0]))return "(List.replicate "+(xs.length-1)+" "+xs[0]+" ++ ["+xs.at(-1)+"])";
  return list(xs);
}
const input=(id,name,wire)=>rec([str(id),str(name),text(wire)]);
const ending=(failed,msg,ms)=>rec([failed,unitList(units(msg)),ms]);
function formatRow(row) {
  const a=Object.hasOwn(row,"arguments")?"(.saved "+text(JSON.stringify(row.arguments))+")":"(.omitted "+row.argumentsBytes+")";
  return rec([rec([str(row.id),str(row.name),str(row.status)]),a,opt(row.error,s=>unitList(units(s))),opt(row.durationMs)]);
}
function summary(s){return opt(s,v=>rec([list(v.calls.map(formatRow)),String(v.complete)]));}
const lean=["import PiNestedReceipt","set_option maxRecDepth 4096","open HarnessSecurity HarnessSecurity.PiNestedAudit"];
let serial=0,checks=0;
const fresh=p=>p+(serial++);
function def(p,type,term){const n=fresh(p);lean.push("private def "+n+" : "+type+" := "+term);return n;}
function guard(expr,expected){lean.push("#guard ("+expr+") == "+expected);checks++;}
function runtime(clock) {
  const body=tree.statements.filter(n=>!ts.isImportDeclaration(n)).map(n=>n.getText()).join("\n");
  return load(body,"({NestedCallRecorder,NestedToolCallRunner})",{performance:{now:()=>clock.t},TextEncoder,
    combineUsage:load(declarations(source("usage-totals"),["combineUsage"]),"combineUsage")});
}
function recordCase(inputs,order) {
  const clock={t:100}, {NestedCallRecorder}=runtime(clock), actual=new NestedCallRecorder();
  let events="([] : List Event)";
  const records=inputs.map(([id,name,args])=>{
    const wire=JSON.stringify(args??{});
    const handle=actual.start({id,name,arguments:args});const at=clock.t++;
    // JSON.parse at admission detaches saved inputs from later tool mutations.
    if(args && typeof args==="object" && Object.hasOwn(args,"mutable"))args.mutable="changed";
    events=def("events","List Event","(.start "+input(id,name,wire)+") :: "+events);
    return {handle,at};
  });
  function sample(){
    // One expression for the history keeps long count-boundary fixtures small.
    guard("snapshot (history "+events+")",summary(actual.snapshot()));
    guard("(history "+events+").used",String(actual.argumentBytes));
  }
  sample();
  for (const [i,failed,err] of order) {
    clock.t+=2;
    actual.finish(records[i].handle,failed,err);
    events=def("events","List Event","(.finish "+i+" "+ending(failed,err,clock.t-records[i].at)+") :: "+events);
  }
  if(order.length)sample();
}

async function receiptCases() {
  const clock={t:20};
  const {NestedToolCallRunner}=runtime(clock);
  const session=source("agent-session");
  const handler=only(session,n=>ts.isPropertyDeclaration(n)&&n.name.getText()==="_handleAgentEvent");
  const Handler=load("class Session {"+[handler.getText(),decl(session,"_emitExtensionEvent").getText(),
    decl(session,"_emit").getText()].join("\n")+"}","Session");
  const manager=source("session-manager");
  const ManagerNode=only(manager,n=>ts.isClassDeclaration(n)&&n.name?.text==="SessionManager");
  const stamp="2026-01-01T00:00:00.000Z";
  class ClockDate extends Date {constructor(){super(stamp);}}
  const folder=fs.mkdtempSync(path.join(out,"nested-session-"));
  try {
    const Manager=load(ManagerNode.getText(),"SessionManager",{
      Date:ClockDate,createSessionId:()=>"nested-session",CURRENT_SESSION_VERSION:3,resolvePath:path.resolve,
      getDefaultSessionDirPath:()=>folder,join:path.join,dirname:path.dirname,generateId:index=>"e"+index.size,
      mkdirSync:fs.mkdirSync,openSync:fs.openSync,closeSync:fs.closeSync,writeFileSync:fs.writeFileSync,appendFileSync:fs.appendFileSync,
    });
    const launch=load(declarations(file("coding-agent/src/main.ts"),["createSessionManager"]),"createSessionManager",{SessionManager:Manager});
    const sm=await launch({},folder,undefined,{});
    let state="({} : PiNestedReceipt.Runner)";
    const handles=new Map(), pending=new Map();
    let runner;
    function mutate(term){state=def("session","PiNestedReceipt.Runner",term);}
    const run=(parent,name,args)=>runner.execute(parent,name,args);
    runner=new NestedToolCallRunner({
      getTools:()=>[],isSequential:()=>false,
      emit:async e=>{
        if(e.type==="tool_execution_start"){
          const step=def("start","PiNestedReceipt.Runner × PiNestedReceipt.Handle",
            "PiNestedReceipt.beginCall "+state+" "+str(e.parentToolCallId)+" "+str(e.toolName)+" "+text(JSON.stringify(e.args)));
          handles.set(e.toolCallId,{term:step+".2",at:clock.t});state=step+".1";
          guard(step+".2.id",str(e.toolCallId));
          guard(step+".2.parent",str(e.parentToolCallId));
        }else if(e.type==="tool_execution_end"){
          const info=handles.get(e.toolCallId),err=e.result.content.filter(x=>x.type==="text").map(x=>x.text).join("\n");
          mutate("PiNestedReceipt.finish (PiNestedReceipt.leave "+state+" "+info.term+") "+info.term+" "+ending(e.isError,err,clock.t-info.at));
        }
      },
      runToolCall:async (call,parent)=>{
        const h=handles.get(call.id).term;mutate("PiNestedReceipt.enter "+state+" "+h);
        if(call.name==="branch"){clock.t++;await run(call.id,"leaf",{depth:2});}
        if(call.name==="hold")await new Promise(resolve=>pending.set(parent,resolve));
        if(call.name==="throw"){throw new Error("fixture interruption");}
        clock.t++;
        return {toolCall:call,isError:call.name==="error",result:{content:[{type:"text",text:call.name==="error"?"bounded error":"done"}],details:{}}};
      }
    });
    const app=Object.assign(new Handler(),{_nestedToolCalls:runner,sessionManager:sm,_eventListeners:[],
      _entryIdsByMessage:new Map(),_extensionRunner:{emit:async()=>{},emitMessageEnd:async()=>undefined},_retryAttempt:0});
    const send=(kind,message)=>app._handleAgentEvent({type:kind,message});
    await send("message_end",{role:"assistant",content:[],stopReason:"toolUse"});
    async function write(parent,note,beforeEnd=async()=>{}) {
      const message={role:"toolResult",toolCallId:parent,toolName:"fixture",timestamp:12,content:[{type:"text",text:note}],isError:false};
      const before=JSON.stringify(message);
      const observation=def("take","PiNestedReceipt.Runner × Option Summary",
        "PiNestedReceipt.event "+state+' "message_start" "toolResult" '+str(parent));
      state=observation+".1";
      await send("message_start",message);
      guard(observation+".2",summary(message.nestedCalls));
      await beforeEnd();
      await send("message_end",message);
      const rows=fs.readFileSync(sm.getSessionFile(),"utf8").trimEnd().split("\n").map(line=>JSON.parse(line));
      const row=rows.at(-1);assert.deepEqual(row.message,message);
      const json=s=>"(Lean.Json.parse "+str(s)+").toOption.get!";
      const observed="PiFilePlan.messageEntry "+str(row.id)+" "+opt(row.parentId??undefined,str)+" "+str(row.timestamp)+
        " (PiNestedReceipt.enrich (fun xs => Lean.toJson (String.ofList (xs.map Char.ofNat))) "+
        json(before)+" "+observation+".2)";
      guard("("+observed+")",json(JSON.stringify(row)));
    }
    const a=run("P","hold",{slot:1});
    while(!pending.has("P"))await Promise.resolve();
    await run("Q","branch",{slot:2});await run("P","error",{slot:3});
    await write("Q","finished subtree");await write("P","snapshot while a call is active",async()=>{ pending.get("P")();await a; });
    await write("P","second take");await run("P","leaf",{renewed:true});await write("P","fresh root");
    await assert.rejects(run("R","throw",{}),/fixture interruption/);
    mutate("PiNestedReceipt.leave "+state+" "+handles.get("R/1").term);
    await write("R","interrupted nested host");
    await run("Z","leaf",{});runner.clear();mutate("PiNestedReceipt.clear "+state);
    await write("Z","cleared scope");
  } finally {fs.rmSync(folder,{recursive:true,force:true});}
}
async function main(){
  for (const [args, term] of [[null,".null"],[undefined,".undef"],[false,"(.bool false)"],
    [[undefined,"窗🙂"],'(.arr [.undef,.str "窗🙂"])'],
    [{"2":true,"1":null,skip:undefined},'(.obj [("2",.bool true),("1",.null),("skip",.undef)])']]) {
    const wire=JSON.stringify(args??{});
    const converted='(fromArgs "id" "tool" '+term+')';
    guard(converted+'.wire',str(wire));
    guard(converted+'.bytes',String(Buffer.byteLength(wire)));
  }
  recordCase([],[]);
  recordCase([["same","one",{mutable:"original"}],["same","two",null],["u","three",{"2":1,"1":"窗",x:"🙂"}]],
    [[1,true,"x".repeat(499)+"🙂"],[0,false,""],[2,false,""]]);
  for(const n of [8189,8190,8191])recordCase([["one","a","x".repeat(n)]],[[0,true,"e".repeat(501)]]);
  for(const tail of [2,3,4])recordCase([...Array.from({length:4},(_,i)=>["b"+i,"a","x".repeat(8189)]),
    ["last","a","x".repeat(tail)],["small","a",{}]],[[4,false,""],[5,false,""]]);
  for(const n of [255,256,257])recordCase(Array.from({length:n},(_,i)=>["c"+i,"call",{}]),[[n-1,true,""],[0,false,""]]);
  await receiptCases();
  fs.writeFileSync(path.join(out,"PiNestedObservations.lean"),lean.join("\n")+"\n");
  console.log("Pi nested recorder, scope and session-file observations:",checks);
}
main().catch(e=>{console.error(e);process.exitCode=1;});
