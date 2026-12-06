const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,only,decl,read,loaded,focus,select} = require("./approval-display-source.cjs")(compiler,dsh);
const {oracle} = require("./oracle.cjs");
const defs = ["open ApprovalDisplay","private def decode : Decode := fun s => (Lean.Json.parse s).toOption"];
const check = oracle(out,"ApprovalDisplayObservations","ApprovalDisplay",defs);
const string = JSON.stringify;
const opt = v => v == null ? "none" : "(some "+string(v)+")";
let seq = 0;
function define(type,term) {
  const name = "display"+(++seq);
  defs.push("private def "+name+" : "+type+" := "+term);
  return name;
}
// Execute upstream TSX components with ordinary hook values. The observation
// is the element, callback or JSON data passed to a child, before DOM painting.
function js(code,expr,env={}) {
  const bindings = {Fragment:"fragment",h:(type,props,...children)=>({type,props,children}),...env};
  const compiled = ts.transpileModule(code+"\nconst fixtureResult = ("+expr+");",{fileName:"view.tsx",compilerOptions:{
    jsx:ts.JsxEmit.React,jsxFactory:"h",jsxFragmentFactory:"Fragment",target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.CommonJS
  }});
  return Function("exports",...Object.keys(bindings),compiled.outputText+"\nreturn fixtureResult")({},...Object.values(bindings));
}
const {chat,panel,card,pending,listener,tool,batch,layout,record,table}=loaded;
const source=(tree,names)=>names.map(k=>decl(tree,k).getText()).join("\n");
const cmd=js(source(chat,["commandOf","ApprovalCommand"]),"ApprovalCommand");
const flowEnv={useEffect:fn=>fn(),useState:x=>[x,()=>{}],useRef:current=>({current}),
  Button:"button",StateDot:"dot",ApprovalWarning:"warning",css:{}};
const renderCard=js(source(card,["ApprovalCard","ApprovalFlow"]),"ApprovalCard",flowEnv);
const renderPanel=js(source(panel,["ApprovalPanel"]),"ApprovalPanel");
const cls=only(pending,n=>ts.isClassDeclaration(n)&&n.name?.text==="PendingApproval");
const listen=js("let nextApprovalKey=0;\n"+source(pending,["settlePendingComposer"])+"\n"+
  cls.getText()+"\n"+source(listener,["answerApproval"]),"answerApproval");
const recId=js(source(record,["trajectoryRecordId"]),"trajectoryRecordId");
const t=(key)=>key;
const whole=layout.statements.filter(s=>!ts.isImportDeclaration(s)).map(n=>n.getText()).join("\n");
const derive=js(whole,"deriveTrajectoryLayout",{formatElapsedSeconds:String,COMPACTION_INTERRUPTED_ERROR:"interrupted"});
const flatten=js(source(table,["flattenRecords"]),"flattenRecords");
const payload=js(source(table,["RecordPayload","parseJsonContainer"]),"RecordPayload",
  {JsonTree:"json",css:{},jsonTreeLabels:()=>({})});
const hook=only(table,n=>ts.isCallExpression(n)&&n.expression.getText()==="useEffect"&&
  n.arguments[0]?.getText().includes("const target = flattenRecords(turns).find"));
const open=decl(table,"openRecordSummary").initializer;
const cur=decl(table,"currentRecord").initializer.arguments[0];
const streamMap=decl(table,"streamingCellsByIndex").initializer.arguments[0];
function inspector(id,before,after,stream) {
  let selectedRecordId=null;
  const no=()=>{};
  const openSummary=js("",open.getText(),{allRecords:flatten(before),collapsedTurns:new Set(),
    collapsedTools:new Set(),collapsedAssistants:new Set(),trajectoryRecordId:recId,
    setSelectedRequest:no,setSelectedRecordId:k=>{selectedRecordId=k},activateTab:no});
  js("",hook.arguments[0].getText(),{inspectCallId:id,turns:before,flattenRecords:flatten,
    openRecordSummaryRef:{current:openSummary},pendingScrollRecordId:{},trajectoryRecordId:recId,onInspectApplied:no})();
  const row=js("",select.getText(),{selectedRecordId,allRecords:flatten(after),trajectoryRecordId:recId})();
  if (!row) return undefined;
  const map=js("",streamMap.getText(),{streamingCells:stream})();
  return js("",cur.getText(),{streamingCellsByIndex:map})(row).cell;
}
const shape = c => "⟨"+[string(c.kind),opt(c.callId),opt(c.recordId),
  c.sourceSeq==null?"none":"(some "+c.sourceSeq+")",c.index,opt(c.inputDetail)].join(",")+"⟩";
const list = items => "["+items.join(",")+"]";
const toRows = turns => define("List Cell",list(flatten(turns).map(r=>shape(r.cell))));
const treeNames=["JsonTree","JsonTreeNode","createCopyStore","isExpandableValue","entriesOf","bracketOf",
  "pathId","NodeField","fieldText","primitiveValue"];
const tree=js(source(loaded.tree,treeNames),"JsonTree",{
  useId:()=>"fixture",useRef:current=>({current}),useState:x=>[typeof x==="function"?x():x,()=>{}],
  useEffect:()=>{},clsx:(...v)=>v.join(" "),css:{},JsonCopyAction:"copy"
});
function elements(x) {
  if(Array.isArray(x)) return x.flatMap(elements);
  if(!x || typeof x!=="object") return [];
  return [x,...x.children.flatMap(elements)];
}
function booleanLeaf(data) {
  const root=tree({data,label:"arguments",labels:{}});
  const leaf=elements(root).find(n=>n.props?.field==="replace_all");
  if (!leaf || typeof leaf.props.value!=="boolean") return undefined;
  const row=leaf.type(leaf.props);
  const label=elements(row).find(n=>n.type.name==="NodeField");
  assert.equal(label.type(label.props).children.join(""),"replace_all:");
  return elements(row).flatMap(n=>n.children).find(x=>x==="false" || x==="true");
}
function trajectory(id,initial,next,stream=[]) {
  const b=toRows(initial),a=toRows(next),s=define("List Cell",list(stream.map(shape)));
  const term="(inspect "+string(id)+" "+b+" "+a+" "+s+")";
  const found=inspector(id,initial,next,stream);
  check.observe("("+term+" == "+(found?"some ("+shape(found)+" : Cell)":"none")+")",true);
  if (found?.kind==="tool") {
    const el=payload({record:{cell:found},direction:"input",preview:false,t});
    const value=el.type==="json"?el.props.data.replace_all:undefined;
    const scope=typeof value==="boolean"?"some "+value:"none";
    check.observe("("+term+".bind (explicitScope decode) == "+scope+")",true);
    if (el.type==="json") {
      assert.deepEqual(el.props.data,JSON.parse(found.inputDetail));
      const label=booleanLeaf(el.props.data);
      check.observe("("+term+".bind (explicitScope decode) |>.map toString) == "+opt(label),true);
    }
  }
}
function chatRoots(rows) {
  return define("List Root",list(rows.map(n=>{
    const root=n.data?.root;
    return "⟨"+[n.kind==="tool-call",!!root,root?("kind" in root):false,string(root?.phase??""),
      string(root?.callId??""),string(root?.name??""),string(root?.argsRaw??"")].join(",")+"⟩";
  })));
}
function controls(p,roots,decision) {
  const props=renderPanel({matched:p,t,resolveReason:copy=>copy.en,renderFactorySlot:(k,v)=>v});
  const top=renderCard({...props,t,renderSlot:(key,{callId})=>cmd({callId,useChat:fn=>fn({nodes:new Map(roots.map((r,i)=>[i,r]))})})});
  const result=top.type(top.props);
  const descend=x=>!x||typeof x!=="object"?[]:[x,...x.children.flatMap(descend)];
  const nodes=descend(result),buttons=nodes.filter(x=>x.type==="button");
  assert.equal(buttons.length,2);
  const detail=p.callId===undefined?null:cmd({callId:p.callId,useChat:fn=>fn({nodes:roots})});
  // The slot's rendered command occurs as the command element's child.
  if (detail!==null) assert.ok(nodes.some(x=>x.children.includes(detail)));
  const term="(detail decode "+opt(p.callId)+" "+chatRoots(roots)+")";
  check.observe("("+term+" == "+opt(detail)+")",true);
  if (decision) buttons[decision==="allow"?1:0].props.onClick();
}
function start(name,raw,id) {
  // Build the tool/call log entry and both first-party roots from the actual
  // implementations; the session backend supplies the sequential receipt.
  const start=js("class Settlement {"+decl(batch,"start").getText()+"}","Settlement");
  let event;
  const instance=new start();
  instance.input={log:{turn:1,step:1},agent:{session:{append:(type,data)=>{event={type,data,time:8};return {seq:1}}}}};
  instance.start({id,name,arguments:raw});
  return rootsFromEvent(event);
}
function rootsFromEvent(event) {
  const raw=event.data.arguments;
  const args={PartialArguments:{fromText:x=>({text:x})}};
  const tr=js(source(tool,["rootCall"]),"rootCall",args)({event});
  const cr=js(source(loaded.chatTool,["rootCall"]),"rootCall",args)({event});
  assert.equal(tr.argsRaw,raw);assert.equal(cr.argsRaw,raw);
  return {tr,chat:{kind:"tool-call",data:{root:cr}}};
}
// Exercise the native edit row before the approval listener settles. Labels,
// titles and size estimates are supplied by the fixture. The diff, disclosure,
// button and call-ID closure come from the pinned components.
const {row,fileRow,callTree,diff,rawCall,model} = loaded;
const parsedToolCall = js("const parsedCalls = new WeakMap();\n" + source(rawCall, ["parsedToolCall"]), "parsedToolCall");
const diffCardModel = js(source(diff, ["intendedDiff", "diffCardModel"]), "diffCardModel", {parsedToolCall});
const rowModel = decl(model, "toolRowModel");
const pendingModel = js("function pending(block) { const done = 'kind' in block; return {state:" +
  decl(rowModel, "state").initializer.getText() + ",output:" + decl(rowModel, "output").initializer.getText() +
  ",summary:'',variant:'edit',titleKey:'edit'}; }", "pending");
const label = () => ({});
const ToolRow = js(source(row, ["stateStatus"]), decl(row, "ToolRow").initializer.arguments[0].getText(), {
  useMemo: fn => fn(), useCallback: fn => fn, clsx: () => "", css: {},
  terminalBlockLabels: label, diffBlockLabels: label, readBlockLabels: label,
  searchBlockLabels: label, webBlockLabels: label, terminalExitLabel: () => null,
  diffTotals: () => ({added:0, removed:0}), CHAT_DIFF_MAX_LINES:9,
  DiffBlock:"diff", TextShimmer:"shimmer", DisclosureRow:"disclosure", IconInspectOutlineRegular:"icon"
});
const fileComponent = js(source(fileRow, ["FileMutationRow"]), "FileMutationRow", {
  toolRowModel: (_tool, block) => pendingModel(block), diffCardModel, contentKilobytes: () => null,
  FILE_MUTATION_ICON:"icon", ToolRow
});
const ownerComponent = js("", decl(callTree, "ToolCall").initializer.arguments[0].getText(), {
  useMemo: fn => fn(), css:{}
});
function inspectEditRow(block, expanded, enabled) {
  let requested;
  const selected = ownerComponent({
    callId:block.callId, toolName:block.name, call:{phase:block.phase, block}, renderFallback:() => null,
    useDisclosure:() => ({expanded,toggle:() => {}}),
    inspectCall: enabled ? id => { requested = id; } : undefined,
    renderSlot: (_slot,owner,options) => {
      assert.equal(options.entryKey,"edit");
      return fileComponent({...owner, t, useContextMenu:() => ({getTriggerProps:() => ({})})});
    }
  });
  const file = elements(selected).find(n => n.type === ToolRow);
  const nodes = elements(ToolRow(file.props));
  const inspectButton = nodes.find(n => n.type === "button" && n.children.includes("row.inspect"));
  inspectButton?.props.onClick();
  const term = ["rowFocus",string(block.callId),string(file.props.state),expanded,enabled,
    file.props.output != null,file.props.diff != null].join(" ");
  check.observe("("+term+" == "+opt(requested)+")",true);
  return requested;
}
const batchDefs = ["open BatchEditDisplay", "private def decode : ApprovalDisplay.Decode := fun s => (Lean.Json.parse s).toOption"];
const batchCheck = oracle(out,"BatchEditDisplayObservations","BatchEditDisplay",batchDefs);
const captureExecution = (() => {
  const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const values = file("util/values/src/index.ts"), pipeline = file("core/tools/src/pipeline.ts");
  const names = ["snapshotJsonValue","walkJsonValue","hasIntrinsicConstructor","isIntrinsicObjectPrototype",
    "hasPlainArrayPrototype","hasPlainObjectPrototype","enumerableStringKeys","deepFreeze"];
  const helpers = load(declarations(values,names),"({snapshotJsonValue,deepFreeze})");
  helpers.createExecutionToken = load(declarations(pipeline,["createExecutionToken"]),"createExecutionToken");
  const Pipeline = methods(pipeline,["createExecution"],helpers);
  const p = new Pipeline();
  p.get = () => ({});
  p.source = {};
  p.concludingExecutions = new WeakSet();
  for (const k of ["deferredContexts","contentFinalizers","contentProjectors","cancellationStates"]) p[k] = new WeakMap();
  return input => {
    const result = p.createExecution(input);
    assert.equal(result.kind,"ready");
    return result.exec;
  };
})();
function compareCapture(raw,exec) {
  const fields = [exec.callId,exec.name,raw].map(string).join(",");
  const block = "(⟨"+fields+"⟩ : BatchAdmission.Block)";
  const args = exec.arguments;
  if (args && typeof args === "object") assert.ok(Object.isFrozen(args));
  const parsed = "(decode "+string(JSON.stringify(args))+")";
  batchCheck.observe("(some (planned decode "+block+").args == "+parsed+")",true);
  const cap = "(capture decode "+block+' "owner" "signal" 1)';
  if (args && typeof args.file_path === "string" && typeof args.old_string === "string" &&
      typeof args.new_string === "string" && (args.replace_all === undefined || typeof args.replace_all === "boolean") &&
      (args.sandbox_permissions === undefined || typeof args.sandbox_permissions === "string") &&
      (args.justification === undefined || typeof args.justification === "string")) {
    for (const [field,value] of [["path",args.file_path],["oldText",args.old_string],["newText",args.new_string]]) {
      batchCheck.observe("("+cap+".map (fun c => c.args."+field+") == "+opt(value)+")",true);
    }
    const all = args.replace_all === undefined ? "none" : "(some "+args.replace_all+")";
    batchCheck.observe("("+cap+".map (fun c => c.args.all) == some "+all+")",true);
    for (const [field,value] of [["desired",args.sandbox_permissions],["why",args.justification]]) {
      batchCheck.observe("("+cap+".map (fun c => c.args."+field+") == some "+opt(value)+")",true);
    }
  } else batchCheck.observe(cap+".isSome",false);
}
// Compare the actual detached object after caller-owned fields are changed
// with a completed walk of the same scalar properties in host key order.
function checkDetached(input, captured) {
  const original = input.arguments;
  if (!original || typeof original !== "object" || Array.isArray(original)) return;
  const entries = Object.entries(original);
  if (entries.some(([,v]) => !["boolean","string"].includes(typeof v))) return;
  const initial = "["+entries.map(([k,v]) => "("+string(k)+","+string(string(v))+")").join(",")+"]";
  original.replace_all = "after snapshot";
  original.file_path = "after snapshot";
  const term = "(SnapshotIsolation.walk (SnapshotIsolation.start 1 (fun _ => ⟨\"object\",fun _ => none,[]⟩)) "+
    "(.openNode \"\" 0 false :: fieldEvents "+initial+" ++ [.close]))";
  for (const k of new Set([...entries.map(([k]) => k),"replace_all","file_path","justification"])) {
    const observed = Object.hasOwn(captured.arguments,k)
      ? "(some (.atom "+string(string(captured.arguments[k]))+"))" : "none";
    batchCheck.observe("("+term+".bind (fun s => SnapshotIsolation.follow s.heap s.root ["+
      string(k)+"]) == "+observed+")",true);
  }
}
async function batchFieldCases() {
  const {execute} = require("./waterfall-fixture.cjs")(compiler,dsh);
  const base = {file_path:"sample.txt",old_string:"old",new_string:"新"};
  const raws = ["","{","null","[]",'"text"',JSON.stringify(base),JSON.stringify({...base,replace_all:false}),
    JSON.stringify({...base,replace_all:true,sandbox_permissions:"workspace-write",justification:"review"}),
    JSON.stringify({...base,replace_all:"false"}),JSON.stringify({...base,justification:null}),
    '{"new_string":"z","file_path":"f","replace_all":false,"old_string":"x","replace_all":true}'];
  const calls = raws.map(raw => ({id:"same",name:"edit",arguments:raw}));
  const events = [];
  const agent = {session:{append(type,data){const e={type,data,time:1,seq:events.length+1};events.push(e);return e;}}};
  let next = 0;
  await execute({calls,agent,log:{turn:1,step:1},signal:new AbortController().signal},{
    executionMode:() => ({kind:"exclusive"}),
    async prepare(input) {
      const frozen = captureExecution(input);
      const raw = raws[next++];
      compareCapture(raw,frozen);
      checkDetached(input,frozen);
      const event = events.at(-1);
      assert.equal(event.type,"tool/call");
      const {tr} = rootsFromEvent(event);
      const rows = flatten(derive({nodes:[],partial:null,runningCalls:[tr]},t));
      assert.equal(rows.length,1);
      const cell = rows[0].cell;
      const block = "(⟨"+[string(tr.callId),string(tr.name),string(raw)].join(",")+"⟩ : BatchAdmission.Block)";
      batchCheck.observe("(runningCell true [] "+block+" "+cell.index+" == some ("+shape(cell)+" : ApprovalDisplay.Cell))",true);
      return {kind:"dispatch",exec:frozen};
    },
    async dispatch(){return {result:{content:[]}};},complete:async (_e,slot)=>slot.result
  },()=>1);
  assert.equal(next,calls.length);
}
// Run the admission/record/dispatch section of Agent.step with its real
// duplicate check. The fixture supplies the already-finished provider message,
// in-memory session and the tool service entry.
const agentBatch = (() => {
  const start = decl(loaded.agent,"toolCalls").parent.parent;
  const statements = start.parent.statements;
  const begin = statements.indexOf(start);
  const attempt = statements.slice(begin).find(ts.isTryStatement);
  assert.ok(begin >= 0 && attempt);
  const call = decl(attempt.tryBlock,"result").initializer;
  const code = statements.slice(begin,statements.indexOf(attempt)).map(x => x.getText()).join("\n");
  const duplicate = js(source(read("core/tools/src/executor.ts"),
    ["duplicateToolCallError"]),"duplicateToolCallError",{LlmError:Error});
  return js("", "async function(message,live,turn,step,finish,signal,decision) {"+code+
    "\nreturn "+call.getText()+";}", {duplicateToolCallError:duplicate});
})();
const toBlocks = js(source(loaded.projection,["toAssistantBlock","toAssistantBlocks"]),"toAssistantBlocks");
const finalAssistant = js(source(loaded.assistant,["finalNode"]),"finalNode",{toAssistantBlocks:toBlocks});
function finishStep(content,agent,execute,signal,kind="stop") {
  const message = {id:"response",source:{provider:"local",model:"local"},content};
  const host = Object.assign(agent,{loopCtx:{agentLoop:{config:{maxParallelToolCalls:{get:()=>1}}},tools:{execute}}});
  return agentBatch.call(host,message,{settle:(_tag,append)=>append(),stream:[]},1,1,{kind},signal,{});
}
function contentTerm(content) {
  const blocks = content.map(b =>
    "⟨"+string(b.type)+",⟨"+[b.id??"",b.name??"",b.arguments??""].map(string).join(",")+"⟩⟩");
  return "(["+blocks.join(",")+"] : List Content)";
}
function messageRows(event,running) {
  const node = finalAssistant({final:{event},turn:1,step:1,started:true,startTime:0},{});
  const turns = derive({nodes:[node],partial:null,runningCalls:running},t);
  const rows = flatten(turns).map(row => row.cell).filter(cell => cell.kind === "tool");
  const term = contentTerm(event.data.message.content);
  for (const [rank,cell] of rows.entries()) {
    batchCheck.observe("(assistantCell "+term+" "+rank+" "+cell.index+" == some ("+shape(cell)+" : ApprovalDisplay.Cell))",true);
  }
  batchCheck.observe("(assistantInputs "+term+").length",rows.length);
  return turns;
}
async function compareAgentSteps() {
  const call = (id,raw) => ({type:"tool-call",name:"edit",id,arguments:raw});
  const text = {type:"text",text:"review"}, think = {type:"reasoning",text:"wait"};
  const one = call("one",'{"replace_all":true}'), two = call("two",'{"replace_all":false}');
  for (const [content,kind] of [[[think,one,text,two],"stop"],[[text],"stop"],[[one],"max-tokens"],[[one,one],"stop"]]) {
    const logs=[],batches=[];
    const agent = {session:{append(type,data){const event={type,data,time:1,seq:logs.length+1};logs.push(event);return event;}}};
    const step = finishStep(content,agent,batch=>{batches.push(batch.calls);},new AbortController().signal,kind);
    const decision = "(disposition "+contentTerm(content)+" "+string(kind)+")";
    const recordDecision = () => {
      batchCheck.observe(decision+".1",logs.some(e => e.type === "assistant/message"));
      batchCheck.observe(decision+".2.isSome",batches.length !== 0);
    };
    if (content[0] === one && content[1] === one) {
      await assert.rejects(step,/Duplicate tool call ID/);
      assert.deepEqual(logs.map(e=>e.type),["assistant/attempt"]); assert.equal(batches.length,0);
      recordDecision();
      continue;
    }
    await step;
    recordDecision();
    const running = content.filter(b=>b.type==="tool-call").map(b => start(b.name,'{"from":"running"}',b.id).tr);
    const turns = messageRows(logs[0],running);
    const cells = flatten(turns).map(r=>r.cell).filter(c=>c.kind==="tool");
    assert.deepEqual(cells.map(c=>c.inputDetail),content.filter(b=>b.type==="tool-call").map(b=>b.arguments));
    assert.deepEqual(batches.flat().map(b=>b.id),kind==="max-tokens"?[]:cells.map(c=>c.callId));
  }
}
async function throughBatch(flag) {
  const {execute}=require("./waterfall-fixture.cjs")(compiler,dsh);
  const disk=await require("./approved-edit-disk.cjs")(compiler,dsh,out,"success");
  try {
    let opened=false, decision, published=false;
    const events=[];
    const agent={session:{append:(type,data)=>{
      const e={type,data,seq:events.length+1,time:1};
      events.push(e);return e;
    }}};
    const args={...disk.args(1),replace_all:flag};
    const raw=JSON.stringify(args);
    const signal=new AbortController().signal;
    const content = [{type:"text",text:"review"},{type:"tool-call",id:"local",name:"edit",arguments:raw}];
    await finishStep(content,agent,batch => execute(batch,{
      executionMode:()=>({kind:"exclusive"}),
      async prepare(input) {
        const exec=captureExecution(input);
        compareCapture(raw,exec);
        assert.deepEqual(exec.arguments,args);
        assert.deepEqual(events.map(e=>e.type),["assistant/message","tool/call"]);
        const {tr,chat}=rootsFromEvent(events[1]);
        decision=await listen({sessions:{scopeOf:()=>"session"}},{},{toolName:"edit",callId:"local"},async()=>"delegated",p=>{
          const turns=messageRows(events[0],[tr]);
          const requested=inspectEditRow(chat.data.root,true,true);
          assert.equal(requested,"local");
          const selected=inspector(requested,turns,turns,[]);
          const rendered=payload({record:{cell:selected},direction:"input",t});
          assert.equal(booleanLeaf(rendered.props.data),String(flag));
          trajectory("local",turns,turns);
          opened=true;
          controls(p,[chat],"allow");
          return ()=>{};
        });
        assert.equal(decision,"allowed-once");
        return {kind:"dispatch",exec};
      },
      async dispatch(exec){
        assert.ok(opened);
        try{await disk.execute(1,exec.arguments,exec);published=true;}
        catch(e){assert.equal(e.code,"FS_AMBIGUOUS_EDIT");}
        return {result:{content:[],isError:!published}};
      },
      complete:async(_e,slot)=>slot.result
    },()=>1),signal);
    const parsed=define("String",string(raw));
    check.observe("argumentScope decode "+parsed+" == some (some "+flag+")",true);
    const matcher='(FileMutation.edited ⟨"x","Y",'+flag+'⟩ "x x")';
    check.observe(matcher+".isSome",published);
    assert.equal(events.at(-1).type,"tool/result");
    const bytes=(await disk.contents()).find(([p])=>p.endsWith(disk.files[1]))[1];
    check.observe('('+matcher+'.getD "x x")',bytes);
  } finally {await disk.dispose();}
}
async function run() {
  const edit=flag=>JSON.stringify({file_path:"file",old_string:"x",new_string:"y",replace_all:flag});
  const a=start("edit",edit(false),"local"),b=start("edit",edit(true),"local");
  for (const block of [a.chat.data.root,{...a.chat.data.root,phase:"preparing"},
    {...a.chat.data.root,argsRaw:"{}"},{...a.chat.data.root,parentCallId:"parent"}]) {
    for (const expanded of [false,true]) {
      for (const enabled of [false,true]) inspectEditRow(block,expanded,enabled);
    }
  }
  const layoutOf=calls=>derive({nodes:[],partial:null,runningCalls:calls},t);
  const A=layoutOf([a.tr]), B=layoutOf([b.tr]);
  const cell=flatten(A)[0].cell;
  assert.equal(cell.inputDetail,edit(false));
  trajectory("local",A,A);
  trajectory("local",A,B);
  trajectory("absent",A,A);
  trajectory("local",A,[]);
  trajectory("local",A,B,[{...cell,inputDetail:edit(true)},{...cell,inputDetail:edit(false)}]);
  trajectory("local",A,[...A,...B]);
  trajectory("local",A,[...B,...A]);
  const choices=["allow","reject","abort","delegate"];
  const env={sessions:{scopeOf:()=>"session"}};
  const none={kind:"assistant-step",data:{}};
  const sh=start("bash",'{"command":"status"}',"unique").chat;
  const prep={kind:"tool-call",data:{root:{...sh.data.root,phase:"preparing"}}};
  const done={kind:"tool-call",data:{root:{...sh.data.root,kind:"tool-result"}}};
  const terminal=start("terminal_send",'{"text":"hello","command":"ignored"}',"unique").chat;
  const empty=start("bash",'{"command":""}',"unique").chat;
  const bad=start("bash",'{',"unique").chat;
  const cases=[["local",[a.chat]],["local",[b.chat]],["unique",[none,prep,done,terminal]],
    ["unique",[empty,sh]],["unique",[bad,terminal]],["unique",[sh,terminal]],[undefined,[sh]],["other",[]]];
  for(const [i,[id,roots]] of cases.entries()){
    const instances=[],answers=[];
    for(let j=0;j<2;j++){
      const req={callId:id,toolName:"edit",reason:"public reason"};
      answers.push(listen(env,{},req,async()=>"delegate",p=>{instances.push(p);return ()=>{}})
        .catch(()=>"abort"));
    }
    const actions=[];
    for(const [owner,kind] of [[1,choices[i%4]],[0,choices[(i+1)%4]],[1,"allow"],[0,"reject"]]){
      const p=instances[owner];
      if(kind==="abort")p.abort(Error("cancelled"));
      else if(kind==="delegate")p.delegate();
      else controls(p,roots,kind);
      actions.push("("+owner+",."+kind+")");
    }
    const plan=define("List Action",list(actions));
    for(const [owner,value] of (await Promise.all(answers)).entries()){
      const label={"allowed-once":"allow",rejected:"reject",abort:"abort",delegate:"delegate"}[value];
      assert.ok(label);
      check.observe("("+plan+".foldl (settle "+owner+") none == some ."+label+")",true);
    }
  }
  await compareAgentSteps();
  await batchFieldCases();
  await throughBatch(false); await throughBatch(true);
  console.log("Batch execution and trajectory field observations:",batchCheck.write());
  console.log("Approval card and trajectory observations:",check.write());
}
run().catch(e=>{console.error(e);process.exitCode=1});
