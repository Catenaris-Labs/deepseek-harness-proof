const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");

module.exports = async function compare({root,managers,lines,loop,env,fixture}) {
  const builtins=["read","bash","powershell","edit","write","grep","find","ls"];
  const extensions=["codemode","tool_search"];
  const names=[...builtins,...extensions,"missing_fixture_tool"];
  const filename=path.join(root,"restore-providers.jsonl");
  const document=[
    {type:"session",version:3,id:"providers",cwd:"/session"},
    {type:"message",id:"tools",parentId:null,message:{role:"system",timestamp:0,content:"",
      toolsAdded:names.map(name=>({name,description:"fixture"})),toolsRemoved:[]}}
  ].map(x=>JSON.stringify(x)).join("\n")+"\n";
  fs.writeFileSync(filename,document);
  const manager=managers.values().next().value.constructor.open(filename,root);
  lines.push("private def providerParts := ["+JSON.stringify(document)+".toList]",
    'private def providerSession : PiStockSession.Session := {sess with definition := fun f =>',
    '  if f == "codemode" then 8 else if f == "tool-search" then 9 else sess.definition f}',
    'private def providerCatalog := PiSearchDefaults.staticCatalog providerSession PiStockSession.builtinConfig',
    'private def providerEntered (xs : List Tool) (r : Route) (n : String) (veto : Bool) :=',
    '  let out := resume providerCatalog.cfg providerSession xs (fun _ => false) PiToolDefaults.requested providerParts',
    '    true true .null (fun _ => "unused") 16 r ⟨n,0,"call"⟩ ⟨false,true,true,false,veto,false⟩',
    '    ⟨fun _ x => some x,fun _ _ => some 1⟩ true host',
    '  (out.bind (·.entry)).map (·.tool.definition)');
  let count=0;
  for(const shadow of [false,true]) {
    const entered=[];
    const regs=extensions.map((n,i)=>fixture(n,8+i,{exposure:"model-only"},entered));
    if(shadow)regs.push(fixture("ls",42,{},entered));
    const {s}=env(builtins.map((n,i)=>fixture(n,i,{},entered)),regs);
    s.sessionManager=manager;
    s._setActiveTools(["read","bash","edit","write"]);
    s._restoreToolsFromTranscript([]);
    for(const nested of [false,true])for(const veto of [false,true])for(const name of names){
      entered.length=0;
      const beforeToolCall=async()=>({block:veto}), signal=new AbortController().signal;
      s._beforeToolCall=beforeToolCall;
      if(nested)await s._executeNestedToolCall("parent",name,{count:1},{signal});
      else await loop.executeToolCalls({tools:s.agent.state.tools},
        {content:[{type:"toolCall",id:"call",name,arguments:{count:1}}]},
        {toolExecution:"parallel",beforeToolCall},signal,async()=>{});
      assert.ok(entered.length<=1);
      if(nested&&extensions.includes(name)||veto||name==="missing_fixture_tool")assert.equal(entered.length,0);
      if(!veto&&builtins.includes(name))assert.equal(entered[0]?.token,name==="ls"&&shadow?42:builtins.indexOf(name));
      const xs=shadow?'(providerCatalog.extensions ++ [⟨"ls",42,1⟩])':"providerCatalog.extensions";
      lines.push("#guard providerEntered "+xs+" "+(nested?".nested":"(.model .parallel)")+" "+
        JSON.stringify(name)+" "+veto+" == "+(entered.length?"some "+entered[0].token:"none"));
      count++;
    }
  }
  console.log(count+" restored dispatch comparisons across stock, shadowed, absent and vetoed calls");
};
