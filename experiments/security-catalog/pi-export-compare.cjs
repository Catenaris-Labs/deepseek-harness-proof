const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler,pi,out] = process.argv.slice(2);
const {file,load,declarations,methods} = require("./source-fixture.cjs")(compiler,pi);
const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
require("./extract-pi-export.cjs")(compiler,pi,out);
const src = rel => file("coding-agent/src/"+rel+".ts");
const manager = src("core/session-manager"), ui = src("modes/interactive/interactive-mode");
const asModule = (tree,expr,env) => load(tree.statements.filter(n=>!ts.isImportDeclaration(n))
  .map(n=>n.getText().replace(/^export\s+/,"")).join("\n"),expr,env);
const Manager = methods(manager,["_buildIndex","getBranch","getHeader","getEntries","getLeafId","getSessionId","getCwd","getSessionFile"],{});
const stamp = "2025-02-03T04:05:06.789Z";
const str = JSON.stringify;
const json = x => "(json "+str(JSON.stringify(x))+")";
const list = xs => "["+xs.join(",")+"]";
const opt = (v,f) => v===undefined||v===null ? "none" : "(some "+f(v)+")";
const templateDir = path.join(pi,"packages/coding-agent/src/core/export-html");
const lines=["import PiExport","open Lean HarnessSecurity.PiExport",
  'private def json (s : String) := (Json.parse s).toOption.getD .null'];
const tmp=fs.mkdtempSync(path.resolve(out,"pi-export-"));
let checks=0;
function guard(t,v){lines.push("#guard ("+t+") == "+v);checks++;}
const header={type:"session",id:"on-disk-id",cwd:"older directory",timestamp:"old",version:3,parentSession:"source"};
const msg=(id,parentId,data)=>({type:"message",id,parentId,timestamp:"t",message:{role:"user",content:data}});
const root=msg("a",null,"public input"), tip=msg("b","a","selected content");
const sibling=msg("other","a","private sibling 1"), updated=msg("other","a","private sibling 2");
const extra={type:"custom",id:"x",parentId:"b",customType:"opaque",data:{access:"fixture-only",nested:[null,3]}};
const tool={name:"read",description:"public tool",parameters:{type:"object"},implementationTag:"private version"};
const state={systemPrompt:"public prompt",tools:[tool]};
const customCall={...tip,message:{role:"assistant",content:[{type:"toolCall",name:"extra",id:"call",arguments:{level:1}}]}};
const customResult={...extra,type:"message",message:{role:"toolResult",toolCallId:"call",toolName:"extra",content:[],isError:false}};
const cases=[
  {rows:[header,root,tip,sibling],leaf:"b",state},{rows:[header,root,tip,updated],leaf:"b",state},
  {rows:[header,root,tip,sibling],leaf:"b",state:{...state,tools:[{...tool,implementationTag:"new version"}]}},
  {rows:[header,root,tip,sibling,extra],leaf:"x",state:{systemPrompt:"",tools:[]}},
  {rows:[header,root,tip,{...tip,message:{role:"user",content:"latest occurrence"}}],leaf:"b"},
  {rows:[header,sibling],leaf:"missing"},{rows:[],leaf:null},{rows:[header,{...header,id:"extra header"},tip],leaf:"b"},
  {rows:[header,root],leaf:"a",inMemory:true},{rows:[header,root],leaf:"a",absent:true},
  {rows:[header,root,{...tip,message:{role:"assistant",content:[{type:"toolCall",name:"read",id:"tool",arguments:{}}]}}],leaf:"b",state},
  {rows:[header,root,tip],leaf:null,state:{tools:[{name:"one",description:"missing schema"}]}},
  {rows:[header,root,customCall,customResult,sibling],leaf:"other",state,custom:true,
    rendered:{call:{callHtml:"fixture call",resultHtmlCollapsed:"fixture result"}}},
];
const parse=methods(ui,["getPathCommandArgument"],{}).prototype.getPathCommandArgument;
async function main(){
  const results=[];
  for(const [i,c] of cases.entries()){
    const sm=Object.assign(new Manager(),{fileEntries:c.rows,byId:new Map(),labelsById:new Map(),labelTimestampsById:new Map(),
      cwd:"/work",sessionId:"live-id",sessionFile:c.inMemory?undefined:path.join(tmp,"input-"+i+".jsonl")});
    sm._buildIndex();sm.leafId=c.leaf;
    if(sm.sessionFile&&!c.absent)fs.writeFileSync(sm.sessionFile,c.rows.map(row=>JSON.stringify(row)).join("\n")+"\n");
    let writes=[];
    const write=(name,content,encoding)=>{const dest=path.join(tmp,"output");fs.writeFileSync(dest,content,encoding);
      writes.push({name,content:fs.readFileSync(dest,"utf8")});};
    const version=load(declarations(manager,["CURRENT_SESSION_VERSION"]),"CURRENT_SESSION_VERSION");
    const exportSessionToJsonl=asModule(src("core/session-export"),"exportSessionToJsonl",{CURRENT_SESSION_VERSION:version,
      Date:class extends Date{constructor(){super(stamp);}},resolvePath:(name,cwd)=>path.resolve(cwd,name),dirname:path.dirname,
      existsSync:()=>true,writeFileSync:write});
    const exportSessionToHtml=asModule(src("core/export-html/index"),"exportSessionToHtml",{existsSync:fs.existsSync,
      readFileSync:fs.readFileSync,getExportTemplateDir:()=>templateDir,join:path.join,basename:path.basename,
      APP_NAME:"pi",getResolvedThemeColors:()=>({}),getThemeExportColors:()=>({}),normalizePath:s=>s,writeFileSync:write});
    const Session=methods(src("core/agent-session"),["exportToJsonl","exportToHtml"],{exportSessionToJsonl,exportSessionToHtml,
      getThemeByName:()=>({}),theme:{},createToolHtmlRenderer:()=>({
        renderCall:(id,name,args)=>{if(!c.custom)return undefined;assert.deepEqual([id,name,args],["call","extra",{level:1}]);return "fixture call";},
        renderResult:(id,name)=>{if(!c.custom)return undefined;assert.deepEqual([id,name],["call","extra"]);return {collapsed:"fixture result"};}})});
    const session=Object.assign(new Session(),{sessionManager:sm,state:c.state,settingsManager:{getTheme:()=>"default"}});
    const Mode=methods(ui,["handleExportCommand","getPathCommandArgument"],{theme:{name:"default"}});
    const mode=Object.assign(new Mode(),{session});let status,err;
    mode.showStatus=s=>{status=s;};mode.showError=s=>{err=s;};
    const leaf=opt(c.leaf,str), rows=list(c.rows.map(json));
    lines.push("private def rows"+i+" : List Json := "+rows);
    const extras="⟨"+[opt(c.state?.systemPrompt,str),opt(c.state?.tools,ts=>list(ts.map(json))),opt(c.rendered,json)].join(",")+"⟩";
    const output=[];
    for(const cmd of ["/export",'/export "branch data.jsonl"',"/export view.JSONL","/export 'file.jsonl' trailing"]){
      writes=[];status=undefined;err=undefined;
      await mode.handleExportCommand(cmd);
      const arg=parse.call(mode,cmd,"/export");
      guard("argument "+str(cmd),opt(arg,str));
      const expr="command (argument "+str(cmd)+') ⟨"live-id",'+str(stamp)+',"/work"⟩ rows'+i+" "+leaf+" "+c.rows.length+
        " "+!!(sm.sessionFile&&!c.absent)+" "+extras;
      if(err){
        assert.ok((!sm.sessionFile||c.absent)&&!arg?.endsWith(".jsonl"));assert.equal(status,undefined);assert.deepEqual(writes,[]);
        guard(expr,"none");output.push(null);continue;
      }
      assert.equal(writes.length,1);assert.equal(status,"Session exported to: "+writes[0].name);
      let content;
      if(arg?.endsWith(".jsonl")){
        assert.ok(writes[0].content.endsWith("\n"));content=writes[0].content.trimEnd().split("\n").map(JSON.parse);
        guard(expr,"some (.lines "+list(content.map(json))+")");
      }else{
        const match=/<script id="session-data" type="application\/json">([A-Za-z0-9+/=]+)<\/script>/.exec(writes[0].content);
        assert.ok(match);content=JSON.parse(Buffer.from(match[1],"base64").toString("utf8"));
        guard(expr,"some (.page "+json(content)+")");
      }
      output.push(content);
    }
    results.push(output);
  }
  assert.notDeepEqual(results[0][0],results[1][0]);assert.deepEqual(results[0][1],results[1][1]);
  assert.deepEqual(results[0],results[2]);
  const mode=new (methods(ui,["getPathCommandArgument"],{}))();
  for(const cmd of ["/export\targ","/export ","/export   a.jsonl extra","/export \"missing end","/export ''",
      "/export \u00a0a.jsonl\u2003b","/export 'caption😀.jsonl' end","/exportx a.jsonl"]){
    guard("argument "+str(cmd),opt(parse.call(mode,cmd,"/export"),str));
  }
  fs.writeFileSync(path.join(out,"PiExportObservations.lean"),lines.join("\n")+"\n");
  console.log("Pi session export observations:",checks);
}
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>fs.rmSync(tmp,{recursive:true,force:true}));
