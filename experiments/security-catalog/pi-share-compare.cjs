const fs=require("node:fs"), path=require("node:path"), assert=require("node:assert/strict");
const {EventEmitter}=require("node:events");
const [compiler,pi,out]=process.argv.slice(2);
const {file,load,declarations,methods}=require("./source-fixture.cjs")(compiler,pi);
const {ts,only}=require("../lemmascript-catalog/source.cjs")(compiler);
require("./extract-pi-share.cjs")(compiler,pi,out);
const src=rel=>file("coding-agent/src/"+rel+".ts");
const mod=(tree,expression,env)=>load(tree.statements.filter(n=>!ts.isImportDeclaration(n))
  .map(n=>n.getText().replace(/^export\s+/,"")).join("\n"),expression,env);
const share=src("modes/interactive/session-share"), auth=src("cli/auth-command"), manager=src("core/session-manager");
const getAuthCredential=load(declarations(auth,["getAuthCredential"]),"getAuthCredential");
const Settings=methods(src("core/settings-manager"),["getSessionShareDestination"],{
  SETTINGS_DEFAULTS:load(declarations(src("core/settings-defaults"),["SETTINGS_DEFAULTS"]),"SETTINGS_DEFAULTS",{DEFAULT_MAX_AGENT_RETRY_DELAY_MS:0})});
const Mgr=methods(manager,["_buildIndex","getBranch","getHeader","getEntries","getLeafId","getSessionId","getCwd","getSessionFile"],{});
const version=load(declarations(manager,["CURRENT_SESSION_VERSION"]),"CURRENT_SESSION_VERSION");
const gateway=load(declarations(file("ai/src/providers/radius-config.ts"),["DEFAULT_RADIUS_GATEWAY"]),"DEFAULT_RADIUS_GATEWAY");
const stamp="2025-01-02T03:04:05.000Z", uuid="aabb1122-1111-2222-3333-444444444444";
const root=fs.mkdtempSync(path.resolve(out,"pi-share-"));
const templateDir=path.join(pi,"packages/coding-agent/src/core/export-html");
const exportSessionToJsonl=mod(src("core/session-export"),"exportSessionToJsonl",{CURRENT_SESSION_VERSION:version,
  Date:class extends Date{constructor(){super(stamp);}},resolvePath:(p,cwd)=>path.resolve(cwd,p),dirname:path.dirname,
  existsSync:fs.existsSync,mkdirSync:fs.mkdirSync,writeFileSync:fs.writeFileSync});
const exportSessionToHtml=mod(src("core/export-html/index"),"exportSessionToHtml",{existsSync:fs.existsSync,
  readFileSync:fs.readFileSync,getExportTemplateDir:()=>templateDir,join:path.join,basename:path.basename,
  APP_NAME:"pi",getResolvedThemeColors:()=>({}),getThemeExportColors:()=>({}),normalizePath:s=>s,writeFileSync:fs.writeFileSync});
const theme={name:"default"};
const Session=methods(src("core/agent-session"),["exportToHtml"],{exportSessionToHtml,theme,getThemeByName:()=>({}),
  createToolHtmlRenderer:()=>({renderCall:()=>undefined,renderResult:()=>undefined})});
const ui=src("modes/interactive/interactive-mode"), ModeBody=opts=>methods(ui,["handleShareCommand"],opts);
const str=s=>JSON.stringify(s), list=xs=>"["+xs.join(",")+"]", json=x=>"(json "+str(JSON.stringify(x))+")";
const opt=(x,f)=>x===null||x===undefined?"none":"(some "+f(x)+")";
const authTerm=(a={})=>"⟨"+str(a.apiKey??"")+","+list(Object.entries(a.headers??{}).map(([k,v])=>
  "("+str(k)+","+opt(typeof v==="string"?v:undefined,str)+")"))+"⟩";
const defs=["import PiShare","open Lean HarnessSecurity.PiShare",
  'private def json (s : String) := (Json.parse s).toOption.getD .null'];
let count=0;function guard(term,value){defs.push("#guard ("+term+") == "+value);count++;}
const normal={}, authorized={key:true}, changedGist={changed:true}, changedRadius={key:true,changed:true};
const laterGist={late:true}, laterRadius={key:true,late:true}, rotatedKey={key:true,alternate:true};
const opts=[normal, authorized,{key:true,postFail:true},{key:true,httpFail:true},{key:true,cancel:true},
  {key:true,badJson:true},{key:true,readFail:true},{key:true,replace:true},{lookupFail:true},
  {provider:false},{provider:false,gh:false},{provider:false,ghThrow:true},{header:true},
  {destination:"radius"},{destination:"radius",provider:false},{destination:"radius",header:true},
  {destination:"gist",key:true},{destination:"gist",lookupFail:true},{destination:"gist",htmlFail:true},
  {destination:"gist",gistFail:true},{destination:"gist",cancel:true},{tempFail:true},{exportFail:true},
  {key:true,empty:true},{key:true,tip:"unknown"},changedRadius,changedGist,
  laterRadius,laterGist,{destination:"ignored",key:true},{destination:"GIST"},rotatedKey];
async function scenario(o,i){
  const work=fs.mkdtempSync(path.join(root,"run-"));
  const msg=(id,parentId,content)=>({type:"message",id,parentId,message:{role:"user",content}});
  const rows=[{type:"session",id:"file",cwd:"/saved",timestamp:"old",version:3},msg("a",null,"root"),
    msg("b","a","selected"),msg("c","a",o.changed?"changed sibling":"sibling")];
  const leaf=o.empty?null:o.tip??"b", initial=o.empty?[]:rows;
  const filePath=path.join(work,"session-input");
  if(!o.htmlFail)fs.writeFileSync(filePath,"fixture");
  const sm=Object.assign(new Mgr(),{fileEntries:[...initial],byId:new Map(),labelsById:new Map(),
    labelTimestampsById:new Map(),cwd:"/cwd",sessionId:"live",sessionFile:filePath});
  sm._buildIndex();sm.leafId=leaf;
  const a=o.key?{apiKey:o.authValue??(o.alternate?"second-fixture-token":"fixture-token"),headers:{Authorization:"Bearer secondary"}}:
    o.header?{headers:{AUTHORIZATION:"BearER   header-value"}}:{};
  const settings=Object.assign(new Settings(),{settings:o.destination?{sessionShareDestination:o.destination}:{}});
  const tool={name:"read",description:"reader",parameters:{type:"object"},privateField:"omitted"};
  const session=Object.assign(new Session(),{state:{systemPrompt:"session prompt",tools:[tool]},sessionManager:sm,settingsManager:settings,
    modelRuntime:{getProvider:id=>{assert.equal(id,"radius");return o.provider===false?undefined:{};},
      getAuth:async(id,options)=>{assert.deepEqual([id,options],["radius",{minOAuthValidityMs:300000}]);
        if(o.lookupFail)throw Error("fixture rejected");return {auth:a};}}});
  settings.getTheme=()=>"default";
  let dir,loader,readback,packet,post,gist,ghChecks=0,removed=false;
  class Loader{constructor(){this.controller=new AbortController();this.signal=this.controller.signal;loader=this;}dispose(){}}
  const notices=[],errors=[];
  const ctx={session,ui:{setFocus(){},requestRender(){}},editorContainer:{clear(){},addChild(){}},editor:{},
    showStatus:s=>notices.push(s),showError:e=>errors.push(e)};
  function cancel(){loader.controller.abort();loader.onAbort();}
  const runtime={path,os:{tmpdir:()=>work},theme,crypto:{randomUUID:()=>uuid},getAuthCredential,DEFAULT_RADIUS_GATEWAY:gateway,
    fs:{mkdtempSync:p=>{if(o.tempFail)throw Error("fixture temp");dir=fs.mkdtempSync(p);return dir;},
      readFileSync:p=>{assert.equal(p,path.join(dir,"session.jsonl"));if(o.readFail)throw Error("fixture read");
        readback=fs.readFileSync(p);return readback;},rmSync:(p,options)=>{assert.equal(p,dir);removed=true;fs.rmSync(p,options);}},
    exportSessionToJsonl:(s,p,tail)=>{if(o.exportFail)throw Error("fixture export");exportSessionToJsonl(s,p,tail);
      packet=fs.readFileSync(p,"utf8").trimEnd().split("\n").map(JSON.parse);
      if(o.replace!==undefined)fs.writeFileSync(p,o.replace===true?"different bytes":o.replace);
      if(o.late)sm.fileEntries.push(msg("late","a","arrived after JSONL export"));},
    BorderedLoader:Loader,hyperlink:(label)=>label,getShareViewerUrl:id=>"viewer/"+id,
    fetch:async(u,init)=>{assert.ok(!post);post={url:u.href,...init};if(o.fetch)return o.fetch(u,init);if(o.postFail)throw Error("fixture fetch");
      if(o.cancel)cancel();return {ok:!o.httpFail,status:400,statusText:"fixture status",json:async()=>{
        if(o.badJson)throw Error("fixture JSON");return o.httpFail?{error:"fixture failure"}:{artifact:{canonical_url:"fixture-url"}};}};},
    spawnSync:(cmd,argv)=>{ghChecks++;assert.deepEqual([cmd,argv],["gh",["auth","status"]]);
      if(o.ghThrow)throw Error("fixture gh");return {status:o.gh===false?1:0};},
    spawn:(cmd,argv)=>{assert.ok(!gist);const p=argv.at(-1);assert.equal(p,path.join(dir,"session.html"));
      const match=/<script id="session-data" type="application\/json">([A-Za-z0-9+/=]+)<\/script>/.exec(fs.readFileSync(p,"utf8"));
      gist={cmd,args:[...argv.slice(0,-1),"/temp/session.html"],page:JSON.parse(Buffer.from(match[1],"base64"))};
      const proc=Object.assign(new EventEmitter(),{stdout:new EventEmitter(),stderr:new EventEmitter(),kill(){}});
      queueMicrotask(()=>{if(o.cancel)cancel();proc.stdout.emit("data","fixture/gist-id");proc.emit("close",o.gistFail?1:0);});
      return proc;}};
  const shareSession=mod(share,"shareSession",runtime);
  const Mode=ModeBody({shareSession}), mode=Object.assign(new Mode(),ctx);
  let rejected=false;try{await mode.handleShareCommand();}catch(e){if(!o.lookupFail)throw e;rejected=true;}
  assert.equal(rejected,!!o.lookupFail&&o.destination!=="gist");
  assert.equal(removed,!o.tempFail);
  if(post||o.readFail||rejected)assert.equal(ghChecks,0);
  if(packet){guard("packet head presentation "+list(initial.map(json))+" "+str(leaf??"")+" "+initial.length,
    "some "+list(packet.map(json)));}
  const bodies=readback?Array.from(readback):[];
  const n="bytes"+i;
  defs.push("private def "+n+" : List UInt8 := "+list(bodies));
  const host="⟨"+[!(o.tempFail||o.exportFail),o.provider!==false,o.lookupFail?"none":"(some "+authTerm(a)+")",
    readback?"(some "+n+")":"none",o.gh!==false&&!o.ghThrow,!o.htmlFail,'"/temp/session.html"'].join(",")+"⟩";
  const page="⟨"+list(sm.fileEntries.map(json))+","+opt(leaf,str)+",⟨some \"session prompt\",some ["+json(tool)+"],none⟩⟩";

  const seen=[];
  if(post){
    assert.ok(post.body.equals(readback));assert.equal(post.signal,loader.signal);
    assert.equal(post.headers["Content-Length"],String(readback.byteLength));
    const pairs=list(Object.entries(post.headers).map(([k,v])=>"("+str(k)+","+str(v)+")"));
    seen.push(".radius ⟨"+str(post.url)+","+str(post.method)+","+pairs+","+n+"⟩");
  }
  if(gist)seen.push(".gist "+str(gist.cmd)+" "+list(gist.args.map(str))+" "+json(gist.page));
  guard('submit "/share" '+str(o.destination??"")+" "+host+" "+page+" head presentation "+list(initial.map(json))+" "+
    str(leaf??"")+" "+initial.length,list(seen));
  return {packet,post:post?.body,headers:post?.headers,gist:gist?.page};
}
async function main(){
  defs.push('private def head : HarnessSecurity.PiExport.Header := ⟨"live",'+str(stamp)+',"/cwd"⟩',
    'private def presentation : Metadata := ⟨'+str(uuid)+',some "session prompt",['+
      json({name:"read",description:"reader",parameters:{type:"object"},privateField:"omitted"})+']⟩');
  for(const headers of [{},{x:"Bearer other"},{Authorization:"not bearer",authorization:"Bearer second"},
    {authorization:12,AUTHORIZATION:"Bearer fallback"},...["Bearer x","bearER  a b","Bearer  ","Bearer ",
      "Bearer\n a","Bearer a\n","Bearer\r\n\t","BEARER\u00a0é","Bearer x\u2028y"," Bearer x","Bearer\u2003🙂"].map(value=>({Authorization:value}))]){
    for(const apiKey of ["","native-key"]){const a={apiKey,headers};guard("credential "+authTerm(a),opt(getAuthCredential({auth:a}),str));}
  }
  const route=only(ui,n=>ts.isIfStatement(n)&&n.expression.getText()==='text === "/share"');
  // Run the actual submit-handler branch with its normalized text operand.
  const dispatch=load("async function submit(text){"+route.getText()+"}","submit");
  for(const text of ["/share","/share ","/SHARE","/share option","","/export"," /share"]){
    let called=0;
    await dispatch.call({handleShareCommand:async()=>{called++;},editor:{setText:s=>assert.equal(s,"")}},text);
    guard("Pure.psShareCommand "+str(text),String(called===1));
  }
  const results=new Map();
  for(const [i,o] of opts.entries())results.set(o,await scenario(o,i));
  const first=results.get(authorized),rotated=results.get(rotatedKey);
  assert.deepEqual(first.post,results.get(changedRadius).post);
  assert.deepEqual(first.post,results.get(laterRadius).post);
  assert.notDeepEqual(results.get(normal).gist,results.get(changedGist).gist);
  assert.notDeepEqual(results.get(normal).gist,results.get(laterGist).gist);
  assert.deepEqual(first.post,rotated.post);
  assert.notEqual(first.headers.Authorization,rotated.headers.Authorization);
  assert.deepEqual({...first.headers,Authorization:""}, {...rotated.headers,Authorization:""});
  let next=opts.length;
  await require("./pi-share-transport-compare.cjs")(compiler,pi,out,(authValue,fetch,replace)=>scenario({key:true,authValue,fetch,replace},next++));
  fs.writeFileSync(path.join(out,"PiShareObservations.lean"),defs.join("\n")+"\n");
  console.log("Pi /share credential and handoff observations:",count);
}
main().catch(e=>{console.error(e);process.exitCode=1;}).finally(()=>fs.rmSync(root,{recursive:true,force:true}));
