// Lower the source decisions. Object identity, registry reads and awaited
// catalog results are explicit inputs to the enclosing execution model.
const assert = require("node:assert/strict");
module.exports = function interrupt({dsh,ts,decl,only,pinnedText,dshRoot,fixture}) {
  const sub=n=>dsh("subagent/subagent/src/"+n+".ts");
  const mgr=sub("manager"),runtime=sub("index"),tools=dsh("subagent/tool-subagent-control/src/index.ts");
  const root=decl(mgr,"rootOf"),stop=decl(mgr,"interrupt"),name=decl(runtime,"resolveName");
  const compact=n=>n.getText().replace(/\s/gu,"");
  const has=(n,...parts)=>parts.forEach(s=>assert.ok(compact(n).includes(s),s));
  function lowered(n,substitutions){
    let source=n.getText();
    for(const [from,to] of substitutions){assert.ok(source.includes(from),from);source=source.replaceAll(from,to);}
    return source;
  }
  const lines=[];
  const fn=(sig,expr,replacements,ret="boolean")=>lines.push("function "+sig+": "+ret+" { return "+lowered(expr,replacements)+"; }");
  const test=(n,fragment)=>only(n,t=>ts.isIfStatement(t)&&compact(t.expression).includes(fragment)).expression;
  const own=decl(dsh("core/session/src/index.ts"),"isOwnSeq").body.statements[0].expression;
  fn("ciOwn(seq: number, inherited: number, total: number)",own,[["this.inheritedEventCount","inherited"],["this.seq","total"]]);
  const origin=decl(root,"delegated").initializer;
  fn("ciDelegated(origin: string, hasIdentity: boolean, own: boolean)",origin,[["caller.session.header.origin","origin"],["identity != null","hasIdentity"],["caller.session.isOwnSeq(identity.seq)","own"]]);
  fn("ciResident(present: boolean, sameCaller: boolean, rootLive: boolean)",test(root,"activationAgent"),[["activation !== undefined","present"],["activationAgent(activation) === caller","sameCaller"],["this.ctx.agents.get(activation.root.id) === activation.root","rootLive"]]);
  fn("ciUnowned(delegated: boolean, present: boolean)",test(root,"delegated||"),[["activation !== undefined","present"]]);
  fn("ciForbidden(ancestor: boolean, differentRoot: boolean, included: boolean)",test(stop,"activation.ancestors.includes"),[["authority.kind === 'ancestor'","ancestor"],["this.rootOf(authority.agent) !== activation.root","differentRoot"],["activation.ancestors.includes(authority.agent.id)","included"]]);
  fn("interruptReason(user: boolean)",decl(stop,"kind").initializer,[["authority.kind === 'user'","user"]],"string");
  const guard=decl(sub("list-children"),"resolveAgentPath");
  fn("ciNonlocal(index: number, length: number, mode: string)",test(guard,"segments.length"),[["segments.length","length"],["child.mode","mode"]]);
  const creation=decl(mgr,"resolveCreationAncestry");
  fn("ciEnd(parentMissing: boolean, identityMissing: boolean, seq: number, inherited: number)",test(creation,"identity.seq<inheritedEventCount"),
    [["parentId === undefined","parentMissing"],["identity == null","identityMissing"],["identity.seq","seq"],["inheritedEventCount","inherited"]]);
  has(creation,"newSet<SessionId>([source.header.id])","if(seen.has(parentId))","seen.add(parentId)","awaitthis.observeContinuation(parentId,signal)",
    "parent.projections?.values.subagentCatalog?.find(entry=>entry.id===header.id)","if(entry===undefined)","ancestors.unshift(parentId)",
    "if(parentId===root?.id)return{root,ancestors,path:pathFromRoot()}");
  has(decl(sub("descriptor"),"foldSubagentDescriptor"),"parseSubagentDescriptor(event.data)");
  has(decl(mgr,"restoreTarget"),"source.events.slice(source.inheritedEventCount)","descriptor.mode!=='continuable'","awaitthis.resolveCreationAncestry(source,signal,root)","kind:'local',childId,provider:descriptor.provider,root,ancestors,path,");
  const names=sub("names");
  const lead=decl(names,"ROOT_AGENT_NAME").initializer.text;
  const pattern=decl(names,"NAME_PATTERN").initializer.getText();
  assert.equal(pattern,"/^[a-z][a-z0-9-]{0,31}$/u");
  has(decl(names,"isAgentName"),"NAME_PATTERN.test(value)&&value!==ROOT_AGENT_NAME");
  lines.push("function ciLead(): string { return "+JSON.stringify(lead)+"; }");
  has(guard,"name.split('/')","segments.every(isAgentName)","awaitlistChildren(ctx,current,signal)","children.find(entry=>'name'inentry&&entry.name===segment)","current=child.id");
  has(name,"constroot=this.rootOf(caller)","if(name===ROOT_AGENT_NAME)returnroot.id","awaitresolveAgentPath(this.ctx,root.id,name,signal)","if(resolved!==undefined)returnresolved","if(name.includes('/'))","returnbrandString<SessionId>(name)");
  has(root,"this.ctx.agents.get(caller.id)!==caller","returnactivation.root","returncaller");
  has(decl(sub("activation"),"activationAgent"),"activation.kind==='local'?activation.handle.agent:undefined");
  has(stop,"this.ctx.agents.get(caller.id)!==caller","caller.id===targetSessionId","this.resident.get(targetSessionId)","if(activation===undefined)return","if(activation.closing!==undefined)return","activation.handle.agent.cancel({kind},{keepInbox:true})","activation.controller.abort({kind})","voidthis.dispose(activation).catch(");
  has(decl(mgr,"ancestryForChild"),"this.rootOf(creator)","this.resident.get(creator.id)?.ancestors??[]","ancestors:[...ancestors,creator.id]");
  has(mgr,"ancestors:inputs.ancestors","this.resident.set(childId,activation)");
  const execute=only(decl(tools,"apply"),t=>ts.isMethodDeclaration(t)&&t.name.getText()==="execute"&&compact(t).includes("subagents.interrupt("));
  has(execute,"constcaller=exec.agent","if(!caller)","awaitctx.subagents.resolveName(caller,args.agent,exec.signal)","ctx.subagents.interrupt(targetId,{kind:'ancestor',agent:caller})","return{accepted:true}");
  const web=decl(runtime,"interruptByUser");
  has(web,"resources:{session:childSessionId=>childSessionId}","validateControlRequest('subagent.interrupt',{childSessionId})","this.interrupt(childSessionId,{kind:'user'})","return{accepted:true}");
  has(decl(runtime,"interrupt"),"this.manager?.interrupt(targetSessionId,authority)");
  has(sub("control"),"constSESSION_ID_SCHEMA=z.string().min(1)","'subagent.interrupt':z.object({childSessionId:SESSION_ID_SCHEMA,})");
  const apply=decl(tools,"apply");
  const stopRegistration=only(apply,n=>ts.isIfStatement(n)&&compact(n)==="if(!interrupt)return");
  const registration=only(apply,n=>ts.isExpressionStatement(n)&&compact(n).startsWith("ctx.tools.register(defineTool({name:'interrupt_agent',"));
  assert.ok(stopRegistration.end<=registration.pos);
  const switchExpr=decl(apply,"interrupt").initializer;
  assert.equal(compact(switchExpr),"config.interrupt!==false");
  fn("ciRegistered(configFalse: boolean)",switchExpr,[["config.interrupt !== false","!configFalse"]]);
  const path=require("node:path"), req=require("node:module").createRequire(path.resolve(dshRoot,"packages/boot/config-editor/package.json"));
  const pkg=process.env.DSH_YAML_ROOT||"yaml";
  assert.equal(req(path.join(pkg,"package.json")).version,"2.9.0");
  function parse(file){
    const doc=req(pkg).parseDocument(pinnedText("dsh:packages/bundle/"+file),{customTags:[{tag:"tag:yaml.org,2002:js",resolve:s=>s}]});
    assert.deepEqual(doc.errors,[]);return doc.toJS();
  }
  function controls(node){
    if(!node || typeof node!=="object")return [];
    if(node.id==="tool-subagent-control")return [node];
    return Object.values(node).flatMap(controls);
  }
  const profiles={};
  function capture(id,node){
    const rows=controls(node);
    assert.equal(rows.length,1,id);
    assert.equal(rows[0].name,"@deepseek-ai/dsh-tool-subagent-control");
    assert.ok(!rows[0].disabled);assert.equal(typeof rows[0].config.interrupt,"boolean");
    profiles[id]=rows[0].config;
  }
  capture("base",parse("base/cordis.patch.yml"));
  assert.deepEqual(controls(parse("web-app/cordis.patch.yml")),[{id:"tool-subagent-control",disabled:true}]);
  const patches=JSON.parse(pinnedText("dsh:packages/bundle/web-app/package.json")).dsh.bundle.patch;
  for(const patch of patches.slice(1))for(const block of parse("web-app/"+patch.slice(2)))for(const row of block.insert){
    if(controls(row.config.plugins).length)capture(row.config.id,row.config.plugins);
  }
  assert.deepEqual(Object.keys(profiles).sort(),["base","cordis","ptc","standard"]);
  lines.push("function ciStockDisabled(profile: string): boolean { return "+Object.entries(profiles)
    .map(([id,config])=>"profile === "+JSON.stringify(id)+" ? "+(config.interrupt===false)+" : ").join("")+"false; }");
  fixture(JSON.stringify(profiles));
  return lines.join("\n")+"\n";
};
