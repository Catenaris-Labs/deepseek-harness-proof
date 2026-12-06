// Lower the registry and session decisions that can use or discard a restored
// pending name. Check the collection operations surrounding each decision.
const assert=require("node:assert/strict");
module.exports=function extract({ts,pi,only,decl,call,lower,write}) {
  const session=pi("coding-agent/src/core/agent-session.ts");
  const compact=n=>n.getText().replace(/\s+/gu,"");
  const check=(n,text)=>assert.equal(compact(n),text);
  const refresh=decl(session,"_refreshToolRegistry");
  const set=decl(session,"setActiveToolsByName").body.statements;
  check(set[0],"constprevious=this.getActiveToolNames();");
  check(set[1],"this._setActiveTools(toolNames);");
  check(set[2],"constactive=newSet(this.getActiveToolNames());");
  check(set[3].thenStatement,"{this._pendingToolNames.clear();}");
  check(set[3].expression.expression,"previous.some");
  const lost=lower(set[3].expression.arguments[0].body,{"active.has(name)":"active","this._restoredToolNames.has(name)":"restored"});
  check(decl(refresh,"previousActivatedOnRegistration").initializer,
    "newSet([...this._toolRegistry.keys()].filter((name)=>this._isActivatedOnRegistration(name)),)");
  assert.ok(decl(refresh,"previousActivatedOnRegistration").end<decl(refresh,"toolRegistry").pos);
  check(decl(refresh,"allowedTools").initializer,"this._allowedTools");
  check(decl(refresh,"previousActiveToolNames").initializer,"this.getActiveToolNames()");
  check(decl(refresh,"nextActiveToolNames").initializer,"(options?.activeToolNames?[...options.activeToolNames]:[...previousActiveToolNames]).filter((name)=>this._isAllowedTool(name))");
  const choices=only(refresh,n=>ts.isIfStatement(n)&&compact(n.expression)==="allowedTools");
  const named=choices.thenStatement.statements[0];
  check(named.expression,"this._toolRegistry.keys()");
  check(named.statement.statements[0],"if(allowedTools(toolName)&&this._isDeclarable(toolName)){nextActiveToolNames.push(toolName);}");
  check(choices.elseStatement.expression,"options?.includeAllExtensionTools");
  check(choices.elseStatement.thenStatement,"{for(consttoolofwrappedExtensionTools){if(this._isActivatedOnRegistration(tool.name))nextActiveToolNames.push(tool.name);}}");
  const late=choices.elseStatement.elseStatement;
  check(late.expression,"!options?.activeToolNames");
  const each=late.thenStatement.statements[0];
  check(each.expression,"this._toolRegistry.keys()");
  const fresh=each.statement.statements[0];
  check(fresh.thenStatement,"{nextActiveToolNames.push(toolName);}");
  check(refresh.body.statements.at(-2),"nextActiveToolNames.push(...this._pendingToolNames);");
  check(refresh.body.statements.at(-1),"this._setActiveTools([...newSet(nextActiveToolNames)]);");
  const allowed=lower(decl(session,"_isDeclarable").body.statements.at(-1).expression,{});
  const automatically=lower(decl(session,"_isActivatedOnRegistration").body.statements[0].expression,{
    "this._isDeclarable(name)":"declarable","this._toolDefinitions.get(name)?.definition.defaultActive !== false":"defaultEnabled"});
  const newly=lower(fresh.expression,{"previousActivatedOnRegistration.has(toolName)":"previous","this._isActivatedOnRegistration(toolName)":"current"});
  const run=decl(session,"_startRun");
  const clear=call(run,"this._pendingToolNames.clear");
  assert.equal(clear.parent.parent,run.body);
  const index=run.body.statements.indexOf(clear.parent);
  check(run.body.statements[index-1],"this._recordSelection();");
  check(run.body.statements[index+1].tryBlock.statements[0],"awaitthis.agent.prompt(messages);");
  assert.ok(call(run,"this._prepareRun").end<clear.pos);
  const search=pi("coding-agent/src/extensions/tool-search/tool.ts");
  const stock=call(pi("coding-agent/src/extensions/tool-search/index.ts"),"pi.registerTool");
  check(stock.arguments[0],"{...createToolSearchToolDefinition({tools:pi}),defaultActive:false}");
  const searchable=decl(search,"isSearchable").body.statements[0].expression.getText();
  const load=decl(search,"searchAndLoad"),rank=decl(search,"rank");
  check(decl(load,"active").initializer,"tools.getActiveTools()");
  check(decl(load,"candidates").initializer,"tools.getAllTools().filter((tool)=>isSearchable(tool.exposure)&&!active.includes(tool.name))");
  check(decl(load,"documents").initializer,"candidates.map((tool)=>createToolSearchDocument(tool,tool.namespace))");
  check(decl(load,"matches").initializer,"newBm25Ranker().rank(query,documents,limit)");
  check(call(load,"tools.setActiveTools").parent.parent,"if(matches.length>0)tools.setActiveTools([...active,...matches.map((match)=>match.name)]);");
  check(decl(rank,"indexed").initializer,"documents.map(indexDocument)");
  const candidates=only(rank,n=>ts.isForOfStatement(n)&&compact(n.expression)==="indexed");
  assert.equal(call(candidates,"matches.push").arguments[0].properties[0].getText(),"name: document.name");
  assert.equal(call(rank,"matches.push"),call(candidates,"matches.push"));
  for(const [name,identity] of [["createToolSearchDocument","tool.name"],["indexDocument","document.name"]]){
    const returned=decl(search,name).body.statements.at(-1).expression;
    assert.equal(returned.properties.find(p=>p.name.text==="name").initializer.getText(),identity);
  }
  const sorted=rank.body.statements.at(-1).expression;
  check(sorted.expression.expression.expression.expression.expression,"matches.sort");
  check(sorted.expression.expression.arguments[0],"0");check(sorted.expression.expression.arguments[1],"limit");
  assert.equal(sorted.expression.expression.expression.name.text,"slice");
  check(sorted.arguments[0],"({name,score})=>({name,score})");
  const available=decl(session,"getAllTools").body.statements[0].expression;
  check(available.expression.expression,"Array.from(this._toolDefinitions.values())");
  const info=only(available,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="exposure");
  check(info.initializer,"this._getToolExposure(definition.name)");
  const searchFactory=decl(search,"createToolSearchToolDefinition");
  check(decl(searchFactory,"tools").initializer,"options.tools?searchAndLoad(options.tools,query,max):[]");
  check(only(searchFactory,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="loaded").initializer,"tools.map((tool)=>tool.name)");
  check(call(decl(session,"_preparePromptAndToolLoadout"),"this._applyToolLoadout").arguments[0],"options.selectedTools");
  write([
    "function pptSearchable(exposure:string):boolean { return "+searchable+"; }",
    "function pptLost(active:boolean,restored:boolean):boolean { return "+lost+"; }",
    "function pptDeclarable(exposure:string):boolean { return "+allowed+"; }",
    "function pptAutomatic(declarable:boolean,defaultEnabled:boolean):boolean { return "+automatically+"; }",
    "function pptNew(previous:boolean,current:boolean):boolean { return "+newly+"; }"
  ].join("\n")+"\n");
};
