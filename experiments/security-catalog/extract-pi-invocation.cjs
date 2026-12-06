// Lower registry/admission conditions; verify the object and arguments which
// flow from preparation through the scheduler and the stock definition wrapper.
const assert=require("node:assert/strict");
module.exports=function extract({ts,pi,decl,only,call,field,lower,write,writeDefaults,writeQueue}){
  const session=pi("coding-agent/src/core/agent-session.ts"),loop=pi("agent/src/agent-loop.ts");
  const text=node=>node.getText(), args=node=>node.arguments.map(text);
  const lines=[];
  const condition=(node,pairs)=>{
    let expr=node.expression.getText();
    for(const [from,to] of pairs){assert.ok(expr.includes(from),from);expr=expr.replaceAll(from,to);}
    return expr;
  };
  const allowed=decl(session,"_isAllowedTool").body.statements;
  const activatable=decl(session,"_isActivatable").body.statements;
  lines.push("function piRegistryAllowed(excluded: boolean, limited: boolean, matched: boolean, filterMcp: boolean, mcp: boolean): boolean {",
    "  if ("+condition(allowed[0],[["this._excludedTools?.(name)","excluded"]])+") return "+allowed[0].thenStatement.expression.getText()+";",
    "  if ("+condition(allowed[1],[["this._allowedTools(name)","matched"],["this._allowedTools","limited"]])+") return "+allowed[1].thenStatement.expression.getText()+";",
    "  return "+condition(allowed[2],[["this._allowlistFiltersMcp","filterMcp"],["isMcpToolName(name)","mcp"]])+";","}");
  lines.push("function piCanActivate(limited: boolean, matched: boolean, mcp: boolean, exposure: string, search: boolean): boolean {",
    "  if ("+condition(activatable[0],[["this._allowedTools(name)","matched"],["this._allowedTools","limited"],["isMcpToolName(name)","mcp"]])+") return "+activatable[0].thenStatement.expression.getText()+";",
    "  return "+condition(activatable[1],[["this._getToolExposure(name)","exposure"],['this._toolRegistry.has("tool_search")',"search"]])+";","}");
  const reg=decl(session,"_refreshToolRegistry");
  assert.ok(decl(reg,"wrappedBuiltInTools").getText().includes("this._isAllowedTool(definition.name)"));
  assert.ok(decl(reg,"allCustomTools").getText().includes("this._isAllowedTool(tool.definition.name)"));
  assert.ok(decl(reg,"toolRegistry").initializer.getText().includes("new Map(wrappedBuiltInTools.map((tool) => [tool.name, tool]))"));
  assert.deepEqual(args(call(reg,"toolRegistry.set")),["tool.name","tool"]);
  const loadout=decl(session,"_applyToolLoadout"),kept=decl(loadout,"kept");
  assert.equal(kept.initializer.getText(),"this.getActiveToolNames().filter((name) => requested.has(name))");
  const tools=decl(loadout,"tools").initializer;
  assert.equal(tools.expression.expression.getText(),"[...new Set([...kept, ...requested])]");
  const pick=tools.arguments[0].body.statements;
  assert.equal(pick[0].declarationList.declarations[0].initializer.getText(),"this._toolRegistry.get(name)");
  assert.equal(pick[1].expression.condition.getText(),'tool && this._getToolExposure(name) !== "hidden" && this._isActivatable(name)');
  assert.deepEqual([pick[1].expression.whenTrue.getText(),pick[1].expression.whenFalse.getText()],["[tool]","[]"]);
  assert.equal(loadout.body.statements.at(-2).getText(),"this.agent.state.tools = declared;");
  assert.equal(loadout.body.statements.at(-1).getText(),"return declared;");
  const project=decl(session,"_installAgentRequestProjection");
  assert.equal(field(decl(project,"canonicalContext").initializer,"tools").getText(),"this.agent.state.tools.slice()");
  assert.equal(decl(project,"previous").initializer.getText().startsWith("await previousPrepareRequest?."),true);
  assert.ok(project.getText().includes("context: previous?.context ?? canonicalContext"));
  assert.ok(project.getText().includes("if (!isVirtualModel(model)) return { ...previous, context, model, thinkingLevel };"));
  const virtual=pi("coding-agent/src/core/virtual-models.ts");
  assert.equal(decl(virtual,"isVirtualModel").body.statements[0].expression.getText(),"model.api === VIRTUAL_MODEL_API");
  const drive=decl(loop,"runLoop");
  assert.ok(drive.getText().includes("currentContext = requestUpdate.context ?? currentContext;"));
  assert.deepEqual(args(call(drive,"executeToolCalls")),["currentContext","message","config","signal","emit"]);
  const decorate=only(loadout,n=>ts.isConditionalExpression(n)&&n.condition.getText()==="description === undefined");
  assert.equal(decorate.whenFalse.getText(),"{ ...tool, description }");
  const nested=decl(session,"_executeNestedToolCall"), run=call(nested,"runToolCall");
  assert.equal(field(run.arguments[1],"tools").getText(),"this._getCallableTools()");
  assert.equal(field(run.arguments[1],"beforeToolCall").body.getText(),"this._beforeToolCall(context, parentId)");
  const runner=decl(pi("coding-agent/src/core/nested-tool-calls.ts"),"execute");
  const queueWait=only(runner,n=>ts.isAwaitExpression(n)&&n.expression.getText()==="previous");
  assert.equal(decl(runner,"previous").initializer.getText(),"this.queueTail");
  assert.ok(queueWait.pos>decl(runner,"exclusive").pos && call(runner,"this.host.runToolCall").pos>queueWait.end);
  const start=only(runner,n=>ts.isAwaitExpression(n)&&ts.isCallExpression(n.expression)&&
    n.expression.expression.getText()==="this.host.emit"&&
    field(n.expression.arguments[0],"type").text==="tool_execution_start");
  assert.ok(start.end<=decl(runner,"exclusive").pos);
  const guard=only(runner,n=>ts.isIfStatement(n)&&n.expression.getText()==="exclusive");
  assert.ok(guard.thenStatement.pos<=queueWait.pos&&queueWait.end<=guard.thenStatement.end);
  const child=only(runner,n=>ts.isCallExpression(n)&&n.expression.getText()==="this.scopes.set"&&
    n.arguments[0].getText()==="toolCall.id");
  const scope=field(child.arguments[1],"holdsQueue");
  const hostCall=call(runner,"this.host.runToolCall");
  assert.ok(child.pos>=guard.end&&hostCall.pos>child.end);
  assert.deepEqual(args(hostCall).slice(0,3),["toolCall","callerId","options.signal"]);
  const host=only(nested,n=>ts.isNewExpression(n)&&n.expression.getText()==="NestedToolCallRunner").arguments[0];
  assert.equal(field(host,"getTools").body.getText(),"this._getCallableTools()");
  assert.equal(field(host,"isSequential").body.getText(),'this.agent.toolExecution === "sequential"');
  const hostSteps=field(host,"runToolCall").body.statements;
  assert.equal(hostSteps.length,3);
  assert.equal(decl(hostSteps[0],"assistantMessage").initializer.getText(),"this._findLastAssistantMessage()");
  const missing=hostSteps[1];
  const denial=call(missing.thenStatement,"Promise.resolve");
  assert.equal(field(denial.arguments[0],"isError").getText(),"true");
  assert.equal(hostSteps[2].expression,run);
  const exclusive=lower(decl(runner,"exclusive").initializer,{"scope.holdsQueue":"held",
    "this.host.isSequential()":"globalSequential",
    'this.host.getTools().find((tool) => tool.name === name)?.executionMode === "sequential"':"toolSequential"});
  writeQueue([
    "function queueExclusive(held: boolean, globalSequential: boolean, toolSequential: boolean): boolean { return "+exclusive+"; }",
    "function queueChildHolds(held: boolean, exclusive: boolean): boolean { return "+
      lower(scope,{"scope.holdsQueue":"held"})+"; }",
    "function queueMissingAssistant(present: boolean): boolean { return "+
      lower(missing.expression,{"assistantMessage":"present"})+"; }",
  ].join("\n")+"\n");
  const prep=decl(loop,"prepareToolCall"),body=prep.body.statements;
  assert.equal(prep.parameters.at(-1).initializer.getText(),"currentContext.tools ?? []");
  assert.equal(decl(prep,"tool").initializer.getText(),"tools.find((t) => t.name === toolCall.name)");
  const kind=s=>field(s.expression,"kind").text;
  const guarded=body.at(-1), steps=guarded.tryBlock.statements;
  const hook=steps[2], result=steps.at(-1);
  lines.push("function piPrepStage(aborted: boolean, found: boolean, prepared: boolean, validated: boolean, hook: boolean, hookReturned: boolean, afterAbort: boolean, blocked: boolean): string {");
  const branch=(condition,tag)=>lines.push("  if ("+condition+") return "+JSON.stringify(tag)+";");
  // Tags preserve the reason for returning 'immediate' at each source site.
  assert.equal(body[0].expression.getText(),"signal?.aborted");
  assert.equal(body[2].expression.getText(),"!tool");
  for(const [s,cond,tag] of [[body[0],"aborted","aborted"],[body[2],"!found","absent"]]){
    assert.equal(kind(s.thenStatement.statements[0]),"immediate");branch(cond,tag);
  }
  assert.deepEqual(args(call(steps[0],"prepareToolCallArguments")),["tool","toolCall"]);
  assert.deepEqual(args(call(steps[1],"validateToolArguments")),["tool","preparedToolCall"]);
  assert.equal(kind(guarded.catchClause.block.statements[0]),"immediate");
  branch("!prepared","prepareError");branch("!validated","validationError");
  assert.equal(hook.expression.getText(),"config.beforeToolCall");
  const hookArgs=call(hook,"config.beforeToolCall").arguments[0];
  assert.equal(field(hookArgs,"args").getText(),"validatedArgs");
  lines.push("  if (hook) {","    if (!hookReturned) return 'hookError';");
  for(const [guard,cond,tag] of [[hook.thenStatement.statements[1],"afterAbort","abortedAfterHook"],[hook.thenStatement.statements[2],"blocked","blocked"]]){
    assert.equal(kind(guard.thenStatement.statements.at(-1)),"immediate");
    assert.equal(guard.expression.getText(),cond==="blocked"?"beforeResult?.block":"signal?.aborted");
    branch(cond,tag);
  }
  assert.deepEqual(result.expression.properties.map(x=>x.getText()),['kind: "prepared"',"toolCall","tool","args: validatedArgs"]);
  lines.push("  }","  return "+JSON.stringify(kind(result))+";","}");
  for(const n of ["executeToolCallsSequential","executeToolCallsParallel","runToolCall"]){
    const f=decl(loop,n), pr=call(f,"prepareToolCall"), execute=call(f,"executePreparedToolCall");
    assert.equal(execute.arguments[0].getText(),"preparation");
    if(n==="runToolCall"){
      assert.equal(pr.arguments.at(-1).getText(),"options.tools");
      assert.ok(ts.isAwaitExpression(decl(f,"preparation").initializer));
      assert.ok(pr.end<=execute.pos);
      assert.equal(f.body.statements[2].expression.getText(),'preparation.kind === "immediate"');
      assert.ok(ts.isReturnStatement(f.body.statements[2].thenStatement.statements[0]));
    }else assert.equal(pr.arguments.length,5);
  }
  assert.deepEqual(args(call(decl(loop,"executePreparedToolCall"),"prepared.tool.execute")).slice(0,3),
    ["prepared.toolCall.id","prepared.args as never","signal"]);
  const val=decl(pi("ai/src/utils/validation.ts"),"validateToolArguments");
  assert.equal(decl(val,"result").initializer.getText(),"getValidator(tool.parameters).parse(structuredClone(toolCall.arguments))");
  const wrap=decl(pi("coding-agent/src/core/tools/tool-definition-wrapper.ts"),"wrapToolDefinition").body.statements[0].expression;
  for(const key of ["parameters","prepareArguments","name","executionMode"])assert.equal(field(wrap,key).getText(),"definition."+key);
  assert.deepEqual(args(call(field(wrap,"execute"),"definition.execute")).slice(0,4),["toolCallId","params","signal","onUpdate"]);
  const ext=decl(pi("coding-agent/src/core/extensions/wrapper.ts"),"wrapRegisteredTool");
  assert.equal(call(ext,"wrapToolDefinition").arguments[0].getText(),"registeredTool.definition");
  assert.equal(call(ext,"runner.createToolContext").getText(),"runner.createToolContext(toolCallId, signal)");
  const mcp=pi("coding-agent/src/core/mcp-servers.ts");
  assert.ok(decl(mcp,"isMcpToolName").body);
  const sdkSource=pi("coding-agent/src/core/sdk.ts");
  assert.equal(decl(sdkSource,"defaultToolNames").initializer.getText(),
    "options.noTools ? [] : (settingsManager.getDefaultTools() ?? DEFAULT_TOOL_NAMES)");
  const sdk=decl(sdkSource,"initialActiveToolNames").initializer;
  assert.equal(sdk.getText(),"(selectedToolNames ?? defaultToolNames).filter((name) => !isExcludedTool?.(name))");
  const defaults=decl(pi("coding-agent/src/core/settings-manager.ts"),"DEFAULT_TOOL_NAMES").initializer.elements.map(n=>n.text);
  const stock=decl(pi("coding-agent/src/core/tools/index.ts"),"createAllToolDefinitions").body.statements[0].expression.properties.map(n=>n.name.getText());
  assert.ok(defaults.every(x=>stock.includes(x)));
  writeDefaults("namespace HarnessSecurity.PiToolDefaults\ndef requested : List String := "+JSON.stringify(defaults)+"\ndef builtins : List String := "+JSON.stringify(stock)+"\nend HarnessSecurity.PiToolDefaults\n");
  write(lines.join("\n")+"\n");
};
