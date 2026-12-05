// Ordered Map and array operations are modeled in Lean; these two decisions are
// lowered from the fixed restore method and compiled by LemmaScript.
const assert=require("node:assert/strict");
module.exports=function extract({ts,pi,decl,only,field,lower,write}) {
  const session=pi("coding-agent/src/core/agent-session.ts");
  const cls=only(session,n=>ts.isClassDeclaration(n)&&n.name?.text==="AgentSession");
  const ctor=only(cls,ts.isConstructorDeclaration);
  const sdk=decl(pi("coding-agent/src/core/sdk.ts"),"createAgentSession");
  const config=only(sdk,n=>ts.isNewExpression(n)&&n.expression.getText()==="AgentSession").arguments[0];
  assert.equal(decl(sdk,"toolModifiers").initializer.getText(),"options.tools?.some(isToolModifier) ? options.tools : undefined");
  assert.equal(field(config,"defaultToolModifiers").getText(),"toolModifiers");
  const startup=lower(field(config,"usesDefaultTools"),{"options.tools === undefined":"absent",
    "toolModifiers !== undefined":"hasModifiers","options.noTools":"disabled"});
  const restore=decl(session,"_restoreToolsFromTranscript");
  const compact=node=>node.getText().replace(/\s+/gu,"");
  const statements=restore.body.statements;
  assert.equal(statements.length,10);
  const check=(n,wanted)=>assert.equal(compact(n),wanted);
  check(ctor.body.statements.at(-1),"if(this._usesDefaultTools)this._restoreToolsFromTranscript(this._defaultToolModifiers);");
  assert.ok(compact(ctor.body.statements.at(-2)).startsWith("this._buildRuntime("));
  assert.ok(compact(ctor).includes("this._usesDefaultTools=config.usesDefaultTools??false;"));
  check(statements[0],"this._pendingToolNames.clear();");
  check(statements[1],"this._restoredToolNames.clear();");
  const select=decl(restore,"systemMessages").initializer;
  check(select.expression.expression,"this.sessionManager.getBranch()");
  const pick=only(select,ts.isConditionalExpression);
  check(pick.whenTrue,"[entry.message]");check(pick.whenFalse,"[]");
  check(statements[3],"if(systemMessages.length===0)return;");
  check(decl(restore,"mentioned").initializer,
    "newSet(systemMessages.flatMap((message)=>[...(message.toolsAdded??[]),...(message.toolsRemoved??[])]).map((tool)=>tool.name),)");
  const extra=decl(restore,"newTools").initializer;
  check(extra.expression.expression,"[...this._toolRegistry.keys()]");
  check(decl(restore,"names").initializer,"applyToolModifiers([...getCurrentTools(systemMessages).map((tool)=>tool.name),...newTools],modifiers,)");
  check(statements[7],"this._pendingToolNames=newSet(names.filter((name)=>this._isAllowedTool(name)));");
  check(statements[8],"this._restoredToolNames=newSet(applyToolModifiers(getCurrentTools(systemMessages).map((tool)=>tool.name),modifiers,),);");
  check(statements[9],"this._setActiveTools(names);");
  const active=decl(session,"_setActiveTools").body.statements;
  check(active[0],"consttools=this._applyToolLoadout(toolNames);");
  check(active[1],"for(consttooloftools)this._pendingToolNames.delete(tool.name);");
  const settings=pi("coding-agent/src/core/settings-manager.ts");
  const modifiers=decl(settings,"applyToolModifiers").body.statements;
  check(modifiers[0],"consttools=[...base];");
  check(modifiers[1],"for(constentryofentries){if(!isToolModifier(entry))continue;constname=entry.slice(1);constindex=tools.indexOf(name);if(entry.startsWith(\"+\")&&index===-1&&name)tools.push(name);elseif(entry.startsWith(\"-\")&&index!==-1)tools.splice(index,1);}");
  check(modifiers[2],"returntools;");
  check(decl(settings,"isToolModifier").body.statements[0],
    'returntypeofentry==="string"&&(entry.startsWith("+")||entry.startsWith("-"));');
  const guard=lower(pick.condition,{"entry.type":"tag","entry.message.role":"role"});
  const newTool=lower(extra.arguments[0].body,{"mentioned.has(name)":"mentioned","this._baseToolDefinitions.has(name)":"builtin",
    "this._isActivatedOnRegistration(name)":"registrationActive"});
  write("function prtRestoreOnStart(absent:boolean,hasModifiers:boolean,disabled:boolean):boolean { return "+startup+"; }\n"+
    "function prtSystem(tag:string,role:string):boolean { return "+guard+"; }\n"+
    "function prtNew(mentioned:boolean,builtin:boolean,registrationActive:boolean):boolean { return "+newTool+"; }\n");
};
