// Generate only the observations used in Proofs.lean. Unsupported source shape
// or projection of a new public field fails instead of silently dropping it.
const fs = require("node:fs");
const path = require("node:path");
const {createHash} = require("node:crypto");
const assert = require("node:assert/strict");
const [compiler, piRoot, dshRoot, out] = process.argv.slice(2);
const {ts, parse, decl, only} = require("../lemmascript-catalog/source.cjs")(compiler);
const pins = JSON.parse(fs.readFileSync(path.join(__dirname,"sources.json"),"utf8"));
function pinnedText(key) {
  const [project, file] = key.split(":");
  const content = fs.readFileSync(path.join(project === "pi" ? piRoot : dshRoot,file));
  assert.equal(createHash("sha256").update(content).digest("hex"),pins[key],key);
  return content.toString();
}
const source = key => parse(pinnedText(key));
const lines = [];
function fn(name, params, type, expr) {
  lines.push("function " + name + "(" + params + "): " + type + " { return " + expr + "; }");
}
function lower(node, substitutions) {
  let text = node.getText();
  for (const [key,value] of Object.entries(substitutions)) {
    assert.ok(text.includes(key),key);
    text = text.replaceAll(key,value);
  }
  return text;
}
const ret = node => only(node,ts.isReturnStatement).expression;
const call = (node,name) => only(node,n => ts.isCallExpression(n) && n.expression.getText() === name);
const field = (obj,key) => obj.properties.find(p => p.name?.getText() === key).initializer;
const str = n => {assert.ok(ts.isStringLiteral(n)); return n.getText();};
const pi = file => source("pi:packages/" + file);
const dsh = file => source("dsh:packages/" + file);

const agent = pi("coding-agent/src/core/agent-session.ts");
const callable = decl(agent,"_getCallableTools").body.statements[0].expression.arguments[0];
const selection = ret(callable);
fn("piCallable","exposure: string, active: boolean","boolean",lower(selection,{"active.has(tool.name)":"active"}));
const settings = decl(pi("coding-agent/src/core/settings-manager.ts"), "loadFromStorage");
const early = settings.body.statements[0];
assert.equal(ret(early).getText(),"{}");
assert.ok(early.end < call(settings,"storage.withLock").pos);
fn("piSkipSettings","scope: string, projectTrusted: boolean","boolean",early.expression.getText());

function metadata(name, method, fields) {
  const mapper = only(method,n => ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && n.expression.name.text === "map");
  const obj = only(mapper.arguments[0],ts.isObjectLiteralExpression);
  assert.deepEqual(obj.properties.map(p => p.name.getText()),Object.keys(fields));
  const values = obj.properties.map(p => {
    const expression = (p.initializer ?? p.name).getText();
    assert.ok(expression === fields[p.name.getText()][0]);
    return fields[p.name.getText()][1];
  });
  fn(name,"key: string, tag: string, _secret: string","string[]","[" + values.join(", ") + "]");
}
const stores = pi("coding-agent/src/core/auth-storage.ts");
for (const [cls,name] of [["ReadOnlyAuthStorage","piReadOnlyInfo"],["AuthStorage","piStoredInfo"]]) {
  const owner = only(stores,n => ts.isClassDeclaration(n) && n.name?.text === cls);
  metadata(name,decl(owner,"list"),{providerId:["providerId","key"], type:["credential.type","tag"]});
}
const local = dsh("credentials/credentials-local/src/index.ts");
metadata("dshRecordInfo",decl(local,"listRecords"),{key:["parseCredentialKey(key)","key"],kind:["record.kind","tag"]});

const auth = dsh("account/deepseek-auth/src/index.ts");
const originGuard = only(only(auth,n => ts.isMethodDeclaration(n) && n.name.getText() === "candidate"),n => ts.isIfStatement(n) && n.expression.getText().includes("destination.origin !== deployment.origin"));
assert.equal(ret(originGuard).getText(),"[]");
fn("dshRefuseDestination","actual: string, deployment: string, user: string, password: string","boolean",
  lower(originGuard.expression,{"destination.origin":"actual","deployment.origin":"deployment","destination.username":"user","destination.password":"password"}));
const adapter = dsh("llm/llm-deepseek/src/adapter.ts");
const messages = only(adapter,n => ts.isCallExpression(n) && n.expression.getText() === "fetch" && n.arguments[0].getText().includes("/messages"));
fn("dshRedirect","","string",str(field(messages.arguments[1],"redirect")));
const token = pi("ai/src/auth/oauth/openai-chatgpt.ts");
const tokenFetch = call(decl(token,"requestToken"),"fetch");
assert.equal(tokenFetch.arguments[0].getText(),"TOKEN_URL");
fn("piTokenEndpoint","","string",str(decl(token,"TOKEN_URL").initializer));
fn("piRefreshPurpose","","string",str(field(only(decl(token,"refreshAccessToken"),ts.isObjectLiteralExpression),"grant_type")));

require("./extract-pi-oauth.cjs")({ts,token,decl,call,fn});

const presets = decl(dsh("interaction/permission-presets/src/index.ts"),"applyPermissionEvent");
const branches = only(presets,ts.isSwitchStatement).caseBlock.clauses;
assert.equal(ret(branches.at(-1)).getText(),"state");
const routes = branches.slice(0,-1).map(c => {
  const obj = ret(c);
  assert.equal(obj.properties[0].getText(),"...state");
  assert.equal(obj.properties.length,2);
  return "if (tag === " + str(c.expression) + ") return " + JSON.stringify(obj.properties[1].name.getText()) + ";";
});
lines.push("function dshChangedField(tag: string): string {",...routes,"return '';","}");
const tools = dsh("core/tools/src/index.ts");
const filter = only(decl(tools,"admits"),ts.isIfStatement);
assert.equal(ret(filter).getText(),"false");
fn("dshRejectFilter","hasAllow: boolean, allowed: boolean, hasDeny: boolean, denied: boolean","boolean",
  lower(filter.expression,{"filter.allow !== undefined":"hasAllow","filter.allow.has(name)":"allowed",
  "filter.deny !== undefined":"hasDeny","filter.deny.has(name)":"denied"}));
const view = only(tools,n => ts.isMethodDeclaration(n) && n.name.getText() === "view");
const inherit = only(view,n => ts.isIfStatement(n) && n.expression.getText().includes("layers.every"));
assert.equal(inherit.expression.getText(),"layers.every(layer => layer.admits(name))");
fn("dshInherited","layers: boolean[]","boolean","layers.every(layer => layer)");
const chainOf = decl(dsh("core/scope/src/index.ts"),"scopeChainOf");
assert.equal(chainOf.body.statements[1].getText(),"for (let cursor = key; cursor !== undefined; cursor = scopeParents.get(cursor)) chain.push(cursor)");
const store = dsh("core/scope/src/store.ts");
const gather = only(decl(store,"chainLayers"),ts.isForOfStatement);
assert.equal(gather.expression.getText(),"scopeChainOf(scope).reverse()");
assert.equal(call(gather,"this.scoped.get").arguments[0].getText(),"key");
const layersLoop = view.body.statements[3];
assert.equal(layersLoop.statement.statements[0].getText(),"if (layer === own) continue");
assert.equal(call(layersLoop,"inherited.set").arguments.map(a=>a.getText()).join(","),"name,registration");
const ownLayer = view.body.statements.at(-2);
assert.equal(ownLayer.expression.getText(),"own !== undefined");
assert.equal(call(ownLayer,"visible.set").arguments[1].getText(),"registration.definition");
assert.equal(call(ownLayer,"registrations.set").arguments[1].getText(),"registration");
const registry = dsh("preset/agent-preset-registry/src/index.ts");
const composeFrom = decl(registry,"composeFrom");
assert.equal(call(composeFrom,"this.generationFor").arguments[0].getText(),"parent");
assert.deepEqual(call(composeFrom,"this.join").arguments.map(a=>a.getText()),["ctx","key","generation"]);
assert.deepEqual(call(decl(registry,"join"),"bindScopeParent").arguments.map(a=>a.getText()),["key","generation.key"]);
assert.equal(call(decl(registry,"generationFor"),"this.generations.get").arguments[0].getText(),"parent");
const execLookup = decl(tools,"executable").body.statements;
assert.equal(execLookup[0].getText(),"if (toolSet !== undefined) return toolSet.view(scope).get(name)");
assert.equal(execLookup.at(-1).expression.getText(),"view.registrations.get(name)?.when === undefined ? view.visible.get(name) : undefined");
const access = dsh("api/remote-access/src/index.ts");
fn("dshSameResource","leftKind: string, leftId: string, rightKind: string, rightId: string","boolean",
  lower(ret(decl(access,"sameResource")),{"left.kind":"leftKind","left.id":"leftId","right.kind":"rightKind","right.id":"rightId"}));
const evaluate = decl(access,"evaluate");
const skip = only(evaluate,n => ts.isIfStatement(n) && ts.isContinueStatement(n.thenStatement));
fn("dshSkipBinding","same: boolean, actions: string[], action: string","boolean",
  lower(skip.expression,{"sameResource(binding.resource, resource)":"same","binding.role.actions":"actions"}));
const approvals = dsh("interaction/user-approval/src/index.ts");
const decide = decl(approvals,"decide");
const closed = only(decide,n => ts.isIfStatement(n) && n.expression.getText().includes("effectivePolicy"));
assert.ok(closed.end < call(decide,"this.ctx.waterfall").pos);
const norm = only(decide,ts.isConditionalExpression);
fn("dshNormalAnswer","outcome: string","string",lower(norm,{"OUTCOMES":decl(approvals,"OUTCOMES").initializer.getText()}));
fn("dshPolicyAnswer","policy: string, outcome: string","string",
  lower(closed.expression,{"this.effectivePolicy(session)":"policy"})+" ? "+str(ret(closed))+" : dshNormalAnswer(outcome)");

const approvalRequest = decl(approvals,"request");
const asks = approvalRequest.body.statements.filter(s => ts.isExpressionStatement(s) && s.expression.expression?.getText() === "session.append");
const [asked,decided] = asks.map(s => s.expression);
assert.equal(asked.arguments[0].text,"approval/asked"); assert.equal(decided.arguments[0].text,"approval/decided");
assert.equal(asked.arguments[1].properties[0].getText(),"id");
assert.equal(decided.arguments[1].properties[0].getText(),"id");
assert.ok(asked.end < call(approvalRequest,"this.decide").pos && call(approvalRequest,"this.decide").end <= decided.pos);
fn("dshAskPair","id: string","string[]","["+asked.arguments[1].properties[0].getText()+", "+decided.arguments[1].properties[0].getText()+"]");

const gate = dsh("core/tools/src/pipeline.ts");
const service = decl(gate,"serviceAsk");
const reply = only(service,ts.isSwitchStatement);
const accepted = reply.caseBlock.clauses.filter(ts.isCaseClause).filter(c => {
  const value = field(ret(c),"decision"); return ts.isObjectLiteralExpression(value) && field(value,"kind").text === "allow";
});
assert.equal(accepted.length,1);
fn("dshAllowsReply","answer: string","boolean","answer === "+str(accepted[0].expression));
const repair = dsh("core/session/src/repair.ts");
const row = call(only(repair,n => ts.isMethodDeclaration(n) && n.name.getText() === "results"),"results.push").arguments[0];
assert.equal(decl(repair,"started").initializer.getText(),"callSeq !== undefined");
const error = field(field(row,"data"),"error");
fn("dshRepairCode","started: boolean","string",error.condition.getText()+" ? "+
  str(decl(repair,field(error.whenTrue,"code").getText()).initializer)+" : "+
  str(decl(repair,field(error.whenFalse,"code").getText()).initializer));

const loop = pi("agent/src/agent-loop.ts");
require("./extract-approval-log.cjs")({dsh,decl,call,ts,only,write:s=>fs.writeFileSync(path.join(out,"ApprovalLogProgram.ts"),s)});
require("./extract-files.cjs")({dsh,decl,call,ts,field,write:s=>fs.writeFileSync(path.join(out,"FilesProgram.ts"),s)});
require("./extract-inference.cjs")({ts,dsh,decl,only,call,field,write:s=>fs.writeFileSync(path.join(out,"InferenceProgram.ts"),s)});
require("./extract-listing.cjs")({ts,dsh,decl,call,field,only,manifest:JSON.parse(pinnedText("dsh:packages/llm/llm/package.json")),
  write:s=>fs.writeFileSync(path.join(out,"CatalogProgram.ts"),s),
  data:s=>fs.writeFileSync(path.join(out,"CatalogData.lean"),s)});
require("./extract-pi-batch.cjs")({ts,loop,decl,only,field,call,
  write:s=>fs.writeFileSync(path.join(out,"PiBatchProgram.ts"),s),
  writeData:s=>fs.writeFileSync(path.join(out,"PiBatchData.lean"),s)});
const msg = ret(decl(loop,"createToolResultMessage"));
const end = call(decl(loop,"emitToolExecutionEnd"),"emit").arguments[0];
for (const [name,obj] of [["piResultId",msg],["piEndId",end]]) {
  fn(name,"id: string","string",lower(field(obj,"toolCallId"),{"finalized.toolCall.id":"id"}));
}

function trace(name, nodes) {
  const sorted = nodes.toSorted((a,b) => a[0].pos - b[0].pos);
  fn(name,"","string[]","["+sorted.map(pair => JSON.stringify(pair[1])).join(", ")+"]");
}
for (const [method,name] of [["executeToolCallsSequential","piSerialOrder"],["executeToolCallsParallel","piParallelOrder"]]) {
  const f = decl(loop,method);
  const start = only(f,n => ts.isCallExpression(n) && n.expression.getText() === "emit" && field(n.arguments[0],"type").text === "tool_execution_start");
  assert.ok(ts.isAwaitExpression(start.parent));
  const dispatch = call(f,"executePreparedToolCall");
  if (method.endsWith("Parallel")) {
    const job = only(f,n => ts.isArrowFunction(n) && n.pos < dispatch.pos && n.end >= dispatch.end);
    assert.equal(job.parent.expression.getText(),"finalizedCalls.push");
    assert.ok(call(f,"Promise.all").pos > job.end);
  }
  trace(name,[[start,"emitStart"],[dispatch,"dispatch"]]);
}
const batch = dsh("core/tools/src/batch.ts");
const start = decl(batch,"startCall");
trace("dshSlotOrder",[[call(start,"settlement.start"),"start"],[call(start,"pipeline.prepare"),"prepare"],[call(start,"pipeline.dispatch"),"dispatch"]]);
const emitted = call(decl(batch,"start"),"agent!.session.append");
fn("dshStartTag","","string",str(emitted.arguments[0]));
const transform = pi("ai/src/api/transform-messages.ts");
const pending = decl(transform,"closePendingToolCalls");
const orphan = only(pending,n => ts.isObjectLiteralExpression(n) && n.properties.some(p => p.name?.getText() === "isError"));
fn("piMissingText","","string",str(field(field(orphan,"content").elements[0],"text")));
fn("piMissingError","","boolean",field(orphan,"isError").getText());
const sessions = pi("coding-agent/src/core/session-manager.ts");
const branch = decl(sessions,"getBranch");
const walk = only(branch,ts.isWhileStatement);
assert.equal(walk.expression.getText(),"current");
assert.deepEqual(walk.statement.statements.map(s => s.getText()),[
  "path.push(current);",
  "current = current.parentId ? this.byId.get(current.parentId) : undefined;"
]);
assert.equal(decl(branch,"current").initializer.getText(),"startId ? this.byId.get(startId) : undefined");
assert.equal(decl(branch,"startId").initializer.getText(),"fromId ?? this.leafId");
assert.ok(call(branch,"path.reverse").pos >= walk.end);
assert.equal(ret(branch).getText(),"path");
const nextKey = walk.statement.statements[1].expression.right;
fn("piFollowParent","parent: string","boolean",lower(nextKey.condition,{"current.parentId":"parent"})+' !== ""');

const piBranchFile = decl(sessions,"createBranchedSession");
assert.equal(call(piBranchFile,"this.getBranch").arguments[0].getText(),"leafId");
const retained = only(piBranchFile,n => ts.isIfStatement(n) && n.expression.getText() === 'entry.type === "label"');
assert.equal(retained.thenStatement.statements.at(-1).getText(),"continue;");
fn("piSkipBranchRow","kind: string","boolean",lower(retained.expression,{"entry.type":"kind"}));
const piConversation = call(decl(sessions,"_hasConversation"),"this.fileEntries.some").arguments[0];
fn("piIsConversation","kind: string, role: string","boolean",lower(piConversation.body,{"e.type":"kind","e.message.role":"role"}));
const piVersion = decl(sessions,"CURRENT_SESSION_VERSION").initializer.getText();
fn("piFileVersion","","number",piVersion);
assert.equal(call(piBranchFile,"labelsToWrite.push").arguments[0].getText(),
  "{ targetId, label, timestamp: this.labelTimestampsById.get(targetId)! }");
assert.equal(decl(piBranchFile,"pathEntryIds").initializer.getText(),"new Set(pathWithoutLabels.map((e) => e.id))");
const branchFlush = only(piBranchFile,n => ts.isIfStatement(n) && n.expression.getText() === "this._hasConversation()");
assert.ok(call(branchFlush.thenStatement,"this._rewriteFile"));
assert.equal(call(piBranchFile,"pathWithoutLabels.push").arguments[0].whenFalse.getText(),"{ ...entry, parentId: pathParentId }");

const controller = dsh("api/session-controller/src/index.ts");
for (const [method, collection] of [["list","items"],["search","result.items"]]) {
  const select = call(decl(controller,method),collection+".filter");
  assert.equal(select.arguments[0].getText(),"item => this.ctx.remoteAccess.allows({ kind: 'session', id: item.sessionId })");
  assert.equal(field(ret(decl(controller,method)),"items"),select);
}
const accessCall = call(decl(controller,"list"),"this.ctx.remoteAccess.allows");
fn("dshSessionResource","id: string","string[]","["+str(field(accessCall.arguments[0],"kind"))+
  ", "+lower(field(accessCall.arguments[0],"id"),{"item.sessionId":"id"})+"]");

const gateway = dsh("api/gateway/src/index.ts");
const receive = decl(gateway,"receiveRemoteEventResult");
const available = receive.body.statements[1];
assert.equal(available.thenStatement.getText(),"return");
assert.equal(decl(receive,"pending").initializer.getText(),"this.pendingRemoteEvents.get(result.eventId)");
assert.equal(call(decl(gateway,"finishRemoteEvent"),"this.pendingRemoteEvents.delete").arguments[0].getText(),"pending.id");
for (const [method, continuation] of [["settleRemoteEvent","resolve"],["cancelRemoteEvent","reject"]]) {
  const finish = decl(gateway,method);
  assert.ok(call(finish,"this.finishRemoteEvent").end <= call(finish,"pending.source."+continuation).pos);
}
assert.equal(receive.modifiers.some(m => m.kind === ts.SyntaxKind.AsyncKeyword),false);
fn("dshIgnoreReply","pending: boolean, delivered: boolean","boolean",lower(available.expression,
  {"pending === undefined":"!pending","pending.deliveries.has(client)":"delivered"}));

const rpcResult = decl(gateway,"dispatchRpc").body.statements[0];
assert.equal(rpcResult.expression.getText(),"endpoint === REMOTE_EVENT_RESULT_ENDPOINT");
const checks = rpcResult.thenStatement.statements[0].tryBlock.statements;
assert.deepEqual(checks.slice(0,2).map(s=>s.expression.expression.getText()),["assertPeerLive","requireInteractions"]);
assert.equal(decl(gateway,"assertPeerLive").body.statements[0].expression.getText(),"peer.signal.aborted");
fn("replyInteractionDenied","mode: string","boolean",lower(decl(gateway,"requireInteractions").body.statements[0].expression,{"peer.interactions":"mode"}));
fn("replyPrincipalDenied","kind: string","boolean",lower(checks[2].expression,{"peer.principal.kind":"kind"}));
assert.equal(checks[4].declarationList.declarations[0].initializer.getText(),"this.remoteEventClients.get(result.clientId)");
assert.deepEqual(checks.slice(5,7).map(s=>s.expression.getText()),["client === undefined","client.peer !== peer"]);
assert.equal(checks[7].expression.getText(),"this.receiveRemoteEventResult(client, result)");
assert.equal(receive.body.statements[2].expression.getText(),"this.removeRemoteEventDelivery(pending, client)");
const replyBranches = receive.body.statements[3];
assert.deepEqual([replyBranches.expression,replyBranches.elseStatement.expression,
  replyBranches.elseStatement.elseStatement.expression].map(e=>e.getText()),
  ["result.outcome.kind === 'result'","result.outcome.kind === 'rejected'","pending.deliveries.size === 0"]);
assert.equal(call(replyBranches,"this.cancelRemoteEvent").arguments[0].getText(),"pending");
assert.equal(decl(gateway,"removeRemoteEventDelivery").body.statements[0].getText(),"pending.deliveries.delete(client)");

const child = dsh("subagent/subagent/src/child-agent.ts");
const delegated = field(ret(decl(child,"captureDelegatedPolicyOverrides")),"approvalPolicy");
assert.equal(delegated.condition.getText(),"parent.ctx.get('approval') === undefined");
assert.equal(delegated.whenTrue.getText(),"undefined");
fn("dshChildApproval","service: boolean","string", "!service ? '' : "+str(delegated.whenFalse));
const seededPolicy = only(decl(child,"appendDelegatedPolicyOverrides"),n => ts.isIfStatement(n)
  && n.expression.getText() === "overrides.approvalPolicy !== undefined");
const seeded = call(seededPolicy,"childSession.append");
assert.equal(seeded.arguments[0].text,"approval/policy");
assert.equal(field(seeded.arguments[1],"policy").getText(),"overrides.approvalPolicy");

const capture = decl(child,"captureDelegatedPolicyOverrides");
assert.equal(call(capture,"parent.ctx.get('permissionPresets')?.current").arguments[0].getText(),"parent.session");
const fields = ret(capture);
assert.deepEqual(fields.properties.map(p=>p.name.getText()),["permissionPreset","sandboxMode","approvalPolicy"]);
const inheritable = field(fields,"permissionPreset");
assert.equal(inheritable.whenTrue.getText(),"preset");
assert.equal(inheritable.whenFalse.getText(),"undefined");
fn("delegatedPresetAllowed","preset: string","boolean",inheritable.condition.getText());
assert.equal(field(fields,"sandboxMode").getText(),"parent.ctx.get('sandboxPolicy')?.overrideOf(parent.session)");
const delegationWrites = decl(child,"appendDelegatedPolicyOverrides").body.statements;
assert.deepEqual(delegationWrites.map(s=>s.expression.getText()),["sandboxMode","approvalPolicy","permissionPreset"]
  .map(k=>"overrides."+k+" !== undefined"));
assert.deepEqual(delegationWrites.map(s=>call(s,"childSession.append").arguments.map(a=>a.getText())),[
  ["'sandbox/mode'","{ mode: overrides.sandboxMode, source: 'delegation' }"],
  ["'approval/policy'","{ policy: overrides.approvalPolicy, source: 'delegation' }"],
  ["'permission/preset'","{ preset: overrides.permissionPreset }"]
]);
const manager = dsh("subagent/subagent/src/manager.ts");
const startup = decl(manager,"startLocalNamed");
const captureCall = call(startup,"captureDelegatedPolicyOverrides");
const callback = call(startup,"this.trackStartup").arguments[2];
const firstAwait = [];
function findAwaits(n) { if(ts.isAwaitExpression(n)) firstAwait.push(n.pos); ts.forEachChild(n,findAwaits); }
findAwaits(callback.body);
assert.ok(captureCall.end < Math.min(...firstAwait));
assert.equal(captureCall.arguments[0].getText(),"parent");
assert.ok(field(call(startup,"this.materialize").arguments[0],"create").properties
  .some(p=>ts.isShorthandPropertyAssignment(p) && p.name.text === "delegatedPolicies"));
const setup = decl(decl(manager,"materializeTracked"),"setup");
const inject = call(setup,"appendDelegatedPolicyOverrides");
assert.deepEqual(inject.arguments.map(a=>a.getText()),["child.session","create.delegatedPolicies"]);
assert.equal(inject.parent.parent.parent.expression.getText(),"create !== undefined");

const kinds = call(decl(auth,"candidates"),"this.order(request).filter");
assert.equal(kinds.arguments[0].getText(),"kind => request.accepts.includes(kind)");
fn("dshAcceptedKinds","order: string[], accepts: string[]","string[]",
  "order.filter("+lower(kinds.arguments[0],{"request.accepts":"accepts"})+")");
const mask = decl(local,"maskCredential");
assert.deepEqual(mask.body.statements.slice(0,3).map(s => s.getText()),[
  "const chars = Array.from(value)",
  "const providerEnd = chars.findIndex(char => char === '-' || char === '_') + 1",
  "const hidden = chars.length - providerEnd - 5 - 4"
]);
const preview = ret(mask);
assert.equal(preview.whenTrue.getText(),"'•'.repeat(chars.length)");
assert.equal(preview.whenFalse.templateSpans.map(s => s.expression.getText()).join(","),
  "chars.slice(0, providerEnd + 5).join(''),'•'.repeat(hidden),chars.slice(-4).join('')");
fn("dshPreviewVisible","size: number, providerEnd: number","boolean",
  "!("+lower(preview.condition,{"hidden":lower(decl(mask,"hidden").initializer,{"chars.length":"size"})})+")");
// Retain the branch ordering of the remote policy scan. "none" represents an
// absent condition, "throw" represents a caught exception from a present one.
const scan = only(evaluate,ts.isForOfStatement);
const steps = scan.statement.statements;
assert.equal(skip,steps[0]);
assert.equal(steps[1].expression.getText(),"binding.condition === undefined");
assert.equal(ret(steps[1]).getText(),"ALLOWED");
assert.ok(ts.isTryStatement(steps[3]));
assert.equal(ret(steps[3].catchClause).getText(),"FAILED");
assert.equal(ret(steps[4]).getText(),"ALLOWED");
assert.equal(steps[4].expression.getText(),"decision.kind === 'allow'");
assert.equal(field(evaluate.body.statements.at(-1).expression,"kind").text,"refuse");
fn("dshBindingStep","skip: boolean, hasCondition: boolean, threw: boolean, decision: string","string",
  "skip ? 'continue' : !hasCondition ? 'allow' : threw ? 'fail' : "+
  lower(steps[4].expression,{"decision.kind":"decision"})+" ? 'allow' : 'continue'");

const ready = decl(batch,"commitReady");
const committed = call(ready,"settlement.commit");
assert.equal(decl(ready,"call").initializer.getText(),"group[committed]");
assert.equal(decl(ready,"slot").initializer.getText(),"slots[committed]");
assert.equal(committed.arguments[2].getText(),"callSeqs[committed]");
assert.equal(call(start,"settlement.start").parent.left.getText(),"callSeqs[index]");
assert.equal(decl(start,"call").initializer.getText(),"group[index]!");
const resultAppend = call(decl(batch,"commit"),"agent!.session.append");
assert.equal(field(resultAppend.arguments[2],"sourceEventSeqs").getText(),"[callSeq!]");
assert.equal(call(decl(batch,"skip"),"this.commit").arguments[2].getText(),"this.start(block)");
fn("dshResultSources","callSeq: number","number[]",
  lower(field(resultAppend.arguments[2],"sourceEventSeqs"),{"callSeq!":"callSeq"}));

// Specialize resolveProjectTrusted to a stock launch with protected local
// resources, no override and no extension decision. Keep store/UI inputs free.
const trust = decl(pi("coding-agent/src/core/project-trust.ts"),"resolveProjectTrusted");
const trustDefault = only(pi("coding-agent/src/core/settings-defaults.ts"),n =>
  ts.isPropertyAssignment(n) && n.name.getText() === "defaultProjectTrust");
assert.equal(trustDefault.initializer.text,"ask");
const t = trust.body.statements;
assert.equal(t[0].expression.getText(),"options.trustOverride !== undefined");
assert.equal(t[1].expression.getText(),"!hasTrustRequiringProjectResources(options.cwd)");
assert.equal(t[2].expression.getText(),"options.extensionsResult");
assert.equal(decl(trust,"decision").initializer.getText(),"options.trustStore.get(options.cwd)");
assert.equal(t[4].expression.getText(),"decision !== null");
assert.equal(ret(t[4]).getText(),"decision");
assert.equal(t[5].expression.getText(),"options.defaultProjectTrust ?? SETTINGS_DEFAULTS.defaultProjectTrust");
assert.equal(t[5].caseBlock.clauses.at(-1).expression.text,"ask");
assert.ok(ts.isBreakStatement(t[5].caseBlock.clauses.at(-1).statements[0]));
assert.equal(t[6].expression.getText(),"!options.projectTrustContext.hasUI");
assert.equal(ret(t[6]).getText(),"false");
assert.equal(decl(trust,"selected").initializer.getText(),"await selectProjectTrustOption(options.cwd, options.projectTrustContext)");
assert.equal(t[8].expression.getText(),"selected !== undefined");
assert.equal(ret(t[8]).getText(),"selected.trusted");
assert.equal(t.at(-1).getText(),"return false;");
fn("piStockTrust","saved: boolean, decision: boolean, hasUI: boolean, selected: boolean, uiTrust: boolean","boolean",
   "saved ? "+ret(t[4]).getText()+" : !hasUI ? "+ret(t[6]).getText()+" : selected ? "+
   lower(ret(t[8]),{"selected.trusted":"uiTrust"})+" : false");

const guardMissing = only(pending,n => ts.isIfStatement(n) && n.expression.getText().includes("existingToolResultIds.has"));
assert.ok(orphan.pos >= guardMissing.thenStatement.pos && orphan.end <= guardMissing.thenStatement.end);
fn("piReportMissing","id: string, existing: string[]","boolean",
  lower(guardMissing.expression,{"existingToolResultIds.has(tc.id)":"existing.includes(id)"}));

const remoteDecision = decl(access,"decide");
const privileged = remoteDecision.body.statements[1];
assert.equal(ret(privileged).getText(),"ALLOW");
fn("dshRemoteException","owner: boolean, action: string","boolean",lower(privileged.expression,{
  "principal.kind === 'owner'":"owner","FOLLOW_ACTION":str(decl(access,"FOLLOW_ACTION").initializer)
}));
const resourcesLoop = only(remoteDecision,ts.isForOfStatement);
assert.equal(resourcesLoop.expression.getText(),"request.resources");
assert.equal(call(resourcesLoop,"this.evaluate").arguments.map(n=>n.getText()).join(","),
  "entry,bindings,action,resource,request.args");
const resolution = only(resourcesLoop,ts.isSwitchStatement);
assert.deepEqual(resolution.caseBlock.clauses.slice(0,3).map(c=>[c.expression.text,c.statements[0].getText()]),[
  ["allow","continue"],["failed","return POLICY_FAILED"],["refuse","return evaluation.refusal ?? this.explain(entry, request)"]
]);
assert.equal(remoteDecision.body.statements.at(-1).getText(),"return ALLOW");
assert.equal(ret(remoteDecision.body.statements[3]).getText(),"NO_ALLOW");
assert.equal(ret(remoteDecision.body.statements[5]).getText(),"POLICY_FAILED");
const allows = decl(access,"allows");
const bypass = allows.body.statements[2];
assert.equal(ret(bypass).getText(),"true");
fn("dshRowBypass","inCall: boolean, hasNonOwner: boolean","boolean",lower(bypass.expression,{
  "invocation === undefined":"!inCall","principal === undefined":"!hasNonOwner"
}));
assert.equal(ret(allows.body.statements[5]).getText(),"false");
assert.equal(allows.body.statements.at(-1).expression.getText(),
  "bindings !== undefined && this.evaluate(entry, bindings, action, resource, undefined).kind === 'allow'");
const pr = decl(dsh("typert/protocol/src/principal.ts"),"principalOf");
assert.equal(ret(pr).getText(),"principal?.kind === 'owner' ? undefined : principal");
const preparation = decl(gateway,"prepareInvocation");
const guard = only(preparation,n=>ts.isIfStatement(n) && n.expression.getText() === "request.peer.principal.kind !== 'owner'");
const accessDecision = decl(guard,"decision").initializer;
assert.equal(accessDecision.condition.getText(),"resources === undefined");
assert.equal(field(accessDecision.whenTrue,"kind").text,"deny");
assert.equal(accessDecision.whenFalse.expression.getText(),"this.ctx.remoteAccess.decide");
const requestObject = accessDecision.whenFalse.arguments[0];
assert.equal(field(requestObject,"principal").getText(),"request.peer.principal");
assert.equal(field(requestObject,"args").getText(),"validated");
assert.equal(field(requestObject,"action").getText(),"`${descriptor.namespace}/${descriptor.method}`");
assert.equal(guard.thenStatement.statements.at(-1).expression.getText(),"decision.kind === 'deny'");
only(guard.thenStatement.statements.at(-1),ts.isThrowStatement);
assert.ok(guard.end <= call(preparation,"this.resolveReceiverContext").pos);
for (const f of ["invoke","openStream"]) {
  const method = decl(gateway,f);
  assert.ok(ts.isAwaitExpression(call(method,"this.prepareInvocation").parent));
}
const resolve = dsh("api/gateway/src/access.ts");
const rawCall = decl(resolve,"callResources");
assert.equal(rawCall.body.statements.at(-1).expression.getText(),"resources.length === 0 ? GLOBAL : resources");
assert.equal(ret(only(rawCall,n=>ts.isIfStatement(n) && n.expression.getText().startsWith("!collect"))).getText(),"undefined");
const rawEvent = decl(resolve,"eventResources");
assert.equal(ret(rawEvent.body.statements[1]).getText(),"GLOBAL");
const collect = decl(resolve,"collect");
assert.equal(collect.body.statements[0].expression.getText(),"ids === 'invalid'");
assert.equal(only(only(collect,ts.isForOfStatement),ts.isIfStatement).expression.getText(),
  "typeof id !== 'string' || id.length === 0");

const constructor = only(controller,n => ts.isConstructorDeclaration(n) &&
  n.body?.statements.some(s=>s.getText().includes("super(ctx, 'sessionController'")));
const namespace = call(constructor,"super").arguments[2];
assert.equal(field(namespace,"namespace").text,"session");
assert.equal(ret(decl(controller,"search")).properties[0].getText(),"...result");
const sourcesLoop = rawCall.body.statements.filter(ts.isForOfStatement);
assert.deepEqual(sourcesLoop.slice(0,3).map(s=>s.expression.getText()),[
  "typert.resources.entries()","lookupResources(typert, descriptor, args)","Object.entries(readers ?? {})"
]);
assert.deepEqual(sourcesLoop.slice(0,3).map(s=>call(s,"sources.set").arguments[0].getText()),
  ["declaration.kind","kind","kind"]);
assert.equal(ret(decl(resolve,"read").body.statements.at(-2).thenStatement).getText(),"[value]");
// Preserve the priority of an already-cancelled question, the service-level
// never policy, and the two possible first settlements of the native Promise.
const initialAbort = decide.body.statements[1];
assert.equal(initialAbort.expression.getText(),"signal?.aborted");
assert.equal(ret(initialAbort).text,"cancelled");
assert.equal(decide.body.statements[2],closed);
const timeoutFree = decl(decide,"onAbort");
assert.equal(call(timeoutFree,"resolve").arguments[0].text,"cancelled");
const answerWins = call(decide,"answer.then").arguments[0];
assert.equal(call(answerWins,"resolve").arguments[0].getText(),"outcome");
const denialBranches = service.body.statements.filter(ts.isIfStatement);
assert.deepEqual(denialBranches.map(s=>s.expression.getText()),["approval === undefined","exec.agent === undefined"]);
for (const branch of denialBranches) assert.equal(field(ret(branch),"decision").expression.getText(),"approvalDenial");
const creation = decl(gate,"prepare").body.statements;
assert.equal(creation[1].expression.getText(),"created.kind !== 'ready'");
assert.equal(ret(creation[1]).getText(),"created");
assert.equal(creation[3].expression.getText(),"this.callerCancelled(exec)");
assert.equal(field(ret(creation[3]),"kind").text,"final-result");
const runtimeStore = decl(pi("coding-agent/src/core/runtime-credentials.ts"),"list");
const overrides = only(runtimeStore,ts.isForOfStatement);
assert.equal(overrides.expression.getText(),"this.overrides.keys()");
assert.equal(call(overrides,"entries.set").arguments[1].getText(),'{ providerId, type: "api_key" }');
assert.equal(ret(runtimeStore).getText(),"[...entries.values()]");
const credentialController = dsh("api/settings-controller/src/credentials.ts");
const described = decl(credentialController,"describe");
assert.equal(ret(described).getText(),"Object.fromEntries(entries)");
const projected = call(described,"projectCredentialInfo");
assert.equal(projected.arguments[0].getText(),"await credentials.describe(key)");
const publicInfo = ret(decl(credentialController,"projectCredentialInfo"));
assert.deepEqual(publicInfo.properties.map(p=>p.getText()),[
  "configured: info.configured","...info.source === undefined ? {} : { source: info.source }",
  "writable: info.writable","...info.masked === undefined ? {} : { masked: info.masked }"
]);
const localDescription = decl(local,"describe").body.statements;
assert.equal(localDescription[0].declarationList.declarations[0].initializer.getText(),"this.values.get(ref)");
assert.deepEqual([1,2,4].map(i=>localDescription[i].expression.getText()),
  ["stored !== undefined","this.inherited(ref) !== undefined","fallback !== undefined"]);
assert.equal(call(localDescription[1],"maskCredential").arguments[0].getText(),"stored");
const writer = dsh("session/session-persistence-jsonl/src/storage.ts");
const publish = decl(writer,"enqueueLive");
assert.equal(publish.body.statements[0].getText(),"this.buffered.push(structuredClone(event))");
assert.ok(call(publish,"setTimeout").arguments[0].getText().includes("this.drainLive().catch"));
const drain = decl(writer,"drainBuffered");
assert.equal(decl(drain,"batch").initializer.getText(),"this.buffered.splice(0)");
assert.equal(call(drain,"this.persistContiguous").arguments[0].getText(),"materializeAppendBatch(batch)");
const failedBatch = only(drain,ts.isCatchClause).block.statements;
assert.equal(failedBatch[0].getText(),"this.buffered = batch.concat(this.buffered)");
assert.equal(failedBatch.at(-1).getText(),"throw error");
const persist = decl(writer,"persistContiguous");
const appendBatch = only(persist,n=>ts.isCallExpression(n) && n.expression.getText() === "this.storage.persistBatch"
  && n.arguments[1].getText() === "batch");
assert.ok(ts.isAwaitExpression(appendBatch.parent));
assert.ok(appendBatch.end < only(persist,n=>ts.isBinaryExpression(n) && n.getText() === "this.state.cursor += batch.length").pos);
const storageContract = dsh("session/session-persistence/src/storage-contract.ts");
assert.equal(call(decl(storageContract,"materializeAppendBatch"),"snapshotJsonValue").arguments[0].getText(),"events");
const sessionCommit = decl(dsh("core/session/src/index.ts"),"commit");
assert.ok(call(sessionCommit,"this.log.push").end <= call(sessionCommit,"invokeContainedSessionObservers").pos);
const writerHook = only(writer,n=>ts.isCallExpression(n) && n.expression.getText() === "ctx.on" &&
  n.arguments[0].text === "session/event");
assert.equal(call(writerHook,"writers.get(session.id)?.enqueueLive").arguments[0].getText(),"event");
const drainHook = only(writer,n=>ts.isCallExpression(n) && n.expression.getText() === "ctx.on" &&
  n.arguments[0].text === "session/flush");
assert.ok(call(drainHook,"writer.drainLive").end <= call(drainHook,"writer.flush").pos);
// Only compare already resolved policy values. Nullish defaults are supplied
// by the caller from the same session projection and deployment configuration.
// The pinned bundle uses a single flat block of three-line YAML entries.
// Refuse other shapes so the fixture cannot silently use a guessed catalog.
const base = pinnedText("dsh:packages/bundle/base/cordis.patch.yml");
const block = base.match(/^    - id: permission\n      name: '@deepseek-ai\/dsh-permission-presets'\n      config:\n        presets:\n((?:          [^\n]+\n)+)/m);
assert.ok(block, "default permission table");
const rows = [...block[1].matchAll(/^          ([\w-]+):\n            sandbox: ([\w-]+)\n            approval: ([\w-]+)\n/gm)];
assert.equal(rows.map(row=>row[0]).join(""),block[1]);
const stock = Object.fromEntries(rows.map(([,name,sandbox,approval])=>[name,{sandbox,approval}]));
assert.equal(Object.keys(stock).length,rows.length);
fs.writeFileSync(path.join(out,"stock-presets.json"),JSON.stringify(stock));
const presetService = dsh("interaction/permission-presets/src/index.ts");
const applyPreset = decl(presetService,"apply");
const knobUpdate = decl(applyPreset,"updateKnobs").initializer.body.statements;
for (const [i,name,key,fallback] of [
  [0,"presetSandboxChanged","sandbox","this.ctx.shell.sandboxMode"],
  [1,"presetApprovalChanged","approval","this.ctx.approval.config.policy ?? 'ask'"]
]) {
  const cond = knobUpdate[i].expression;
  fn(name,"target: string, effective: string","boolean",lower(cond,{
    ["spec."+key]:"target",["(knobs."+key+" ?? "+fallback+")"]:"effective"
  }));
}
const changeName = only(applyPreset,n=>ts.isIfStatement(n) && n.expression.getText() === "current !== name");
fn("presetNameChanged","current: string, name: string","boolean",changeName.expression.getText());
assert.deepEqual(applyPreset.body.statements.slice(0,2).map(s=>s.getText()),
  ["const spec = this.resolve(name)","if (name === AUTO_PRESET) this.autoAdmit?.()"]);
assert.equal(call(changeName,"session.append").arguments[0].text,"permission/preset");
assert.ok(changeName.end <= call(applyPreset,"updateKnobs").pos);
assert.equal(call(knobUpdate[0],"setSandboxMode").arguments.map(n=>n.getText()).join(","),"session,spec.sandbox");
assert.equal(call(knobUpdate[1],"setApproval").arguments[0].getText(),"spec.approval");
const switchPreset = decl(presetService,"switchPreset");
assert.equal(call(switchPreset,"this.callSession").arguments[0].getText(),"request.sessionId");
assert.equal(call(switchPreset,"this.apply").arguments[1].getText(),"request.preset");
assert.equal(call(decl(presetService,"callSession"),"this.ctx.sessions.get").arguments[0].getText(),"sessionId");
assert.equal(call(decl(presetService,"setPreset"),"setApprovalPolicy").arguments.map(n=>n.getText()).join(","),"session,policy");
const modeSetter = decl(dsh("sandbox/sandbox-policy/src/session-mode.ts"),"setSandboxMode");
assert.equal(call(modeSetter,"session.append").arguments[0].text,"sandbox/mode");
assert.equal(call(decl(approvals,"setApprovalPolicy"),"session.append").arguments[0].text,"approval/policy");
const resolver = decl(dsh("api/session-controller/src/session-resource.ts"),"resolveSessionResource");
assert.ok(resolver.body.statements.some(s=>ts.isForOfStatement(s) &&
  s.getText().includes("return request.sessionId ??")));
const rc = call(controller,"ctx.typert.resources.register");
assert.equal(rc.arguments[0].text,"session");
assert.equal(field(rc.arguments[1],"resolve").getText(),"resolveSessionResource");

// Default Web profile. Extract the real SQLite gate and the metadata-only return.
const webProfile = pinnedText("dsh:packages/bundle/web-app/cordis.patch.yml");
const openAt = webProfile.match(/^- id: session-query-sqlite\n  config:\n    path: ':memory:'\n    openAt: ([\w-]+)$/m);
assert.ok(openAt,"stock web search configuration");
fn("webSearchOpenAt","","string",JSON.stringify(openAt[1]));
const sqlite = dsh("session-query/session-query-sqlite/src/index.ts");
const providerSearch = decl(sqlite,"searchSessions");
assert.equal(providerSearch.body.statements[0].getText(),"this._assertSearchEnabled()");
const enabled = decl(sqlite,"_assertSearchEnabled");
assert.equal(enabled.body.statements.length,2);
fn("sqliteSearchEnabled","openAt: string","boolean",lower(enabled.body.statements[0].expression,{"this.config.openAt":"openAt"}));
assert.ok(ts.isReturnStatement(enabled.body.statements[0].thenStatement));
assert.equal(enabled.body.statements[1].expression.arguments[1].text,"SESSION_QUERY_SEARCH_DISABLED");
const listSearch = decl(dsh("api/session-controller/src/list.ts"),"search");
assert.equal(decl(listSearch,"visibleIds").initializer.arguments[0].getText().replace(/\s+/g,""),
  "visible.filter(record=>record.header.cwd!==undefined).map(record=>record.header.id)");
const emptyList = only(listSearch,n=>ts.isIfStatement(n) && n.expression.getText()==="visibleIds.size === 0");
assert.equal(ret(emptyList).getText(),"{ items: [], hasMore: false }");
assert.ok(emptyList.end < call(listSearch,"provider.searchSessions").pos);
assert.ok(listSearch.body.getText().includes("throw new RemoteError('gateway/internal', `session search failed: ${String(error)}`, {})"));

const exportsApi = dsh("session-query/session-log-export/src/index.ts");
const markdown = decl(exportsApi,"sessionMarkdownResponse");
assert.equal(call(markdown,"new URL(request.url).searchParams.get").arguments[0].text,"sessionId");
const tryRead = only(markdown,ts.isTryStatement);
const readLog = call(tryRead,"sessionQuery.readSession");
const readStat = call(tryRead,"ctx.get('sessionPersistence')?.stat");
assert.equal(readLog.arguments[0].getText(),"sessionId");
assert.equal(readStat.arguments[0].getText(),"sessionId");
assert.deepEqual(call(tryRead,"formatSessionMarkdown").arguments.map(a=>a.getText()),["snapshot.events","metadata?.location?.path"]);
assert.ok(readLog.end < readStat.pos && readStat.end < call(tryRead,"formatSessionMarkdown").pos);
const responses=[];
function responseLiterals(n) {
  if(ts.isNewExpression(n) && n.expression.getText()==="Response" && ts.isStringLiteral(n.arguments[0]))
    responses.push([n.arguments[0],field(n.arguments[1],"status").getText()]);
  ts.forEachChild(n,responseLiterals);
}
responseLiterals(markdown);
assert.deepEqual(responses.map(row=>row[1]),["400","500","404","500"]);
for(const [i,key] of ["Invalid","Unavailable","Absent","Failed"].entries()) {
  fn("markdown"+key,"","string",str(responses[i][0]));
}
fn("markdownNotFound","isError: boolean, hasCode: boolean, code: string","boolean",
  lower(ret(decl(exportsApi,"isSessionNotFound")),{"error instanceof Error":"isError","'code' in error":"hasCode","error.code":"code"}));
const formatter = dsh("session-query/session-log-export/src/markdown.ts");
assert.deepEqual(decl(formatter,"formatSessionMarkdown").parameters.map(p=>p.name.getText()),["events","sourcePath"]);
const zipRoute = decl(exportsApi,"sessionLogExportResponse");
const streamZip = call(zipRoute,"streamSessionLogZip");
assert.deepEqual(streamZip.arguments.slice(1,3).map(a=>a.getText()),["rootContent","sessionId"]);
fn("zipWithDescendants","flag: string","boolean",lower(streamZip.arguments[3],{descendantsValue:"flag"}));
const scopeCheck = zipRoute.body.statements.find(s=>ts.isIfStatement(s));
assert.equal(scopeCheck.thenStatement.statements[0].expression.arguments[1].getText(),"{ status: 400 }");
fn("zipInvalidQuery","missingId: boolean, id: string, hasFlag: boolean, flag: string","boolean",
  lower(scopeCheck.expression,{"sessionIdValue === undefined":"missingId","sessionIdValue.length === 0":'id === ""',
    "descendantsValue !== undefined":"hasFlag","descendantsValue":"flag"}));
const zipArchive = dsh("session-query/session-log-export/src/archive.ts");
const zipEntries = decl(zipArchive,"sessionLogZipEntries");
const subtree = decl(zipEntries,"collect").initializer;
assert.deepEqual(subtree.body.statements[0].statement.statements.slice(1,6).map(s=>s.getText()),[
  "const id = node.session.header.id","if (seen.has(id)) continue","seen.add(id)",
  "await flushLiveSessionLog(deps, id, signal)","const content = await readSessionLogText(deps.sessionPersistence, id, signal)"
]);
assert.equal(subtree.body.statements[0].statement.statements.at(-1).expression.getText(),"yield* collect(node.descendants)");
assert.deepEqual(call(zipEntries,"deps.sessionQuery.traceSession").arguments.map(n=>n.getText()),["sessionId","signal"]);
const tracer = dsh("session-query/session-query/src/tracing.ts");
const zipTrace = decl(tracer,"traceSession");
assert.equal(call(zipTrace,"buildDescendants").arguments[0].getText(),"childrenByParent");
assert.equal(call(zipTrace,"childrenByParent.set").arguments[0].getText(),"parent");
assert.equal(call(zipTrace,"children.sort").arguments[0].getText(),"(a, b) => a.header.createdAt - b.header.createdAt || a.header.id.localeCompare(b.header.id)");
const treeBuilder = decl(tracer,"buildDescendants");
assert.equal(call(treeBuilder,"childrenByParent.get").arguments[0].getText(),"frame.sessionId");
assert.equal(call(treeBuilder,"frame.descendants.push").arguments[0].getText(),"node");
const apiTrace = decl(dsh("session-query/session-query/src/index.ts"),"traceSession");
assert.deepEqual(call(apiTrace,"tracing.traceSession").arguments.map(a=>a.getText()),["records","sessionId"]);

// The switch groups fall-through labels; derive the tag-to-field rule from
// each source arm and reject unfamiliar shapes before emitting pure code.
const attachmentEvent = decl(zipArchive,"collectEventAttachmentRefs");
const arms = only(attachmentEvent,ts.isSwitchStatement).caseBlock.clauses;
let fallthrough = [];
const carrierRules = [];
for (const arm of arms) {
  if (ts.isDefaultClause(arm)) { assert.equal(arm.statements[0].getText(),"return"); continue; }
  fallthrough.push(arm.expression.text);
  if (!arm.statements.length) continue;
  const body=arm.statements.map(s=>s.getText()).join(" ");
  let rule;
  if (body === "collectAttachmentRefs(carrier.content, images, files) return") rule="content";
  else if (body === "collectAttachmentRefs(carrier.message?.content, images, files) return") rule="message";
  else if (body.includes("carrier.inserted") && body.includes("of messages as readonly unknown[]")) rule="inserted";
  else if (body === "collectAttachmentRefs(carrier.summary, images, files) collectAttachmentRefs(carrier.rawOutput, images, files) return") rule="summary";
  else if (body === "collectAttachmentRefs(carrier.message?.content, images, files) break") rule="message-stream";
  else if (body === "break") rule="stream";
  else throw Error("unsupported attachment field selection: "+body);
  for(const tag of fallthrough) carrierRules.push([tag,rule]);
  fallthrough=[];
}
assert.equal(fallthrough.length,0);
fn("zipCarrier","tag: string","string",carrierRules.map(([t,r])=>"tag === "+JSON.stringify(t)+" ? "+JSON.stringify(r)+" : ").join("")+'"none"');
const streamCondition = only(attachmentEvent,n=>ts.isIfStatement(n)&&n.expression.getText().startsWith("record.type ==="));
fn("zipCompletedBlock","tag: string, chunk: string","boolean",lower(streamCondition.expression,{"record.type":"tag","record.chunk?.type":"chunk"}));
assert.deepEqual(call(decl(zipArchive,"collectAttachmentRefs"),"images.set").arguments.map(n=>n.getText()),["String(ref.attachmentId)","ref"]);
assert.deepEqual(call(decl(zipArchive,"collectAttachmentRefs"),"files.set").arguments.map(n=>n.getText()),
  ['`\${String(ref.attachmentId)}\\u0000\${ref.name}`',"ref"]);
const commands = dsh("api/session-controller/src/commands.ts");
const fork = decl(commands,"fork");
assert.equal(call(fork,"this.ctx.sessionQuery.observeSession").arguments[0].getText(),"request.sessionId");
assert.deepEqual(call(fork,"buildForkSeed").arguments.map(a=>a.getText()),["source.events","boundary"]);
const createFork = call(fork,"this.ctx.agents.create").arguments[0];
assert.equal(field(field(createFork,"parentSource"),"sessionId").getText(),"request.sessionId");
assert.equal(field(createFork,"inheritedEventCount").getText(),"SessionLogOffset(boundary + 1)");
assert.equal(call(fork,"this.agents.presetForObservation").arguments[0].getText(),"source");
assert.equal(decl(dsh("api/session-controller/src/agent.ts"),"presetForObservation").body.statements.at(-1).expression.getText(),
  "observation.projections.values.agentPreset ?? undefined");
const cut = decl(commands,"latestCompletedPrefixBoundary");
assert.equal(call(cut,"events.findLast").arguments[0].getText(),"event => event.type === 'turn/end'");
const cutLoop = only(cut,ts.isForOfStatement);
fn("forkStopsTail","tag: string, op: string","boolean",lower(cutLoop.statement.statements[0].expression,
  {"next.type":"tag","next.surfaceOp":"op"}));
const forkSeed = decl(dsh("core/session/src/fork.ts"),"buildForkSeed");
assert.deepEqual(call(forkSeed,"events.slice").arguments.map(a=>a.getText()),["0","boundary + 1"]);
assert.deepEqual(call(forkSeed,"openTurnClosers").arguments.map(a=>a.getText()),["prefix","{ kind: 'forked' }"]);
const seedMarker = call(forkSeed,"prefix.push").arguments[0];
assert.equal(field(seedMarker,"time").getText(),"events[boundary]!.time");
const repairSrc = dsh("core/session/src/repair.ts");
const forkText = field(only(decl(repairSrc,"CLOSER_TEXT"),n=>ts.isObjectLiteralExpression(n) && n.properties.some(p=>p.name?.getText()==="forked")),"forked");
for(const [f,n] of [["started","forkStartedText"],["notStarted","forkNotStartedText"]])
  fn(n,"","string",str(field(forkText,f)));
const observeCall = decl(repairSrc,"observe");
const resolveCall = only(observeCall,n=>ts.isIfStatement(n)&&n.expression.getText().includes("entry.turn ==="));
fn("forkEndsCall","op: string, present: boolean, turn: number, step: number, actualTurn: number, actualStep: number","boolean",
  lower(resolveCall.expression,{"event.surfaceOp":"op","entry !== undefined":"present","entry.turn":"turn","event.data.turn":"actualTurn",
    "entry.step":"step","event.data.step":"actualStep"}));
const interrupted = field(only(decl(repairSrc,"CLOSER_TEXT"),n=>ts.isObjectLiteralExpression(n) && n.properties.some(p=>p.name?.getText()==="interrupted")),"interrupted");
for(const [f,n] of [["started","resumeStartedText"],["notStarted","resumeNotStartedText"]])
  fn(n,"","string",str(field(interrupted,f)));
const apiAgent = dsh("api/session-controller/src/agent.ts");
const observedResume = decl(apiAgent,"resumeObserved");
fn("resumeRefusedHeader","foundId: string, wantedId: string, hasCwd: boolean","boolean",
  lower(observedResume.body.statements[0].expression,{"observation.header.id":"foundId","sessionId":"wantedId","observation.header.cwd === undefined":"!hasCwd"}));
fn("resumeSubagentOwned","origin: string","boolean",lower(ret(decl(apiAgent,"hasApiSessionSubagentOwner")),{"session.header.origin":"origin"}));
assert.equal(field(call(observedResume,"this.ctx.agents.resume").arguments[0],"resumeSessionId").getText(),"sessionId");
const loopApi = dsh("core/agent-loop/src/index.ts");
const cold = decl(loopApi,"resumeWith");
assert.deepEqual(call(cold,"persistence.open").arguments.slice(0,2).map(n=>n.getText()),["id","'write'"]);
assert.deepEqual(call(cold,"handle.read").arguments.slice(0,2).map(n=>n.getText()),["0","undefined"]);
assert.equal(call(cold,"interruptedTurnClosers").arguments[0].getText(),"persisted");
const stage = call(cold,"this.runtime.ctx.sessions.prepare");
assert.equal(stage.arguments[0].getText(),"id");
assert.equal(field(stage.arguments[1],"seed").getText(),"[...persisted, ...closers]");
assert.ok(call(cold,"handle.append").end < stage.pos);
const moveSource = decl(dsh("core/session/src/types.ts"),"queuedMoveSource");
assert.equal(decl(moveSource,"queued").initializer.getText(),"queue[from]");
assert.equal(ret(moveSource).getText(),"queued");
for (const [id,pkg] of [["session-checkpoint-policy","@deepseek-ai/dsh-session-checkpoint-policy"],
                          ["session-persistence-jsonl","@deepseek-ai/dsh-session-persistence-jsonl"]]) {
  assert.ok(base.includes("    - id: "+id+"\n      name: '"+pkg+"'\n"));
  assert.ok(!webProfile.includes("    - id: "+id+"\n"));
}
const checkpoint = dsh("session/session-checkpoint-policy/src/index.ts");
const hookFor = event => only(decl(checkpoint,"apply"), n => ts.isCallExpression(n) &&
  n.expression.getText() === "ctx.on" && n.arguments[0].text === event).arguments[1];
const toolBarrier = hookFor("tools/execute").body.statements;
assert.equal(toolBarrier.length,4);
assert.equal(ret(toolBarrier[0]).getText(),"next()");
fn("skipToolCheckpoint","agent: boolean, nested: boolean","boolean",lower(toolBarrier[0].expression,
  {"exec.agent === undefined":"!agent","exec.parent !== undefined":"nested"}));
assert.equal(toolBarrier[1].getText(),"await ctx.sessions.flush(exec.agent.session)");
assert.equal(toolBarrier[2].expression.getText(),"exec.signal.aborted");
assert.equal(ret(toolBarrier[2]).getText(),"abortedBeforeDispatchResult()");
assert.equal(toolBarrier[3].getText(),"return next()");
const streamBarrier = hookFor("llm/stream").body.statements;
assert.equal(streamBarrier[0].expression.getText(),"options.sessionId === undefined");
assert.equal(streamBarrier[2].expression.getText(),"session === undefined ? next() : afterCheckpoint(ctx, session, next)");
assert.ok(decl(checkpoint,"afterCheckpoint").getText().includes("await ctx.sessions.flush(session)\n    yield* next()"));
assert.deepEqual(hookFor("agent/pre-step").body.statements.map(n=>n.getText()),["await ctx.sessions.flush(agent.session)","return next()"]);
const flushStore = decl(dsh("core/session/src/index.ts"),"flush");
assert.equal(call(flushStore,"this.liveEntryFor").arguments[0].getText(),"session");
assert.equal(call(flushStore,"Promise.allSettled").arguments[0].expression.getText(),"callbacks.map");
assert.equal(call(flushStore,"results.find").arguments[0].body.getText(),"result.status === 'rejected'");
assert.equal(flushStore.body.statements.at(-1).getText(),"return callbacks.length > 0");
const disk = dsh("session/session-persistence-jsonl/src/index.ts");
const appendLines = decl(disk,"appendLines"), firstFile = decl(disk,"materializePosix");
const writeTemp = decl(disk,"writeSyncedTempFile");
const dirSyncs = firstFile.body.statements.filter(n=>n.getText().startsWith("await this.syncDirPosix("));
assert.deepEqual(dirSyncs.map(n=>n.expression.expression.arguments[0].getText()),["dirname(this.root)","this.root","project","dir"]);
function awaitCallIn(method,callee) {
  const c = call(method,callee);
  assert.ok(ts.isAwaitExpression(c.parent),callee);
  return c;
}
const diskBatch = decl(disk,"persistBatch");
const choosesAppend = only(diskBatch,ts.isIfStatement);
assert.equal(choosesAppend.expression.getText(),"isMaterialized");
awaitCallIn(choosesAppend.thenStatement,"this.appendLines");
awaitCallIn(choosesAppend.elseStatement,"this.materialize");
assert.ok(call(decl(disk,"materialize"),"this.materializePosix"));
awaitCallIn(decl(disk,"syncDirPosix"),"handle.sync");
trace("checkpointAppendOps",[[awaitCallIn(appendLines,"handle.writeFile"),"write"],[awaitCallIn(appendLines,"handle.sync"),"file-sync"]]);
const tempCall = awaitCallIn(firstFile,"this.writeSyncedTempFile");
const tempSteps = [[awaitCallIn(writeTemp,"handle.writeFile"),"write"],[awaitCallIn(writeTemp,"handle.sync"),"file-sync"]];
assert.ok(tempSteps[0][0].end < tempSteps[1][0].pos);
const publishLink = awaitCallIn(firstFile,"link");
assert.ok(tempCall.end < publishLink.pos);
trace("checkpointFirstOps",[[dirSyncs[0],"root-parent-sync"],[dirSyncs[1],"root-sync"],[dirSyncs[2],"project-sync"],
  [tempCall,"temp-file"],[publishLink,"link"],[dirSyncs[3],"session-dir-sync"]]);
// Insert the successful temp-file sync between the temp write and publication.
fn("checkpointTempOps","","string[]",JSON.stringify(tempSteps.map(x=>x[1])));
// Compile the complete native approval payload, including conditional spreads,
// into an ordered list of public names and opaque value labels.
const askObject = call(service,"approval.request").arguments[0];
const fieldsForBinding = object => object.properties.map(p => {
  if(ts.isSpreadAssignment(p)) {
    const c=p.expression;
    assert.ok(ts.isConditionalExpression(c));
    assert.equal(c.whenFalse.getText(),"{}");
    assert.equal(c.whenTrue.properties.length,1);
    const inner=c.whenTrue.properties[0], value=inner.initializer.getText();
    assert.equal(c.condition.getText(),value+" !== undefined");
    return {key:inner.name.text,value,optional:true};
  }
  return {key:p.name.text,value:(p.initializer??p.name).getText(),optional:false};
});
const namesForBinding = {"exec.agent":"agent","exec.name":"tool","exec.callId":"cid","exec.signal":"signal",
  "ask.reason":"reason","ask.displayReason":"display","req.toolName":"tool","req.callId":"cid","req.reason":"reason","id":"ticket"};
const wireJson = dsh("typert/protocol/src/json-value.ts");
assert.equal(ret(decl(wireJson,"isRemoteJsonValue")).getText(),"visitJsonValue(value, new Set<object>())");
const bindingWire = dsh("api/gateway/src/stream-protocol.ts");
const projection = decl(bindingWire,"projectRemoteEventRequest");
const ignoreField = only(projection,n=>ts.isIfStatement(n) && ts.isContinueStatement(n.thenStatement));
assert.equal(ignoreField.expression.getText(),"key === 'agent' || key === 'signal'");
const ignored = [ignoreField.expression.left.right.text,ignoreField.expression.right.right.text];
assert.equal(call(projection,"Reflect.get").arguments.map(x=>x.getText()).join(","),"value,key");
function bindingLayout(name,fields,params) {
  function arm(reason,display) {
    return "["+fields.filter(f=>!f.optional || (f.key==="reason"?reason:f.key==="displayReason"?display:f.key==="callId"))
      .flatMap(f=>{assert.ok(namesForBinding[f.value]);return [JSON.stringify(f.key),namesForBinding[f.value]];}).join(",")+"]";
  }
  const presence="hasReason: boolean, hasDisplay: boolean";
  fn(name,params+", "+presence,"string[]","hasReason ? (hasDisplay ? "+arm(true,true)+" : "+arm(true,false)+") : (hasDisplay ? "+arm(false,true)+" : "+arm(false,false)+")");
}
const nativeFields=fieldsForBinding(askObject);
bindingLayout("nativeApprovalHost",nativeFields,"agent: string, tool: string, cid: string, signal: string, reason: string, display: string");
bindingLayout("nativeApprovalWire",nativeFields.filter(f=>!ignored.includes(f.key)),"tool: string, cid: string, reason: string, display: string");
bindingLayout("nativeApprovalAudit",fieldsForBinding(asked.arguments[1]),"ticket: string, tool: string, cid: string, reason: string");
const startRemote = decl(gateway,"startRemoteEvent");
assert.equal(only(startRemote,ts.isWhileStatement).expression.getText(),"this.pendingRemoteEvents.has(id)");
assert.equal(call(startRemote,"this.pendingRemoteEvents.set").arguments.map(n=>n.getText()).join(","),"id,pending");
const reg = decl(startRemote,"pending").initializer;
assert.equal(reg.properties.find(p=>p.name.text==="id").getText(),"id");
assert.deepEqual(field(reg,"frame").properties.map(p=>p.getText()),
  ["type: 'waterfall'","event: source.event","eventId: id","agentId: source.context.agentId","request: projected.request"]);
const nativePrepare = decl(gate,"createExecution");
assert.equal(call(nativePrepare,"snapshotJsonValue").arguments[0].getText(),"exec.arguments");
assert.equal(call(nativePrepare,"deepFreeze").arguments[0].getText(),"detached");
assert.equal(call(decl(gate,"dispatchToolBody"),"tool.execute").arguments.map(n=>n.getText()).join(","),"exec.arguments,exec");
assert.ok(decl(gate,"createExecutionToken").body.getText().includes("Symbol("));
const valueLib = dsh("util/values/src/index.ts");
assert.equal(call(decl(valueLib,"snapshotJsonValue"),"walkJsonValue").arguments[1].getText(),"true");
const resolveStep = decl(tools,"resolve");
const replayView = field(resolveStep.body.statements.at(-1).expression.arguments[0],"view");
const stepScopeCheck = replayView.body.statements[1];
fn("stepBlocksScope","closed: boolean, same: boolean","boolean",lower(stepScopeCheck.expression,{"scope !== agent":"!same"}));
const registrationCheck = only(replayView,n=>ts.isIfStatement(n) && n.expression.getText().includes("current.visible"));
fn("stepSameRegistration","definition: boolean, registration: boolean","boolean",lower(registrationCheck.expression,{
  "current.visible.get(name) === definition":"definition","current.registrations.get(name) === view.registrations.get(name)":"registration"}));
const activation = only(resolveStep,n=>ts.isBinaryExpression(n) && n.left.getText()==="enabled").right;
fn("stepEnabled","conditional: boolean, result: boolean","boolean",lower(activation,{
  "registration?.when === undefined":"!conditional","await registration.when(context)":"result"}));
assert.equal(field(resolveStep.body.statements.at(-1).expression.arguments[0],"dispose").body.statements[0].getText(),"closed = true");
assert.equal(call(resolveStep,"admitted.set").arguments.map(n=>n.getText()).join(","),"name,definition");
const stepAgent = dsh("core/agent-loop/src/agent.ts");
assert.equal(call(decl(stepAgent,"preStep"),"this.loopCtx.tools.resolve").arguments[0].getText(),"{ agent: this, modelSelection: selection, signal }");
assert.ok(only(stepAgent,n=>ts.isMethodDeclaration(n) && n.name.getText()==="step").getText().includes("toolSet: decision.toolSet"));
assert.ok(ts.isBlock(call(stepAgent,"decision.toolSet.dispose").parent.parent) && ts.isTryStatement(call(stepAgent,"decision.toolSet.dispose").parent.parent.parent));
const billingOrder = decl(auth,"order");
const billingBranches = only(billingOrder,ts.isSwitchStatement).caseBlock.clauses;
assert.equal(decl(billingOrder,"billing").initializer.getText(),"request.billing ?? 'auto'");
assert.equal(ret(billingOrder.body.statements[1]).getText(),"[billing]");
const routesByBilling = billingBranches.slice(0,-1).map(c=> "route === "+str(c.expression)+" ? "+ret(c).getText()+" : ");
fn("authBillingOrder","billing: string, route: string","string[]",
  billingOrder.body.statements[1].expression.getText()+" ? [billing] : "+routesByBilling.join("")+ret(billingBranches.at(-1)).getText());
const accountSource = dsh("account/deepseek-account/src/index.ts");
const tokenBody = decl(accountSource,"resolveToken").body.statements;
fn("authAccountClosed","closed: boolean, removing: boolean","boolean",lower(tokenBody[0].expression,{"this.closed":"closed","this.removing !== undefined":"removing"}));
assert.equal(tokenBody[2].expression.getText(),"destination.origin !== this.inferenceOrigin || destination.username || destination.password");
const checkIssuer=tokenBody.at(-2);
assert.equal(checkIssuer.elseStatement.expression.getText(),"issuer.origin !== this.origin");
const localNames=only(checkIssuer,ts.isArrayLiteralExpression).getText();
fn("authIssuerDenied","inference: string, host: string, issuer: string, configured: string","boolean",
  lower(checkIssuer.expression,{"this.inferenceOrigin":"inference"})+" ? "+localNames+".includes(host) : issuer !== configured");
assert.equal(tokenBody.at(-3).expression.expression.expression.getText(),"result.data.token");
fn("authMockPrefix","","string",str(tokenBody.at(-3).expression.arguments[0]));
fn("authAccountHeader","","string",str(decl(dsh("account/deepseek-account/src/protocol.ts"),"ACCOUNT_TOKEN_HEADER").initializer));
const apiGrant=decl(auth,"apiKey");
const putHeader = only(apiGrant,n=>ts.isBinaryExpression(n) && n.left.getText()==="headers[header]");
assert.equal(putHeader.right.whenFalse.getText(),"checked.value");
fn("authKeyHeader","header: string, value: string","string",putHeader.right.condition.getText()+
  " ? "+JSON.stringify(putHeader.right.whenTrue.head.text)+" + value : value");
const resolveLoop = only(decl(auth,"authorize"),ts.isForOfStatement);
assert.equal(resolveLoop.expression.getText(),"this.candidates(request)");
assert.equal(call(resolveLoop,"candidate.resolve").arguments[0].getText(),"signal");
assert.equal(ret(resolveLoop.statement.statements.at(-1)).getText(),"authorization");

const searchProvider=dsh("web/web-search-deepseek/src/provider.ts");
const searchOptions=dsh("web/web-search-deepseek/src/index.ts");
const sendSearch=decl(searchProvider,"search");
const srcEndpoint=decl(sendSearch,"endpoint").initializer;
assert.equal(srcEndpoint.templateSpans[0].expression.getText(),"options.baseURL");
fn("searchEndpoint","baseURL: string","string","baseURL + "+JSON.stringify(srcEndpoint.templateSpans[0].literal.text));
fn("stockSearchBase","","string",str(decl(searchProvider,"DEEPSEEK_DEFAULT_BASE_URL").initializer));
assert.equal(call(sendSearch,"this.resolveOptions").arguments.length,0);
assert.deepEqual(call(sendSearch,"this.authHeaders").arguments.map(x=>x.getText()),["options","endpoint","signal"]);
const searchFetch=call(sendSearch,"fetch");
assert.equal(searchFetch.arguments[0].getText(),"endpoint");
fn("searchRedirect","","string",str(field(searchFetch.arguments[1],"redirect")));
const journal=call(sendSearch,"options.recordRequest");
assert.ok(journal.end<searchFetch.pos);
assert.deepEqual(journal.arguments[0].properties.map(x=>x.getText()),["endpoint","apiVersion: options.apiVersion","body"]);
assert.equal(field(searchFetch.arguments[1],"body").getText(),"JSON.stringify(body)");
const searchRequest=decl(decl(searchOptions,"resolveOptions"),"authRequest").initializer;
const requestFields=searchRequest.body.statements.at(-1).expression;
assert.equal(field(requestFields,"destination").getText(),"{ url: endpoint }");
fn("searchHeaders","","string[]",field(requestFields,"apiKeyHeaders").getText());
fn("searchBilling","accountConversation: boolean","string",field(requestFields,"billing").getText());
const acceptsSearch=field(requestFields,"accepts");
assert.equal(acceptsSearch.condition.getText(),"literalApiKey === undefined");
fn("searchAccepts","","string[]",acceptsSearch.whenTrue.getText());
assert.equal(field(requestFields,"connections").getText(),"{ 'api-key': { baseURL, reference } }");
const apiTransport=dsh("web/web-deepseek-api/src/transport.ts");
const webTargets=dsh("web/web-deepseek-api/src/index.ts");
const apiDispatch=decl(apiTransport,"dispatchDeepSeekWeb");
const apiFetch=call(apiDispatch,"fetch");
assert.equal(apiFetch.arguments[0].getText(),"endpoint");
assert.ok(apiDispatch.getText().includes("const { endpoint } = auth"));
assert.ok(apiDispatch.getText().includes("const auth = await authorize(options, signal)"));
assert.equal(field(apiFetch.arguments[1],"body").getText(),"JSON.stringify(body)");
fn("webApiRedirect","","string",str(field(apiFetch.arguments[1],"redirect")));
fn("webApiMethod","","string",str(field(apiFetch.arguments[1],"method")));
fn("webMessagesMethod","","string",str(field(searchFetch.arguments[1],"method")));
const paths=only(decl(webTargets,"CAPABILITY"),n=>ts.isObjectLiteralExpression(n)&&n.properties.some(p=>p.name?.text==="search"));
const toolRoot=decl(webTargets,"TOOLS_PATH").initializer.text;
for (const kind of ["search","fetch"])
  fn(kind+"ToolsPath","","string",JSON.stringify(toolRoot+field(field(paths,kind),"path").text));
assert.ok(decl(webTargets,"resolveTarget").getText().includes('destination: { path: `${TOOLS_PATH}${path}` }'));
const normKey=dsh("credentials/credentials/src/api-key.ts");
assert.ok(base.includes("    - id: web-search-deepseek\n      name: '@deepseek-ai/dsh-web-search-deepseek'\n      config:\n        apiKeyEnv: DEEPSEEK_API_KEY\n"));
assert.ok(base.includes("    - id: web-deepseek-api\n      name: '@deepseek-ai/dsh-web-deepseek-api'"));
assert.equal(decl(normKey,"LEGAL_API_KEY").initializer.getText(),String.raw`/^[\x21-\x7E]+$/`);
assert.equal(decl(decl(normKey,"normalizeApiKey"),"value").initializer.getText(),"raw.trim()");
require("./extract-web-payload.cjs")({ts,decl,call,field,sendSearch,searchProvider,searchOptions,transport:apiTransport,
  write:content=>fs.writeFileSync(path.join(out,"WebRequestData.lean"),content)});
pinnedText("pi:package-lock.json");
const openaiRoot = require("./pi-transport-dependency.cjs")(piRoot,"openai");
const undiciRoot = require("./pi-transport-dependency.cjs")(piRoot,"undici");
for (const name of ["ai/catalog/families/deepseek","ai/src/utils/model-operations","ai/src/utils/abort",
    "ai/src/utils/headers","ai/src/utils/identity"]) pi(name+".ts");
fs.writeFileSync(path.join(out,"PiFormProgram.ts"),require("./extract-pi-form.cjs")(compiler));
for (const name of require("./pi-body-compare.cjs").publicModules) pi("ai/src/"+name+".ts");
fs.writeFileSync(path.join(out,"PiOptionProgram.ts"),require("./extract-pi-options.cjs")({pi,ts,decl,only}));
fs.writeFileSync(path.join(out,"PiBodyCode.lean"),require("./extract-pi-body.cjs")({pi,ts,decl,only}));
fs.writeFileSync(path.join(out,"PiTranscriptProgram.ts"),require("./extract-pi-transcript.cjs")({pi,decl,only,ts}));
fs.writeFileSync(path.join(out,"PiWireProgram.ts"),require("./extract-pi-wire.cjs")({ts,decl,only,
  sdk:file=>parse(fs.readFileSync(path.join(openaiRoot,"src",file),"utf8")),
  undici:file=>parse(fs.readFileSync(path.join(undiciRoot,file),"utf8"))}));
require("./extract-pi-responses.cjs").extract({pi,ts,decl,only,
  sdk:file=>parse(fs.readFileSync(path.join(openaiRoot,"src",file),"utf8")),
  write:s=>fs.writeFileSync(path.join(out,"PiResponsesProgram.ts"),s)});
require("./extract-pi-rotation.cjs")({ts,pi,decl,only,lockTree:parse(fs.readFileSync(path.join(require("./pi-lock-dependency.cjs")(piRoot),"lib/lockfile.js"),"utf8")),write:s=>fs.writeFileSync(path.join(out,"PiRotationProgram.ts"),s)});
require("./extract-pi-grant.cjs")({ts,pi,decl,only,write:s=>fs.writeFileSync(path.join(out,"PiGrantProgram.ts"),s)});
require("./extract-pi-redirect.cjs")({pi,ts,decl,only,
  sdk:file=>parse(fs.readFileSync(path.join(openaiRoot,"src",file),"utf8")),
  undici:file=>parse(fs.readFileSync(path.join(undiciRoot,file),"utf8")),
  write:s=>fs.writeFileSync(path.join(out,"PiRedirectProgram.ts"),s)});
require("./extract-pi-deepseek.cjs")({pi,ts,decl,only,field,call,
  sdk:file=>parse(fs.readFileSync(path.join(openaiRoot,"src",file),"utf8")),
  write:s=>fs.writeFileSync(path.join(out,"PiDeepSeekProgram.ts"),s)});
require("./extract-pi-extensions.cjs")({ts,pi,decl,only,call,lower,write:s=>fs.writeFileSync(path.join(out,"PiExtensionProgram.ts"),s)});
require("./extract-pi-trust-store.cjs")({ts,pi,decl,only,call,field,
  write:s=>fs.writeFileSync(path.join(out,"PiTrustStoreProgram.ts"),s)});

require("./extract-record-mutation.cjs")({ts,dsh,decl,only,
  write:s=>fs.writeFileSync(path.join(out,"RecordMutationProgram.ts"),s)});

require("./extract-credential-record-file.cjs")({ts,dsh,decl,only,
  write:s=>fs.writeFileSync(path.join(out,"CredentialRecordFileProgram.ts"),s)});

require("./extract-credential-ref-file.cjs")({ts,dsh,dshRoot,parseSource:parse,decl,only,
  write:s=>fs.writeFileSync(path.join(out,"CredentialRefFileProgram.ts"),s)});

require("./extract-pi-prompt-request.cjs")({ts,pi,decl,only,call,
  write:s=>fs.writeFileSync(path.join(out,"PiPromptRequestProgram.ts"),s)});

require("./extract-pi-trust.cjs")({ts,pi,decl,only,call,lower,trustDefault,
  write:s=>fs.writeFileSync(path.join(out,"PiTrustProgram.ts"),s)});
require("./extract-pi-pending-tools.cjs")({ts,pi,only,decl,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"PiPendingToolProgram.ts"),s)});
require("./extract-pi-restore-tools.cjs")({ts,pi,decl,only,field,lower,
  write:s=>fs.writeFileSync(path.join(out,"PiRestoreToolProgram.ts"),s)});
fs.writeFileSync(path.join(out,"ApprovalSourceProgram.ts"),
  require("./extract-approval-sources.cjs")({ts,dshRoot,dsh,source,decl,only}));
fs.writeFileSync(path.join(out,"ApprovalProfileProgram.ts"),
  require("./extract-approval-profile.cjs")({ts,dsh,source,pinnedText,decl,only,field,lower,dshRoot}));
fs.writeFileSync(path.join(out,"WebApprovalProgram.ts"),
  require("./extract-web-approval.cjs")({ts,dsh,decl,only,call,field,lower}));
fs.writeFileSync(path.join(out,"ApprovalResolutionProgram.ts"),
  require("./extract-approval-resolution.cjs")({ts,dsh,decl,only,call,field,lower}));
fs.writeFileSync(path.join(out,"PermissionBranchAST.lean"),
  require("./extract-permission-branches.cjs")({ts,dsh,pi,decl,only}));
fs.writeFileSync(path.join(out,"PiToolPolicyProgram.ts"),
  require("./extract-pi-tool-policy.cjs")({ts,pi,decl,only,call,lower}));
require("./extract-pi-invocation.cjs")({ts,pi,decl,only,call,field,lower,
  writeQueue:s=>fs.writeFileSync(path.join(out,"PiQueueProgram.ts"),s),
  writeDefaults:s=>fs.writeFileSync(path.join(out,"PiToolDefaults.lean"),s),
  write:s=>fs.writeFileSync(path.join(out,"PiInvocationProgram.ts"),s)});
require("./extract-downlink.cjs")({ts,dsh,decl,only,call,field,
  write:s=>fs.writeFileSync(path.join(out,"DownlinkWire.lean"),s),
  writeProgram:s=>fs.writeFileSync(path.join(out,"DownlinkProgram.ts"),s)});
require("./extract-event-feed.cjs")({ts,dsh,decl,only,call,field,
  write:s=>fs.writeFileSync(path.join(out,"EventFeedProgram.ts"),s)});
require("./extract-mux.cjs")({ts,dsh,decl,only,call,field,
  write:s=>fs.writeFileSync(path.join(out,"MuxProgram.ts"),s),
  writeBinding:s=>fs.writeFileSync(path.join(out,"MuxBinding.lean"),s)});
require("./extract-http-routing.cjs")({ts,dsh,decl,only,call,field,
  write:s=>fs.writeFileSync(path.join(out,"HttpRoutingProgram.ts"),s),
  writeData:s=>fs.writeFileSync(path.join(out,"HttpNames.lean"),s)});
require("./extract-host-admission.cjs")({ts,dsh,decl,only,call,webProfile,
  write:s=>fs.writeFileSync(path.join(out,"HostAdmissionProgram.ts"),s),
  writeData:s=>fs.writeFileSync(path.join(out,"HostStatus.lean"),s)});
require("./extract-pi-session-audit.cjs")({ts,agent,loop,core:pi("agent/src/agent.ts"),cli:pi("coding-agent/src/main.ts"),sessions,decl,only,call,
  writeProgram:s=>fs.writeFileSync(path.join(out,"PiFileProgram.ts"),s),
  writePlan:s=>fs.writeFileSync(path.join(out,"PiFilePlan.lean"),s)});
require("./extract-pi-replay.cjs")({ts,tree:transform,decl,only,call,field,write:s=>fs.writeFileSync(path.join(out,"PiReplayProgram.ts"),s),writeData:s=>fs.writeFileSync(path.join(out,"PiReplayData.lean"),s),writeControl:s=>fs.writeFileSync(path.join(out,"PiReplayControl.lean"),s)});
require("./extract-permission-command.cjs")({ts,dsh,decl,only,call,field,write: s=>fs.writeFileSync(path.join(out,"CommandProgram.ts"),s),writeData:s=>fs.writeFileSync(path.join(out,"WebPermissionData.lean"),s)});
require("./extract-settings-view.cjs")({ts,dsh,decl,field,only,base,webProfile,pinnedText,write:s=>fs.writeFileSync(path.join(out,"SettingsViewProgram.ts"),s)});
require("./extract-default-preset.cjs")({ts,dsh,decl,call,only,field,base,webProfile,pinnedText,write:s=>fs.writeFileSync(path.join(out,"DefaultPresetProgram.ts"),s)});
require("./extract-escalation.cjs")({ts,dsh,decl,only,call,field,pinnedText,write: s=>fs.writeFileSync(path.join(out,"EscalationProgram.ts"),s)});
require("./extract-registry.cjs")({ts,session:dsh("core/session/src/index.ts"),loop:loopApi,only,decl,call,fn,lower});
require("./extract-journal.cjs")({ts,session:dsh("core/session/src/index.ts"),batch,decl,only,call,fn,lower});
fs.writeFileSync(path.join(out,"SecurityProgram.ts"),lines.join("\n")+"\n");

require("./extract-search-result.cjs")({ts,dsh,decl,only,write:s=>fs.writeFileSync(path.join(out,"SearchResultProgram.ts"),s)});
require("./extract-tool-completion.cjs")({ts,dsh,decl,only,write:s=>fs.writeFileSync(path.join(out,"ToolCompletionProgram.ts"),s)});
require("./extract-spill.cjs")({ts,dsh,decl,only,call,field,base,write:s=>fs.writeFileSync(path.join(out,"SpillProgram.ts"),s)});
require("./extract-spill-cleanup.cjs")({ts,dsh,decl,only,base,write:s=>fs.writeFileSync(path.join(out,"SpillCleanupProgram.ts"),s)});

require("./extract-approval-lifetime.cjs")({ts,gateway,decl,only,call,lower,write:s=>fs.writeFileSync(path.join(out,"ApprovalLifetimeProgram.ts"),s)});

fs.writeFileSync(path.join(out,"SnapshotProgram.ts"),require("./extract-snapshot.cjs")({ts,dsh,decl,only,call}));
require("./extract-waterfall.cjs")({ts,source,dsh,decl,only,call,lower,write:s=>fs.writeFileSync(path.join(out,"WaterfallProgram.ts"),s)});

require("./extract-executor-entry.cjs")({ts,dsh,decl,only,call,pinnedText,dshRoot,write:s=>fs.writeFileSync(path.join(out,"ExecutorEntryProgram.ts"),s)});
require("./extract-batch-admission.cjs")({ts,dsh,decl,only,call,lower,write:s=>fs.writeFileSync(path.join(out,"BatchAdmissionProgram.ts"),s)});

require("./extract-slot-references.cjs")({ts,dsh,decl,only,call,lower,write:s=>fs.writeFileSync(path.join(out,"SlotReferencesProgram.ts"),s)});

require("./extract-recovery-keys.cjs")({ts,tree:repairSrc,decl,only,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"RecoveryKeyProgram.ts"),s)});

require("./extract-strict-registry.cjs")({ts,dsh,decl,only,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"DescriptorRegistryProgram.ts"),s)});

require("./extract-gateway-apply.cjs")({ts,tree:gateway,decl,only,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"GatewayApplyProgram.ts"),s)});

require("./extract-gateway-cancel.cjs")({ts,tree:gateway,decl,only,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"GatewayCancelProgram.ts"),s)});

require("./extract-raw-upload.cjs")({ts,dsh,decl,only,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"RawUploadProgram.ts"),s)});

require("./extract-receipt-binding.cjs")({ts,dsh,decl,only,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"ReceiptBindingProgram.ts"),s)});

require("./extract-prompt-history.cjs")({ts,dsh,only,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"PromptHistoryProgram.ts"),s)});

require("./extract-prompt-checkpoint.cjs")({ts,dsh,only,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"PromptCheckpointProgram.ts"),s)});

require("./extract-stored-memo.cjs")({ts,dsh,decl,only,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"StoredMemoProgram.ts"),s)});

require("./extract-log-scan.cjs")({ts,dsh,only,lower,
  write:s=>fs.writeFileSync(path.join(out,"LogScanProgram.ts"),s)});

require("./extract-account-route.cjs")({ts,dsh,decl,only,call,field,lower,
  write:s=>fs.writeFileSync(path.join(out,"AccountRouteProgram.ts"),s)});

require("./extract-account-identity.cjs")({ts,dsh,decl,only,field,lower,webProfile,
  write:s=>fs.writeFileSync(path.join(out,"AccountIdentityProgram.ts"),s)});

for(const key of ["account/deepseek-account/src/types.ts","typert/generator/src/emitter.ts","typert/protocol/src/remote-info.ts","typert/generator/src/analyzer.ts","typert/protocol/package.json","account/deepseek-account/package.json"]) pinnedText("dsh:packages/"+key);
require("./extract-account-watch.cjs")({ts,dsh,only,decl,field,call,lower,
  write:s=>fs.writeFileSync(path.join(out,"AccountWatchProgram.ts"),s)});

for (const key of ["typert/protocol/src/remote-error.ts","util/error/src/index.ts","client/connection/src/client/rpc.ts",
  "typert/generator/src/model.ts","typert/generator/src/renderer.ts","util/brand/src/index.ts"]) pinnedText("dsh:packages/"+key);
require("./extract-account-wire.cjs")({ts,dsh,decl,only,call,field,lower,
  write:s=>fs.writeFileSync(path.join(out,"AccountWireProgram.ts"),s),
  layout:s=>fs.writeFileSync(path.join(out,"AccountWireLayout.lean"),s)});

require("./extract-policy-cache.cjs")({ts,dsh,decl,only,lower,write:s=>fs.writeFileSync(path.join(out,"PolicyCacheProgram.ts"),s)});
require("./extract-policy-persistence.cjs")({ts,dsh,decl,only,lower,write:s=>fs.writeFileSync(path.join(out,"PolicyPersistenceProgram.ts"),s)});
require("./extract-child-start.cjs")({ts,dsh,decl,only,lower,write:s=>fs.writeFileSync(path.join(out,"ChildStartProgram.ts"),s)});
require("./extract-preset-switch.cjs")({ts,dsh,decl,only,call,lower,write:s=>fs.writeFileSync(path.join(out,"PresetSwitchProgram.ts"),s)});
require("./extract-dynamic-tools.cjs")({ts,dsh,decl,only,call,field,lower,write:s=>fs.writeFileSync(path.join(out,"DynamicToolsProgram.ts"),s)});
require("./extract-host-approval.cjs")({ts,dsh,decl,only,call,field,lower,write:s=>fs.writeFileSync(path.join(out,"HostApprovalProgram.ts"),s)});
require("./extract-host-settlement.cjs")({ts,dsh,decl,only,call,field,lower,write:s=>fs.writeFileSync(path.join(out,"HostSettlementProgram.ts"),s)});
require("./extract-cordis-invoke.cjs")({ts,dsh,decl,only,call,field,lower,write:s=>fs.writeFileSync(path.join(out,"CordisInvokeProgram.ts"),s)});
require("./extract-writer-publication.cjs")({ts,dsh,only,decl,call,lower,base,
  program:s=>fs.writeFileSync(path.join(out,"WriterPublicationProgram.ts"),s),
  layout:s=>fs.writeFileSync(path.join(out,"WriterPublicationLayout.lean"),s)});
require("./extract-journal-route.cjs")({ts,dsh,decl,only,call,lower,
  program:s=>fs.writeFileSync(path.join(out,"JournalRouteProgram.ts"),s),
  updates:s=>fs.writeFileSync(path.join(out,"JournalRouteUpdates.lean"),s)});
require("./extract-cordis-client-call.cjs")({ts,dsh,decl,only,call,field,lower,
  write:s=>fs.writeFileSync(path.join(out,"CordisClientCallProgram.ts"),s),
  layout:s=>fs.writeFileSync(path.join(out,"ClientCallLayout.lean"),s)});
require("./extract-scope-lineage.cjs")({ts,dsh,decl,only,lower,write:s=>fs.writeFileSync(path.join(out,"ScopeLineageProgram.ts"),s)});
require("./extract-scoped-registration.cjs")({ts,source,dsh,decl,only,call,lower,write:s=>fs.writeFileSync(path.join(out,"ScopedRegistrationProgram.ts"),s)});
require("./extract-delegation-preset.cjs")({ts,dsh,decl,only,call,lower,pinnedText,dshRoot,write:s=>fs.writeFileSync(path.join(out,"DelegationPresetProgram.ts"),s),fixture:s=>fs.writeFileSync(path.join(out,"delegation-tools.json"),s)});

require("./extract-file-write.cjs")({ts,dsh,decl,only,call,write:s=>fs.writeFileSync(path.join(out,"FileWriteProgram.ts"),s)});
require("./extract-file-mutations.cjs")({ts,decl,only,call,dsh,pinnedText,dshRoot,write:s=>fs.writeFileSync(path.join(out,"FileMutationProgram.ts"),s),fixture:s=>fs.writeFileSync(path.join(out,"file-mutation-presets.json"),s)});
require("./extract-file-report.cjs")({ts,dsh,decl,only,call,write:s=>fs.writeFileSync(path.join(out,"FileReportProgram.ts"),s)});
require("./extract-file-watch.cjs")({ts,dsh,decl,only,call,write:s=>fs.writeFileSync(path.join(out,"FileWatchProgram.ts"),s)});
require("./extract-byte-preview.cjs")({ts,dsh,decl,only,call,write:s=>fs.writeFileSync(path.join(out,"BytePreviewProgram.ts"),s)});

fs.writeFileSync(path.join(out, "PiPayloadHookProgram.ts"),
  require("./extract-pi-payload-hook.cjs")({ts, pi, decl, only}));
fs.writeFileSync(path.join(out, "PiHookRegistrations.lean"),
  require("./extract-pi-hook-registrations.cjs")({ts, pi, decl}));
fs.writeFileSync(path.join(out, "PiBuiltinResourceProgram.ts"),
  require("./extract-pi-builtin-resource.cjs")({ts, pi, decl, only}));
fs.writeFileSync(path.join(out, "PiAuthHeaderProgram.ts"), require("./extract-pi-auth-headers.cjs")({pi,ts,decl,only,
  sdk:file=>parse(fs.readFileSync(path.join(openaiRoot,"src",file),"utf8"))}));
fs.writeFileSync(path.join(out, "PiErrorDisplayProgram.ts"), require("./extract-pi-error-display.cjs")({pi,ts,decl,only,
  sdk:file=>parse(fs.readFileSync(path.join(openaiRoot,"src",file),"utf8"))}));
fs.writeFileSync(path.join(out, "PiConnectionProgram.ts"), require("./extract-pi-connection-display.cjs")({pi,ts,decl,only,
  sdk:file=>parse(fs.readFileSync(path.join(openaiRoot,"src",file),"utf8"))}));

fs.writeFileSync(path.join(out, "PiStreamFailureProgram.ts"), require("./extract-pi-stream-failure.cjs")({pi,ts,decl,only}));
fs.writeFileSync(path.join(out, "PiFinalArgumentsProgram.ts"), require("./extract-pi-final-arguments.cjs")({pi,ts,decl,only}));
fs.writeFileSync(path.join(out,"UploadIndexProgram.ts"),require("./extract-upload-index.cjs")({dsh,ts,decl,only}));
fs.writeFileSync(path.join(out,"InterruptProgram.ts"),require("./extract-interrupt.cjs")({dsh,ts,decl,only,pinnedText,dshRoot,fixture:s=>fs.writeFileSync(path.join(out,"interrupt-profiles.json"),s)}));
fs.writeFileSync(path.join(out,"RelayProgram.ts"),require("./extract-relay.cjs")({dsh,ts,decl,only}));
fs.writeFileSync(path.join(out,"PiImageContextProgram.ts"),require("./extract-pi-image-context.cjs")({dsh,ts,decl,only}));
fs.writeFileSync(path.join(out,"ImageRequestProgram.ts"),require("./extract-image-request.cjs")({dsh,ts,decl,only}));
fs.writeFileSync(path.join(out,"ImageOffloadProgram.ts"),require("./extract-image-offload.cjs")({dsh,ts,decl,only}));
fs.writeFileSync(path.join(out,"SurfaceRewriteProgram.ts"),require("./extract-surface-rewrite.cjs")({dsh,ts,decl}));
fs.writeFileSync(path.join(out,"ToolRecordProgram.ts"),require("./extract-tool-record.cjs")({dsh,ts,decl,only}));
fs.writeFileSync(path.join(out,"SeedEventProgram.ts"),require("./extract-seed-event.cjs")({dsh,ts,decl,only}));
fs.writeFileSync(path.join(out,"RestoreHeaderProgram.ts"),require("./extract-restore-header.cjs")({dsh,ts,decl}));
fs.writeFileSync(path.join(out,"RestoreCutProgram.ts"),require("./extract-restore-cut.cjs")({dsh,ts,decl,only}));
fs.writeFileSync(path.join(out,"RelayReplayProgram.ts"),require("./extract-relay-replay.cjs")({dsh,ts,decl,only}));

const projectEdit = decl(sessions,"projectContextEntry");
const keepOriginal = only(projectEdit,n => ts.isIfStatement(n) && n.expression.getText().includes('message.role !== "user"'));
const contentShape = only(projectEdit,ts.isConditionalExpression);
const keptMessage = only(only(sessions,n => ts.isFunctionDeclaration(n) && n.name?.text === "buildContextEntries"),n => ts.isIfStatement(n) && n.expression.getText().includes("foundFirstKept &&"));
const projectionGuard = (name,params,condition,bindings) =>
  "function "+name+"("+params+"): boolean { return "+lower(condition,bindings)+"; }";
fs.writeFileSync(path.join(out,"PiContextProgram.ts"),[
  projectionGuard("pcOriginal","role: string",keepOriginal.expression,{"message.role":"role"}),
  projectionGuard("pcWrapText","role: string,text: boolean",contentShape.condition,{"message.role":"role",'typeof replacement.content === "string"':"text"}),
  projectionGuard("pcKeep","found: boolean,tag: string,role: string",keptMessage.expression,
    {"foundFirstKept":"found","entry.message.role":"role","entry.type":"tag"})
].join("\n")+"\n");
pinnedText("pi:packages/coding-agent/src/core/messages.ts");

const loadFile = decl(sessions, "loadEntriesFromFile");
const invalidHeader = only(loadFile,n => ts.isIfStatement(n) && n.expression.getText().includes("typeof"));
const migration = decl(sessions,"migrateToCurrentVersion");
const versionTests = migration.body.statements.filter(ts.isIfStatement);
assert.equal(versionTests.length,3);
fs.writeFileSync(path.join(out,"PiDiskProgram.ts"),[
  projectionGuard("pdRejectHeader","tag: string,stringId: boolean",invalidHeader.expression,
    {"header.type":"tag",'typeof (header as { id?: unknown }).id !== "string"':"!stringId"}),
  ...versionTests.map((s,j) => "function "+["pdCurrent","pdNeedsTree","pdNeedsRoles"][j]+
    "(version: number): boolean { return "+s.expression.getText().replace("CURRENT_SESSION_VERSION",piVersion)+"; }")
].join("\n")+"\n");

require("./extract-pi-context-secrecy.cjs")({ts,pi,decl,only,
  program:s=>fs.writeFileSync(path.join(out,"PiSecrecyProgram.ts"),s),
  layout:s=>fs.writeFileSync(path.join(out,"PiContextText.lean"),s)});

require("./extract-pi-trigger.cjs")({ts,pi,decl,only,lower,
  write:s=>fs.writeFileSync(path.join(out,"PiTriggerProgram.ts"),s)});

require("./extract-pi-summary.cjs")({ts,pi,decl,only,lower,
  program:s=>fs.writeFileSync(path.join(out,"PiSummaryProgram.ts"),s),
  layout:s=>fs.writeFileSync(path.join(out,"PiSummaryText.lean"),s)});

fs.writeFileSync(path.join(out,"PiCheckpointRow.lean"),require("./extract-pi-write.cjs")(ts,sessions,only));

require("./extract-pi-checkpoint-event.cjs")({ts,agent,sessions,only,lower,
  program:s=>fs.writeFileSync(path.join(out,"PiCheckpointEventProgram.ts"),s),
  layout:s=>fs.writeFileSync(path.join(out,"PiCheckpointEventData.lean"),s)});

require("./extract-pi-compaction-failure.cjs")({ts,agent,only,lower,
  program:s=>fs.writeFileSync(path.join(out,"PiCompactionFailureProgram.ts"),s),
  layout:s=>fs.writeFileSync(path.join(out,"PiFailureData.lean"),s)});

fs.writeFileSync(path.join(out,"DispatchReportProgram.ts"),
  require("./extract-dispatch-report.cjs")({ts,gate,contract:dsh("core/tools/src/contracts.ts"),decl,only,lower}));

fs.writeFileSync(path.join(out,"ResultOwnerProgram.ts"),require("./extract-result-owner.cjs")({ts,gate,decl,only,lower}));

fs.writeFileSync(path.join(out,"ResultJournalFields.lean"),require("./extract-result-journal.cjs")({ts,dsh,decl,only,call}));

fs.writeFileSync(path.join(out,"ResultEventFields.lean"),require("./extract-result-event.cjs")({ts,dsh,decl,only,call}));

fs.writeFileSync(path.join(out,"SignInExchangeProgram.ts"),
  require("./extract-signin-exchange.cjs")({ts,dsh,decl,only,call,field,lower}));

fs.writeFileSync(path.join(out,"SignInTransportProgram.ts"),
  require("./extract-signin-transport.cjs")({ts,dsh,decl,only,call,field,lower}));
