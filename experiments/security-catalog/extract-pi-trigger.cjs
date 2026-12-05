const assert = require("node:assert/strict");
module.exports = ({ts,pi,decl,only,lower,write}) => {
  const comp = pi("coding-agent/src/core/compaction/compaction.ts");
  pi("ai/src/utils/overflow.ts");
  pi("coding-agent/src/core/virtual-models.ts");
  const agent = pi("coding-agent/src/core/agent-session.ts");
  const usage = decl(comp,"calculateContextTokens").body.statements[0].expression;
  assert.equal(usage.operatorToken.kind,ts.SyntaxKind.BarBarToken);
  assert.equal(usage.left.getText(),"usage.totalTokens");
  const sum = lower(usage.right,{"usage.input":"input","usage.output":"output","usage.cacheRead":"read","usage.cacheWrite":"write"});
  const get = decl(comp,"getAssistantUsage");
  const checks = get.body.statements[0].thenStatement.statements[1].expression;
  const valid = lower(checks,{"assistantMsg.stopReason":"stop","calculateContextTokens(assistantMsg.usage)":"total","assistantMsg.usage":"present"});
  const estimate = decl(comp,"estimateProjectedContextTokens");
  const fresh = only(estimate,n=>ts.isIfStatement(n)&&n.thenStatement.getText()==="return estimate;").expression;
  const bad = only(estimate,n=>ts.isIfStatement(n)&&n.expression.getText().includes('entry.type === "context_edit"')).expression;
  const trigger = decl(comp,"shouldCompact").body.statements;
  assert.equal(trigger[0].expression.getText(),"!settings.enabled");
  const guarded = decl(agent,"_exceedsCompactionThreshold").body.statements;
  assert.equal(guarded[1].expression.expression.getText(),"shouldCompact");
  assert.equal(guarded[1].expression.arguments[0].getText(),"estimateProjectedContextTokens(projection, this.sessionManager.getBranch()).tokens");
  const route=decl(agent,"_installAgentRequestProjection").getText();
  assert.ok(route.includes("this._exceedsCompactionThreshold(route.model, projection)"));
  const before=decl(agent,"_compactBeforeNextAssistantResponse").body.statements;
  assert.equal(before[2].expression.getText(),"!model || isVirtualModel(model) || !this._exceedsCompactionThreshold(model, projection)");
  assert.equal(before[3].getText(),'await this._runAutoCompaction("threshold", false);');
  const fn=(name,params,type,body)=>"function "+name+"("+params+"): "+type+" { return "+body+"; }";
  const after=decl(agent,"_checkCompaction");
  const overflow=lower(decl(after,"contextOverflow").initializer,{"sameModel":"same","explicitOverflow":"explicit",
    "assistantRetainedForExplicitRecovery":"retained","assistantUsageMatchesProjection":"compatible",
    "isContextOverflow(assistantMessage, contextWindow)":"windowError"});
  const length=lower(decl(after,"recoverableLength").initializer,{"sameModel":"same","assistantIsProjected":"projected",
    "isRecoverableLength(assistantMessage, messageModel.maxTokens)":"lengthStop"});
  write([fn("ptOverflow","same: boolean,explicit: boolean,retained: boolean,compatible: boolean,windowError: boolean","boolean",overflow),
    fn("ptLength","same: boolean,projected: boolean,lengthStop: boolean","boolean",length),fn("ptUsage","total: number,input: number,output: number,read: number,write: number","number","total !== 0 ? total : "+sum),
    fn("ptValid","stop: string,present: boolean,total: number","boolean",valid),
    fn("ptInvalidates","tag: string","boolean",lower(bad,{"entry.type":"tag"})),
    fn("ptFresh","at: number,last: number","boolean",lower(fresh,{"usageEntryIndex":"at","latestInvalidatingEntryIndex":"last"})),
    fn("ptThreshold","enabled: boolean,count: number,window: number,reserve: number","boolean",
       "enabled && ("+lower(trigger[1].expression,{"contextTokens":"count","contextWindow":"window","settings.reserveTokens":"reserve"})+")"),
    fn("ptNoWindow","window: number","boolean",lower(guarded[0].expression,{"model.contextWindow":"window"}))
  ].join("\n")+"\n");
};
