const assert = require("node:assert/strict");
module.exports = ({ts,pi,decl,only,lower,program,layout})=>{
  const comp=pi("coding-agent/src/core/compaction/compaction.ts");
  const utils=pi("coding-agent/src/core/compaction/utils.ts");
  pi("coding-agent/src/core/usage-totals.ts");
  const retry=pi("ai/src/utils/retry.ts"), transcript=pi("ai/src/utils/transcript.ts");
  const trunc=pi("coding-agent/src/core/tools/truncate.ts");
  const h=decl(comp,"generateSummaryWithUsage"),t=decl(comp,"generateTurnPrefixSummary");
  const compact=decl(comp,"compact"), run=decl(comp,"completeSummarization");
  const serial=decl(utils,"serializeConversation"),cut=decl(utils,"truncateForSummary");
  const fn=(name,args,type,body)=>"function "+name+"("+args+"): "+type+" { return "+body+"; }";
  const cond=(tree,match)=>only(tree,n=>ts.isIfStatement(n)&&match(n.expression.getText())).expression;
  const split=cond(compact,x=>x.includes("turnPrefixMessages.length"));
  const history=cond(compact,x=>x.includes("messagesToSummarize.length"));
  const failure=decl(comp,"getSummarizationFailure").body.statements;
  const rt=decl(retry,"retryAssistantCall");
  const stopRetry=cond(rt,x=>x.includes("attempt >= maxAttempts"));
  const tool=only(h,n=>ts.isCallExpression(n)&&n.expression.getText()==="response.content.some").arguments[0].body;
  assert.equal(tool.getText(),only(t,n=>ts.isCallExpression(n)&&n.expression.getText()==="response.content.some").arguments[0].body.getText());
  program([fn("srSplit","split: boolean,turn: number","boolean",lower(split,{"isSplitTurn":"split","turnPrefixMessages.length":"turn"})),
    fn("srHistory","count: number","boolean",lower(history,{"messagesToSummarize.length":"count"})),
    fn("srCap","","number",decl(utils,"TOOL_RESULT_MAX_CHARS").initializer.getText()),
    fn("srShort","units: number,cap: number","boolean",lower(cond(cut,x=>x.includes("text.length")),{"text.length":"units","maxChars":"cap"})),
    fn("piSummaryRejectStop","stop: string","boolean",failure.slice(0,2).map(s=>lower(s.expression,{"response.stopReason":"stop"})).join(" || ")),
    fn("srCall","tag: string","boolean",lower(tool,{"block.type":"tag"})),
    fn("srEndRetry","attempt: number,budget: number,transient: boolean","boolean",
      lower(stopRetry,{"maxAttempts":"budget","isRetryableAssistantError(response)":"transient"}))
  ].join("\n")+"\n");
  // Render only pinned literals, template substitutions and property names.
  const lit=JSON.stringify, lines=["import Lean.Data.Json","namespace HarnessSecurity.PiSummaryText"];
  function expr(n,bindings){
    if(ts.isStringLiteralLike(n)) return lit(n.text);
    assert.ok(ts.isTemplateExpression(n),n.getText());
    const parts=[lit(n.head.text)];
    for(const span of n.templateSpans){
      const key=span.expression.getText();assert.ok(Object.hasOwn(bindings,key),key);
      parts.push(bindings[key],lit(span.literal.text));
    }
    return parts.filter(x=>x!=='""').join(" ++ ")||'""';
  }
  function str(name,args,n,bindings={}){lines.push("def "+name+" "+args+" : String := "+expr(n,bindings));}
  for(const [name,key,tree] of [["systemPrompt","SUMMARIZATION_SYSTEM_PROMPT",utils],["initial","SUMMARIZATION_PROMPT",comp],
    ["updateInstructions","UPDATE_SUMMARIZATION_INSTRUCTIONS",comp],["turnInstructions","TURN_PREFIX_SUMMARIZATION_PROMPT",comp]])
    str(name,"",decl(tree,key).initializer);
  str("update","",decl(comp,"UPDATE_SUMMARIZATION_PROMPT").initializer,{UPDATE_SUMMARIZATION_INSTRUCTIONS:"updateInstructions"});
  const lhs=(tree,key,op)=>only(tree,n=>ts.isBinaryExpression(n)&&n.left.getText()===key&&n.operatorToken.kind===op);
  str("conversation","(s : String)",decl(h,"promptText").initializer,{conversationText:"s"});
  str("previous","(s : String)",only(h,n=>ts.isTemplateExpression(n)&&n.getText().includes("<previous-summary>")),{previousSummary:"s"});
  str("focus","(base extra : String)",lhs(h,"basePrompt",ts.SyntaxKind.EqualsToken).right,{basePrompt:"base",customInstructions:"extra"});
  str("turn","(s : String)",decl(t,"promptText").initializer,{conversationText:"s",TURN_PREFIX_SUMMARIZATION_PROMPT:"turnInstructions"});
  str("turnFocus","(base extra : String)",lhs(t,"promptText",ts.SyntaxKind.EqualsToken).right,{promptText:"base",customInstructions:"extra"});
  for(const [name,lead,variable] of [["userLine","[User]","content"],["assistantLine","[Assistant]","contentText(msg.content)"],
    ["callLine","[Assistant tool calls]",'toolCalls.join("; ")'],["resultLine","[Tool result]","truncateForSummary(content, TOOL_RESULT_MAX_CHARS)"]])
    str(name,"(s : String)",only(serial,n=>ts.isTemplateExpression(n)&&n.head.text.startsWith(lead)),{[variable]:"s"});
  str("arg","(k v : String)",only(serial,n=>ts.isTemplateExpression(n)&&n.head.text===""&&n.templateSpans[0].expression.getText()==="k"),{k:"k","JSON.stringify(v)":"v"});
  str("call","(name args : String)",only(serial,n=>ts.isTemplateExpression(n)&&n.head.text===""&&n.templateSpans[0].expression.getText()==="block.name"),
    {"block.name":"name",argsStr:"args"});
  str("truncated","(kept : String) (omitted : Nat)",only(cut,ts.isTemplateExpression),
    {"sliceHead(text, maxChars)":"kept",truncatedChars:"toString omitted"});
  const obj=decl(run,"requestOptions").initializer;
  const cache=obj.properties.find(p=>p.name?.text==="cacheRetention").initializer;
  assert.equal(obj.properties.find(p=>p.name?.text==="sessionId").initializer.getText(),"options.sessionId ?? uuidv7()");
  str("cache","",cache);
  const flat=n=>n.getText().replace(/\s+/g,"");
  assert.ok(flat(decl(comp,"buildSummarizationContext")).includes('normalizeContext({systemPrompt:SUMMARIZATION_SYSTEM_PROMPT,messages:[{role:"user",content:[{type:"text",text:promptText}],timestamp:Date.now(),},],})'));
  assert.ok(flat(decl(transcript,"normalizeContext")).includes("[initialMessage,...context.messages]"));
  assert.ok(flat(decl(trunc,"sliceHead")).includes("isHighSurrogate(text.charCodeAt(end-1))&&isLowSurrogate(text.charCodeAt(end))"));
  assert.ok(flat(run).includes("retryAssistantCall(produce,retry,requestOptions.signal,callbacks)"));
  lines.push("end HarnessSecurity.PiSummaryText");
  layout(lines.join("\n")+"\n");
};
