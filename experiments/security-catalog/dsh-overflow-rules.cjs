// Read the finite predicate tables from the two pinned implementations.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const {createHash}=require("node:crypto");
module.exports=function overflowRules(compiler,dsh,pi){
  const {parse,ts,decl,only}=require("../lemmascript-catalog/source.cjs")(compiler);
  const {declarations,load}=require("./source-fixture.cjs")(compiler,dsh);
  const pins=require("./sources.json");
  function tree(root,project,file){
    const bytes=fs.readFileSync(path.join(root,file));assert.equal(createHash("sha256").update(bytes).digest("hex"),pins[project+":"+file]);
    return parse(bytes.toString());
  }
  const errors=tree(dsh,"dsh","packages/llm/llm/src/error.ts"),sdk=tree(pi,"pi","packages/ai/src/utils/overflow.ts");
  const regex=(s,n)=>load(declarations(s,[n]),n);
  function alternatives(n){
    if(ts.isBinaryExpression(n)&&n.operatorToken.kind===ts.SyntaxKind.BarBarToken)return [...alternatives(n.left),...alternatives(n.right)];
    assert.ok(ts.isCallExpression(n));assert.equal(n.expression.name.text,"test");assert.equal(n.arguments[0].text,"detail");
    const r=n.expression.expression;return [ts.isIdentifier(r)?regex(errors,r.text).toString():r.getText()];
  }
  const predicates=k=>alternatives(only(decl(errors,k),ts.isReturnStatement).expression);
  const body=decl(sdk,"isContextOverflow").body;
  let code=body.getText().replace(/\s/g,"");
  for(const check of ['if(message.stopReason==="error"&&message.errorMessage)','NON_OVERFLOW_PATTERNS.some((p)=>p.test(message.errorMessage!))',
    'if(!isNonOverflow)','OVERFLOW_PATTERNS.some((p)=>p.test(message.errorMessage!))','message.provider==="cerebras"&&CEREBRAS_BODYLESS_OVERFLOW_PATTERN.test(message.errorMessage)',
    'if(contextWindow&&message.stopReason==="stop")','message.usage.input+message.usage.cacheRead','inputTokens>contextWindow',
    'if(contextWindow&&message.stopReason==="length"&&message.usage.output===0)','message.usage.input+message.usage.cacheRead','inputTokens>=contextWindow*0.99','returnfalse']){
    const i=code.indexOf(check);assert.ok(i>=0,check);code=code.slice(i+check.length);
  }
  return {quota:predicates("isQuotaExceededError"),context:predicates("isContextWindowExceededError"),
    skip:regex(sdk,"NON_OVERFLOW_PATTERNS").map(String),overflow:regex(sdk,"OVERFLOW_PATTERNS").map(String),bodyless:regex(sdk,"CEREBRAS_BODYLESS_OVERFLOW_PATTERN").toString()};
};
