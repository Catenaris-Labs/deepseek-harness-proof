// Retain the pinned branch predicates as LemmaScript functions. The loops
// consume ordered lists in PiBodyHelpers; verify their starts, directions,
// bounds, early returns and fallback at extraction.
const assert = require("node:assert/strict");
module.exports = function extract({ts,pi,decl,only}) {
  const models=pi("ai/src/models.ts"), cache=pi("ai/src/api/openai-prompt-cache.ts");
  const env=pi("ai/src/utils/provider-env.ts");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const statements=(node,expected)=>assert.deepEqual(node.body.statements.map(compact),expected);
  const lines=[];
  function pure(name,args,ty,expr){lines.push("function "+name+"("+args+"): "+ty+" {return "+expr+";}");}
  const limit=decl(cache,"OPENAI_PROMPT_CACHE_KEY_MAX_LENGTH").initializer;
  assert.ok(ts.isNumericLiteral(limit));
  statements(decl(cache,"clampOpenAIPromptCacheKey"),["if(key===undefined)returnundefined;",
    "constchars=Array.from(key);","if(chars.length<=OPENAI_PROMPT_CACHE_KEY_MAX_LENGTH)returnkey;",
    'returnchars.slice(0,OPENAI_PROMPT_CACHE_KEY_MAX_LENGTH).join("");']);
  pure("piCacheKeyLimit","","number",limit.text);
  const levels=decl(models,"EXTENDED_THINKING_LEVELS").initializer;
  assert.ok(ts.isArrayLiteralExpression(levels)&&levels.elements.every(ts.isStringLiteral));
  pure("piLevels","","string[]",JSON.stringify(levels.elements.map(n=>n.text)));
  const supported=decl(models,"getSupportedThinkingLevels"),[early,filter]=supported.body.statements;
  assert.equal(supported.body.statements.length,2);assert.equal(compact(early),'if(!model.reasoning)return["off"];');
  assert.equal(filter.expression.expression.getText(),"EXTENDED_THINKING_LEVELS.filter");
  const cb=filter.expression.arguments[0];
  statements(cb,["constmapped=model.thinkingLevelMap?.[level];","if(mapped===null)returnfalse;",
    'if(level==="xhigh"||level==="max")returnmapped!==undefined;',"returntrue;"]);
  pure("piLevelAllowed","level: string,disabled: boolean,missing: boolean","boolean",
    "!disabled && (!("+compact(cb.body.statements[2].expression)+") || !missing)");
  statements(decl(models,"clampThinkingLevel"),["constavailableLevels=getSupportedThinkingLevels(model);",
    "if(availableLevels.includes(level))returnlevel;","constrequestedIndex=EXTENDED_THINKING_LEVELS.indexOf(level);",
    'if(requestedIndex===-1)returnavailableLevels[0]??"off";',
    "for(leti=requestedIndex;i<EXTENDED_THINKING_LEVELS.length;i++){constcandidate=EXTENDED_THINKING_LEVELS[i];if(availableLevels.includes(candidate))returncandidate;}",
    "for(leti=requestedIndex-1;i>=0;i--){constcandidate=EXTENDED_THINKING_LEVELS[i];if(availableLevels.includes(candidate))returncandidate;}",
    'returnavailableLevels[0]??"off";']);
  const lookup=decl(env,"getProviderEnvValue");
  assert.equal(compact(lookup.body.statements[0].expression),'(env?.[name]||(typeofprocess!=="undefined"?process.env[name]:undefined)||getBunSandboxEnvValue(name)||undefined)');
  const fallback=decl(env,"getBunSandboxEnvValue"),[gate,init,result]=fallback.body.statements;
  assert.equal(fallback.body.statements.length,3);
  const skip=compact(gate.expression).replace('typeofprocess==="undefined"',"!present")
    .replace("!process.versions?.bun","!bun").replace("Object.keys(process.env).length>0","nonempty");
  assert.equal(skip,"!present||!bun||nonempty");
  pure("piSkipProcEnv","present: boolean,bun: boolean,nonempty: boolean","boolean",skip);
  assert.equal(compact(init.expression),"procEnvCache===null");
  assert.equal(compact(init.thenStatement.statements[0]),"procEnvCache=newMap();");
  const block=only(init,ts.isTryStatement);
  assert.equal(block.catchClause.block.statements.length,0);
  assert.equal(compact(block.tryBlock.statements[1]),'constdata=readFileSync("/proc/self/environ","utf-8");');
  const loop=only(block,ts.isForOfStatement);
  assert.equal(compact(loop.expression),'data.split("\\0")');
  assert.equal(compact(loop.statement.statements[0]),'constidx=entry.indexOf("=");');
  assert.equal(compact(loop.statement.statements[1]),"if(idx>0){procEnvCache.set(entry.slice(0,idx),entry.slice(idx+1));}");
  assert.equal(compact(result),"returnprocEnvCache.get(name);");
  const providers=decl(pi("ai/src/api/openai-responses.ts"),"OPENAI_TOOL_CALL_PROVIDERS").initializer;
  assert.equal(providers.expression.getText(),"Set");
  assert.ok(providers.arguments[0].elements.every(ts.isStringLiteral));
  pure("piToolProviders","","string[]",JSON.stringify(providers.arguments[0].elements.map(n=>n.text)));
  return lines.join("\n")+"\n";
};
