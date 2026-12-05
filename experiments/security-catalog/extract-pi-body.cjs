// Translate the record/branch fragment used by the pinned Responses builder.
// Every statement is consumed; unsupported syntax and unresolved names fail.
const assert = require("node:assert/strict");

module.exports = function translate({ts, decl, pi, only}) {
  const provider = pi("ai/src/api/openai-responses.ts");
  const simple = pi("ai/src/api/simple-options.ts");
  const imports = new Map([
    ["prepareResponsesPrompt","prompt"], ["getProviderEnvValue","envValue ambient"],
    ["clampOpenAIPromptCacheKey","cacheKey"], ["clampThinkingLevel","clampLevel"],
    ["Math.max","Value.maxNum"],
  ]);
  const functions = ["resolveCacheRetention","getPromptCacheRetention","getPromptCacheOptions",
    "resolveSamplingParams","getConfigurationUpdateEffort","buildParams"];
  const translated = new Set();
  const fields = require("./extract-pi-responses.cjs").publicBuilder(ts,provider,decl,only).reads;
  const separate = fields.filter(f=>f!=="cacheRetention"&&f!=="env");
  const names = new Map([["OPENAI_TOOL_CALL_PROVIDERS","(Value.arr (Pure.piToolProviders.toList.map Value.str))"],["undefined","Value.undef"]]);
  const q = JSON.stringify;
  const variable = name => "v_"+name;
  const app = (head,args) => "("+[head,...args].join(" ")+")";
  const prop = (obj,name) => app("Value.get",[obj,q(name)]);
  const truth = e => app("Value.truth",[e]);
  for (const name of ["CONFIGURATION_UPDATE_REQUEST_EFFORT","OPENAI_RESPONSES_MIN_OUTPUT_TOKENS"]) {
    const init=decl(provider,name).initializer;
    if(ts.isStringLiteral(init)) names.set(name,app("Value.str",[q(init.text)]));
    else {assert.ok(ts.isNumericLiteral(init));names.set(name,app("Value.num",[init.text]));}
  }
  function expr(n,locals,rawOptions=false) {
    const sub = e => expr(e,locals,rawOptions);
    if(ts.isParenthesizedExpression(n)||ts.isAsExpression(n)) return sub(n.expression);
    if(ts.isIdentifier(n)) {
      assert.notEqual(n.text,"options","An entire options object escaped the field projection");
      const value=locals.has(n.text)?variable(n.text):names.get(n.text);
      assert.ok(value,"Unbound "+n.text);return value;
    }
    if(n.kind===ts.SyntaxKind.NullKeyword) return "Value.null";
    if([ts.SyntaxKind.TrueKeyword,ts.SyntaxKind.FalseKeyword].includes(n.kind))return "(Value.bool "+n.getText()+")";
    if(ts.isNumericLiteral(n))return "(Value.num "+n.text+")";
    if(ts.isStringLiteral(n))return "(Value.str "+q(n.text)+")";
    if(ts.isPropertyAccessExpression(n)){
      if(n.expression.getText()==="options") {
        if(rawOptions)return prop("raw",n.name.text);
        assert.ok(separate.includes(n.name.text));return "v_options.x_"+n.name.text;
      }
      return prop(sub(n.expression),n.name.text);
    }
    if(ts.isElementAccessExpression(n))return app("Value.atKey",[sub(n.expression),sub(n.argumentExpression)]);
    if(ts.isPrefixUnaryExpression(n)&&n.operator===ts.SyntaxKind.ExclamationToken)
      return "(Value.bool (!"+truth(sub(n.operand))+"))";
    if(ts.isArrayLiteralExpression(n))return "(Value.arr ["+n.elements.map(sub).join(",")+"])";
    if(ts.isObjectLiteralExpression(n)) {
      let acc="(Value.obj [])";
      for(const p of n.properties) {
        if(ts.isSpreadAssignment(p)) acc=app("Value.assign",[acc,sub(p.expression)]);
        else {
          assert.ok(ts.isPropertyAssignment(p)||ts.isShorthandPropertyAssignment(p),p.getText());
          assert.ok(ts.isIdentifier(p.name),p.getText());
          acc=app("Value.put",[acc,q(p.name.text),sub(p.initializer??p.name)]);
        }
      }
      return acc;
    }
    if(ts.isConditionalExpression(n))return "(if "+truth(sub(n.condition))+" then "+sub(n.whenTrue)+" else "+sub(n.whenFalse)+")";
    if(ts.isBinaryExpression(n)){
      const a=sub(n.left),b=sub(n.right);
      switch(n.operatorToken.getText()){
        case "===": return app("Value.bool",[app("Value.scalarEq",[a,b])]);
        case "!==": return "(Value.bool (!"+app("Value.scalarEq",[a,b])+"))";
        case "??": return app("Value.coalesce",[a,b]);
        case "&&": return "(if "+truth(a)+" then "+b+" else "+a+")";
        case "||": return "(if "+truth(a)+" then "+a+" else "+b+")";
        case ">": return app("Value.bool",[app("Value.greater",[a,b])]);
      }
    }
    if(ts.isCallExpression(n)){
      const fn=n.expression.getText();
      if(fn==="isChatGPTSignIn") {
        assert.deepEqual(n.arguments.map(x=>x.getText().replaceAll("?.",".")),["model","options.apiKey"]);
        return "(Value.bool signed)";
      }
      if(fn==="resolveCacheRetention"){
        assert.deepEqual(n.arguments.map(x=>x.getText()),["options?.cacheRetention","options?.env"]);
        return "v_options.effectiveRetention";
      }
      if(translated.has(fn))return app(fn,["prompt","signed",...n.arguments.map(sub)]);
      if(imports.has(fn))return app(imports.get(fn),n.arguments.map(sub));
    }
    throw Error("Unsupported expression "+n.getText());
  }
  function statements(nodes,scope,indent,stages) {
    const lines=[];
    const emit=s=>lines.push(" ".repeat(indent)+s);
    const sub=n=>expr(n,scope);
    for(const s of nodes) {
      if(ts.isVariableStatement(s)) {
        assert.equal(s.declarationList.declarations.length,1);
        const d=s.declarationList.declarations[0];
        if(ts.isIdentifier(d.name)&&d.name.text==="params"){
          assert.ok(ts.isObjectLiteralExpression(d.initializer));
          const initial=d.initializer.properties.map(p=>{
            assert.ok((ts.isPropertyAssignment(p)||ts.isShorthandPropertyAssignment(p))&&ts.isIdentifier(p.name));
            return [p.name.text,sub(p.initializer??p.name)];
          });
          assert.equal(new Set(initial.map(([k])=>k)).size,initial.length);
          emit("let mut v_params : List (String × Value) := ["+initial.map(([k,v])=>"("+q(k)+","+v+")").join(",")+"]");
          scope.add("params");continue;
        }
        const value=sub(d.initializer);
        if(ts.isObjectBindingPattern(d.name)) {
          emit("let parts := "+value);
          for(const e of d.name.elements){
            assert.ok(ts.isIdentifier(e.name)&&!e.propertyName&&!e.initializer&&!e.dotDotDotToken);
            emit("let "+variable(e.name.text)+" := "+prop("parts",e.name.text));scope.add(e.name.text);
          }
        } else {
          assert.ok(ts.isIdentifier(d.name));const name=d.name.text;
          emit("let "+variable(name)+" := "+value);scope.add(name);
        }
      } else if(ts.isReturnStatement(s)) emit("return "+sub(s.expression));
      else if(ts.isIfStatement(s)){
        if(stages && scope.has("params")) {
          // A top-level conditional updates only params. Keep each update as
          // a named function so a field proof need not enumerate all paths.
          const body = statements([s],new Set(scope),2);
          const assignment = body.join("\n").match(/Value\.setField "([^"]+)"/);
          const label = assignment ? assignment[1] : "sampling";
          const name = "responseApply_"+label;
          const dependencies = [...scope].filter(k => k!=="params" &&
            new RegExp("\\bv_"+k+"\\b").test(body.join("\n")));
          const params = dependencies.map(k=>"("+variable(k)+" : "+(k==="options"?"BodyOptions":"Value")+")");
          assert.ok(!/\b(prompt|signed|ambient)\b/.test(body.join("\n")),s.getText());
          stages.push("def "+name+" (initial : List (String × Value)) "+params.join(" ")+
            " : List (String × Value) := Id.run do","  let mut v_params := initial",...body,"  return v_params","");
          emit("v_params := "+[name,"v_params",...dependencies.map(variable)].join(" "));
          continue;
        }
        const branch=b=>statements(ts.isBlock(b)?b.statements:[b],new Set(scope),indent+2);
        emit("if "+truth(sub(s.expression))+" then");lines.push(...branch(s.thenStatement));
        if(s.elseStatement){emit("else");lines.push(...branch(s.elseStatement));}
      } else if(ts.isExpressionStatement(s)){
        const e=s.expression;
        if(ts.isCallExpression(e)&&e.expression.getText()==="Object.assign"){
          assert.equal(e.arguments.length,2);assert.equal(e.arguments[0].getText(),"params");
          emit("v_params := "+app("Value.assignFields",e.arguments.map(sub)));
        } else{
          assert.ok(ts.isBinaryExpression(e)&&e.operatorToken.kind===ts.SyntaxKind.EqualsToken&&
            ts.isPropertyAccessExpression(e.left)&&e.left.expression.getText()==="params",s.getText());
          emit("v_params := "+app("Value.setField",[q(e.left.name.text),sub(e.right),"v_params"]));
        }
      } else throw Error("Unsupported statement "+s.getText());
    }
    return lines;
  }
  const output=["import PiBodyHelpers","namespace HarnessSecurity.PiBody","set_option linter.unusedVariables false"];
  for(const name of functions){
    const f=decl(name==="resolveSamplingParams"?simple:provider,name);
    const args=f.parameters.map(p=>{assert.ok(ts.isIdentifier(p.name));return p.name.text;});
    const host=name==="resolveCacheRetention"?"(ambient : Ambient)":"(prompt : Prompt) (signed : Bool)";
    const signature=host+" "+args.map(n=>"("+variable(n)+" : "+(n==="options"?"BodyOptions":"Value")+")").join(" ");
    const body=name==="buildParams";
    const stages=[];
    const translatedBody=statements(f.body.statements,new Set(args),2,body?stages:undefined);
    output.push(...stages,"def "+(body?"buildParamsFields":name)+" "+signature+
      " : "+(body?"List (String × Value)":"Value")+" := Id.run do",
      ...translatedBody,"");
    if(body)output.push("def buildParams "+signature+" : Value := .obj (buildParamsFields prompt signed "+
      args.map(variable).join(" ")+")","");
    if(name==="resolveCacheRetention"){
      output.push("structure BodyOptions where","  effectiveRetention : Value",...separate.map(f=>"  x_"+f+" : Value"),
        "", "def effective (ambient : Ambient) (v : Value) := resolveCacheRetention ambient (v.get \"cacheRetention\") (v.get \"env\")",
        "def readOptions (ambient : Ambient) (v : Value) : BodyOptions := ⟨effective ambient v,",
        "  "+separate.map(f=>prop("v",f)).join(",")+"⟩","");
    }
    translated.add(name);
  }
  // streamSimple computes sampling once in buildBaseOptions, then stream's
  // request builder merges those options again. Check both transfer sites.
  const baseOptions=decl(simple,"buildBaseOptions");
  const sampling=decl(baseOptions,"samplingParams").initializer;
  assert.equal(sampling.expression.getText(),"resolveSamplingParams");
  const baseResult=baseOptions.body.statements.at(-1).expression;
  const transferred=baseResult.properties.filter(p=>p.name?.text==="samplingParams");
  assert.equal(transferred.length,1);assert.ok(ts.isShorthandPropertyAssignment(transferred[0]));
  assert.ok(!baseResult.properties.some(ts.isSpreadAssignment));
  const streamSimple=decl(provider,"streamSimple").initializer.body;
  const base=decl(streamSimple,"base").initializer.expression;
  assert.deepEqual(base.properties.map(p=>p.getText()),["...buildBaseOptions(model, context, options, options?.apiKey)","toolChoice: options?.toolChoice"]);
  const final=streamSimple.statements.at(-1).expression;
  assert.equal(final.expression.getText(),"stream");
  assert.deepEqual(final.arguments[2].expression.properties.map(p=>p.getText()),["...base","reasoningEffort"]);
  const clamped=decl(streamSimple,"clampedReasoning").initializer;
  const effort=decl(streamSimple,"reasoningEffort").initializer;
  output.push("def simpleSampling (prompt : Prompt) (signed : Bool) (v_model raw : Value) : Value :=",
    "  "+expr(sampling,new Set(["model"]),true),
    "def simpleEffort (v_model raw : Value) : Value :=",
    "  let v_clampedReasoning := "+expr(clamped,new Set(["model"]),true),
    "  "+expr(effort,new Set(["clampedReasoning"]),true),"");
  return output.concat("end HarnessSecurity.PiBody","").join("\n");
};
