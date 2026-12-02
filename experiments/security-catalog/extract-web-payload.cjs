// Translate the JSON-producing fragment of the two Web fetch calls. Unsupported
// expressions fail extraction. The variable environment is specific to each site.
module.exports = function emitWebPayload({ts,decl,call,field,sendSearch,searchProvider,searchOptions,transport,write}) {
  const q=JSON.stringify;
  function value(node,env) {
    const name=node.getText();
    if(Object.hasOwn(env,name))return env[name];
    if(ts.isStringLiteral(node))return "(toJson "+q(node.text)+")";
    if(ts.isArrayLiteralExpression(node))return "(Json.arr #["+node.elements.map(x=>value(x,env)).join(",")+"])";
    if(ts.isObjectLiteralExpression(node)){
      const groups=node.properties.map(p=>{
        if(ts.isSpreadAssignment(p)){
          const binding=env["..."+p.expression.getText()];
          if(!binding)throw Error("Unexpected JSON spread: "+p.getText());
          return binding;
        }
        const key=p.name.text;
        if(typeof key!=="string")throw Error("Unsupported object member: "+p.getText());
        return "[("+q(key)+","+value(p.initializer??p.name,env)+")]";
      });
      return "(Json.mkObj ("+groups.join(" ++ ")+"))";
    }
    if(ts.isTemplateExpression(node)&&node.templateSpans.length===1){
      const hole=node.templateSpans[0];
      if(hole.expression.getText()!=="request.query")throw Error(name);
      return "(toJson ("+q(node.head.text)+" ++ query ++ "+q(hole.literal.text)+"))";
    }
    throw Error("Untranslated Web payload expression: "+name);
  }
  const defs=["import Lean.Data.Json","namespace HarnessSecurity.WebRequestData","open Lean"];
  function emit(name,args,expr,env){defs.push("def "+name+" "+args+" : Json :=\n  "+value(expr,env));}
  emit("body","(model query : String) (tokens uses : Nat)",decl(sendSearch,"body").initializer,
    {"options.model":"(toJson model)","options.maxTokens":"(toJson tokens)","options.maxUses":"(toJson uses)"});
  emit("record","(endpoint version : String) (body : Json)",call(sendSearch,"options.recordRequest").arguments[0],
    {"endpoint":"(toJson endpoint)","options.apiVersion":"(toJson version)","body":"body"});
  for(const [module,method,name,params,env] of [
    [searchProvider,sendSearch,"messagesHeaders","(version : String)",{"options.apiVersion":"(toJson version)"}],
    [transport,decl(transport,"dispatchDeepSeekWeb"),"apiHeaders","(extra : List (String × Json))",{"...request.headers":"extra"}],
  ]){
    emit(name,"(auth : List (String × Json)) "+params,field(call(method,"fetch").arguments[1],"headers"),{
      "...auth.headers":"auth",USER_AGENT:"(toJson "+q(decl(module,"USER_AGENT").initializer.text)+")",...env});
  }
  const append=call(decl(searchOptions,"resolveOptions"),"ctx.get('agents')?.currentInitiator()?.session.append");
  defs.push("def recordTag := "+q(append.arguments[0].text));
  write(defs.concat("end HarnessSecurity.WebRequestData").join("\n")+"\n");
};
