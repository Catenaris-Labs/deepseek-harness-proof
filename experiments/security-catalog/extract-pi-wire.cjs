// The built-in Responses stream observer only records a parser decision.
// Pin that fact before comparing its encoded JSON with the ordinary algorithm.
const assert=require("node:assert/strict");
module.exports=function extract({ts,decl,only,sdk,undici}){
  const client=sdk("client.ts"), opts=sdk("internal/request-options.ts");
  const compact=n=>n.getText().replace(/\s+/g,"");
  const has=(n,...parts)=>{const t=compact(n);for(const part of parts)assert.ok(t.includes(part),part);};
  has(client,"this.#encoder=Opts.FallbackEncoder;");
  const build=only(client,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="buildRequest"&&n.body);
  const body=only(client,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="buildBody"&&n.body);
  has(body,'return{...this.#encoder({body,headers}),isStreamingBody:false};');
  const stop=decl(build,"stopObserving").initializer;
  has(stop,"Opts.observeJSONRequestBody(options.body,","jsonStream=value===true;","jsonRoot=value;",
    "jsonRootVisited=true;","jsonSerialized=true;");
  const observer=only(stop,n=>ts.isMethodDeclaration(n)&&n.name.getText()==="value");
  const ret=only(observer,ts.isReturnStatement);
  assert.equal(ret.expression.getText(),"undefined");
  const hit=only(observer,n=>ts.isIfStatement(n)&&n.expression.getText().includes("holder === jsonRoot")).expression;
  const test=compact(hit).replace("holder===jsonRoot","root");
  assert.equal(test,"root&&key==='stream'");
  has(build,"encodedBody=this.buildBody({options});","stopObserving?.();","inputOptions.stream=options.stream=jsonStream;");
  const enc=decl(opts,"FallbackEncoder");
  has(enc,"encoded=JSON.stringify(body);","encoded=JSON.stringify(body,function","letobserved=value;",
    "constreplacement=observer.value(this,key,observed);","if(replacement!==undefined){observed=replacement;}",
    "returnobserved;","body:encoded,");
  const transport=undici("lib/web/fetch/body.js");
  has(transport,"consttextEncoder=newTextEncoder()","source=object","typeofresult==='string'?textEncoder.encode(result):newUint8Array(result)");
  return "function piRootStream(root: boolean,key: string): boolean {return "+test+";}\n";
};
