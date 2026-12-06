// The writer and cold parser run on the pinned DSH/YAML modules. Observe the
// layout inputs at the scalar writer; the concrete token span comes from the lexer.
const assert=require("node:assert/strict");
const path=require("node:path");
const {createRequire}=require("node:module");
const {oracle,literal:L}=require("./oracle.cjs");
const [compiler,dsh,out]=process.argv.slice(2);
const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
const read=(tree,names,env={})=>load(declarations(tree,names),"({"+names.join(",")+"})",env);
const {yaml,helpers}=require("./credential-ref-file-compare.cjs").localProvider({root:dsh,file,methods,read});
const req=createRequire(path.resolve(dsh,"packages/credentials/credentials-local/package.json"));
const pkg=path.dirname(req.resolve(path.join(process.env.DSH_YAML_ROOT||"yaml","package.json")));
const scalar=require(path.join(pkg,"dist/stringify/stringifyString.js"));
const proof=oracle(out,"GrantYamlObservations","GrantYaml",["open HarnessSecurity.GrantYaml",
  "set_option maxRecDepth 20000","set_option maxHeartbeats 6000000",
  'private def styleName : Style → String | .plain => "PLAIN" | .single => "QUOTE_SINGLE" | .double => "QUOTE_DOUBLE"']);
const key="deepseek-account-platform/default",origin="https://platform.deepseek.com";
const pathToToken=["records",key,"payload","token"];
const fresh="version: 1\n", existing="version: 1\n# existing entry\nrecords:\n  other/entry: {kind: grant, payload: false}\n";
const flow='version: 1\nrecords: {other/entry: {kind: grant, payload: false}}\n';
let current, layouts;
const original=scalar.stringifyString;
scalar.stringifyString=function(item,ctx,...rest) {
  if(item.value===current && !ctx.implicitKey) {
    assert.match(ctx.indent,/^ *$/);
    assert.equal(ctx.options.lineWidth,80);assert.equal(ctx.options.minContentWidth,20);
    assert.equal(ctx.actualString,true);
    const typed=ctx.doc.schema.tags.some(t=>t.default && t.tag!=="tag:yaml.org,2002:str" && t.test?.test(current));
    assert.ok(!ctx.doc.schema.compat);
    layouts.push({typed,flow:!!ctx.inFlow,indent:ctx.indent.length,start:ctx.indentAtStart});
  }
  return original.call(this,item,ctx,...rest);
};
const coverage=new Set();
function sample(before,token) {
  current=token;layouts=[];
  const text=helpers.renderRecord(before,key,{kind:"grant",payload:{version:1,token,issuer:origin}});
  const doc=yaml.parseDocument(text,{uniqueKeys:true,keepSourceTokens:true});
  assert.deepEqual(doc.errors,[]);
  const node=doc.getIn(pathToToken,true);
  const raw=node.srcToken.source;
  const stored=helpers.parseCredentialsDocument(text,"fixture.yaml").records.get(key);
  assert.equal(stored.payload.token,token);
  assert.equal(layouts.length,1);
  const {typed,flow,indent,start}=layouts[0],t=L(token),test="defaultTag";
  const style="(choose "+test+" "+flow+" "+t+")";
  proof.observe("defaultTag "+t,typed);
  proof.observe("styleName "+style,node.type);
  const native="(scalarText "+test+" "+flow+" "+indent+" "+(start==null?"none":"(some "+start+")")+" "+t+")";
  proof.observe('('+native+'.splitOn "\\n").toArray',raw.split("\n"));
  proof.observe("(decode "+test+" "+style+" "+JSON.stringify(raw)+").toList.toArray",[stored.payload.token]);
  coverage.add(node.type);
  if(raw.includes("\n"))coverage.add("folded");
  return text;
}
try {
  const tokens=new Set(["true","TRUE","tRuE","False","NULL","~","0x0A","0o777","42","-42","-.8e+2","+.Inf",".NaN",
    "019","0o","1e","+1.","?","-","end:","---head","...tail","a[b]","a}","a,b","A'B",'A"B',"'both\"",
    String.fromCharCode(...Array.from({length:94},(_,i)=>i+33))]);
  for(let i=33;i<=126;i++)tokens.add(String.fromCharCode(i));
  for(const token of tokens){sample(fresh,token);sample(flow,token);}
  for(const n of [62,69,70,71,72,73,74,79,80,81,140,141,142,143,144,212,310]) {
    for(const suffix of ["ab",'"b',"\\b","\\\\",'\\"',"'"]) {
      sample(existing,"#"+"x".repeat(n)+suffix+"z".repeat(82));
    }
  }
  const tags=yaml.parseDocument(fresh).schema.tags.filter(x=>x.default && x.test);
  const grammar=new Set();
  for(const sign of ["","+","-"]) for(const mantissa of ["0","10","01","0.","0.8",".8",".","0xA","0o7","0xg","0o8","Inf",".NAN"])
    for(const exp of ["","e0","E+20","e-0","e","E+","e2a"])grammar.add(sign+mantissa+exp);
  for(const token of grammar)proof.observe("defaultTag "+L(token),tags.some(t=>t.test.test(token)));
  let old=fresh;
  for(const t of ['A'.repeat(260),'#'+'\\"'.repeat(118),'"'+"X".repeat(180),"false","#'both\""]) old=sample(old,t);
  assert.deepEqual([...coverage].sort(),["PLAIN","QUOTE_DOUBLE","QUOTE_SINGLE","folded"].sort());
  console.log("Grant YAML:",proof.write(),"observations across scalar styles, core tags and line folds");
} finally {scalar.stringifyString=original;}
