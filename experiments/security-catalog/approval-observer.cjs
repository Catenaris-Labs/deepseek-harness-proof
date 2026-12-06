// Observe the original callbacks at the existing expression sites. No
// observer adds an await or a Promise reaction to the service's clock.
const assert = require("node:assert/strict");
module.exports = function approvalObserver(compiler, dsh) {
  const {file, load, declarations} = require("./source-fixture.cjs")(compiler, dsh);
  const {decl, ts, only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const source = file("interaction/user-approval/src/index.ts");
  const decide=decl(source,"decide"),chain=decl(decide,"answer").initializer;
  const callbacks=chain.arguments,fn=decide.getText();
  const insertions=[
    [callbacks[0].body,'observe("answer",outcome,'+callbacks[0].body.getText()+')'],
    [callbacks[1].body,'observe("failed",undefined,'+callbacks[1].body.getText()+')'],
  ];
  for(const [marker,value] of [["abort","'cancelled'"],["deliver","outcome"]]){
    const resolver=only(decide,n=>ts.isCallExpression(n)&&n.expression.getText()==="resolve"&&n.arguments[0].getText()===value);
    insertions.push([resolver.arguments[0],'observe("'+marker+'",undefined,'+value+')']);
  }
  let transformed=fn;
  for(const [node,replacement] of insertions.sort((a,b)=>b[0].pos-a[0].pos)){
    const start=node.getStart()-decide.getStart(),end=node.end-decide.getStart();
    assert.equal(transformed.slice(start,end),node.getText());
    transformed=transformed.slice(0,start)+replacement+transformed.slice(end);
  }
  const vocab=load(declarations(source,["OUTCOMES"]),"OUTCOMES");
  const classText="class Service {"+decl(source,"request").getText()+"\n"+transformed+"}";
  return (observe, uuid, scopeTarget = () => undefined) => load(classText, "Service", {
    brandString: x => x, randomUUID: () => uuid, scopeTarget, OUTCOMES: vocab, observe,
  });
};
