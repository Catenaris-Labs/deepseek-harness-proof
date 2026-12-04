const assert=require("node:assert/strict");
module.exports=function objectLiteral(ts,name,root,bindings,{boolean=false,omit}={}){
    const used=new Set();
    let hasString=false;
    function emit(n){
      if(bindings.has(n)){const arg=bindings.get(n);used.add(arg);return arg;}
      if(boolean && (n.kind===ts.SyntaxKind.TrueKeyword||n.kind===ts.SyntaxKind.FalseKeyword))return "flag "+n.getText();
      if(ts.isStringLiteral(n)){hasString=true;return "str "+JSON.stringify(n.text);}
      if(ts.isObjectLiteralExpression(n)){
        const pairs=n.properties.filter(p=>p!==omit).map(p=>{
          assert.ok(ts.isShorthandPropertyAssignment(p)||ts.isPropertyAssignment(p),p.getText());
          assert.ok(ts.isIdentifier(p.name)||ts.isStringLiteral(p.name),p.name.getText());
          return "("+JSON.stringify(p.name.text)+","+emit(p.initializer??p.name)+")";
        });
        return "obj ["+pairs.join(",")+"]";
      }
      const key=n.getText(),arg=bindings.get(key);
      assert.ok(arg,"unmodeled leaf in "+name+": "+key);
      used.add(arg);
      return arg;
    }
    const body=emit(root),params=[...bindings.values()];
    assert.equal(used.size,params.length,name+" has an unreferenced input");
    return "def "+name+" {α : Type} ("+ (hasString?"str":"_str")+" : String → α) (obj : List (String × α) → α) "+(boolean?"(flag : Bool → α) ":"")+
      (params.length?"("+params.join(" ")+" : α) ":"")+": α := "+body;
  };
