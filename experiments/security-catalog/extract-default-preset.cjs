// Project the stock scalar default from the profile, controller and locked form edit.
const assert = require("node:assert/strict");
module.exports = ({ts,dsh,decl,call,only,field,base,webProfile,pinnedText,write}) => {
  const compact = n => n.getText().replace(/\s+/g,"");
  const check = (n,...pieces) => pieces.forEach(s => assert.ok(compact(n).includes(s),s));
  const ui = dsh("client/ui-permission-presets/src/client/settings-store.ts");
  const section = decl(ui,"PERMISSION_SETTINGS_NS").initializer.text;
  const select = call(decl(ui,"select"),"this.ctx.remote.settings.mutate");
  const [ns,ops,revision] = select.arguments;
  assert.equal(ns.getText(),"PERMISSION_SETTINGS_NS");
  const op = ops.elements[0];
  assert.equal(ops.elements.length,1);
  assert.equal(field(op,"op").text,"set");
  assert.equal(field(op,"value").getText(),"preset");
  assert.equal(revision.getText(),"view.revision");
  const path = field(op,"path").elements.map(n=>n.text);
  assert.deepEqual(path,["defaultPreset"]);
  const block = base.split("    - id: "+section+"\n")[1].split("\n    - id:")[0];
  assert.ok(block.includes("name: '@deepseek-ai/dsh-permission-presets'"));
  assert.ok(!block.includes("defaultPreset:"));
  const bundles = [...block.matchAll(/^          ([\w-]+):\n            sandbox: ([\w-]+)\n            approval: ([\w-]+)$/gm)];
  assert.equal(bundles.length,3);
  assert.ok(webProfile.includes("name: '@deepseek-ai/dsh-api-settings-controller'"));
  const controller = dsh("api/settings-controller/src/index.ts");
  const modes = ["update","replace","mutate"];
  modes.forEach(mode=>{
    const args=call(decl(controller,mode),"this.write").arguments.map(a=>a.getText());
    assert.deepEqual([args[0],args[1],args[3]],["ns","'"+mode+"'","expectedRevision"]);
    assert.equal(args[2],{update:"patch",replace:"section",mutate:"ops"}[mode]);
  });
  const dispatch=decl(controller,"write");
  modes.forEach(mode=>check(dispatch,"awaitsettings."+mode+"(namespace,input"));
  const forms=dsh("settings/settings/src/index.ts"), writeForm=decl(forms,"write");
  const revisionRule=only(decl(forms,"describe"),n=>ts.isVariableDeclaration(n)&&n.name.getText()==="revision"&&ts.isConditionalExpression(n.initializer)).initializer;
  assert.equal(compact(revisionRule),"previous===undefined?0:previous.revision+Number(previous.raw!==raw)");
  check(decl(forms,"describe"),"JSON.stringify([entry.fiber.uid,schema.toJSON(),entry.options.config??{}])");
  dsh("settings/settings/src/redact.ts");
  const edit=call(writeForm,"this.ownerContext.configEditor.edit");
  const callback=edit.arguments[1];
  const conflict=only(callback,n=>ts.isIfStatement(n)&&n.expression.getText().includes("descriptor.revision !== expected"));
  assert.ok(ts.isThrowStatement(conflict.thenStatement.statements[0]));
  assert.ok(conflict.end<call(callback,"change").getStart());
  check(writeForm,"row.options.id===ns","!isVolatilePath(schema,path)","this.describe().find(row=>row.ns===ns)");
  check(decl(forms,"update"),"mergeLayers(current,input)");
  check(decl(forms,"replace"),"mergeLayers(base,input)");
  check(decl(forms,"mutate"),"ops.reduce(","if(op.op==='set')returnapplyPathOp(value,op,schema)","member(node,key,true),base)");
  check(decl(dsh("settings/settings/src/schema.ts"),"isVolatilePath"),"if(schema.meta.volatile)returntrue");
  const editor=decl(dsh("boot/config-editor/src/index.ts"),"edit");
  const locked=call(editor,"withFileLock").arguments[1];
  const order=["reconcileProfilePatches(","if(!this.entries().includes(entry))","constnext=change(current,inherited)",
    "fiber.resolveConfig(next)","if(!isDeepStrictEqual(effective?.config??{},next))","awaitwriteFileAtomic(path,String(document)",
    "awaitreconcileProfilePatches(","awaitwriteFileAtomic(path,before,"];
  let pos=-1;
  for(const token of order) { pos=compact(locked).indexOf(token,pos+1); assert.ok(pos>=0,token); }
  const install=pinnedText("dsh:pnpm-lock.yaml");
  assert.match(install,/  packages\/boot\/config-editor:[\s\S]*?      yaml:\n        specifier: [^\n]+\n        version: 2\.9\.0/);
  pinnedText("dsh:vendor/include/src/index.ts");
  const reconcile=only(locked,n=>ts.isTryStatement(n)&&n.tryBlock.getText().includes("await reconcileProfilePatches("));
  const args=st=>st.expression.expression.arguments.map(a=>a.getText());
  const rollback=reconcile.catchClause.block.statements;
  assert.deepEqual(args(reconcile.tryBlock.statements[0]).slice(1),["patches","'dsh'","[entry.options.id]"]);
  assert.deepEqual(args(rollback[0]).slice(0,2),["path","before"]);
  assert.deepEqual(args(rollback[1]).slice(1),["beforePatches","'dsh'"]);
  assert.ok(ts.isThrowStatement(rollback[2]));
  // Compile the four external calls and the unconditional rethrow. Success continues
  // through the block. An exception in the try transfers to its own catch block.
  const firstWrite=only(locked,n=>ts.isAwaitExpression(n)&&ts.isCallExpression(n.expression)&&
    n.expression.expression.getText()==="writeFileAtomic"&&n.expression.arguments[1].getText()==="String(document)");
  assert.ok(firstWrite.end < reconcile.getStart());
  function phase(expression) {
    if(expression.expression.getText()==="writeFileAtomic")
      return expression.arguments[1].getText()==="before"?"restore":"write";
    assert.equal(expression.expression.getText(),"reconcileProfilePatches");
    return expression.arguments[1].getText()==="beforePatches"?"reactivate":"activate";
  }
  function compileEditor(result) {
    const finish=(log,accepted)=>result==="trace"?JSON.stringify(log):String(accepted);
    function walk(stmts,log,success,fail) {
      if(!stmts.length)return success(log);
      const [st,...rest]=stmts;
      const next=steps=>walk(rest,steps,success,fail);
      if(ts.isThrowStatement(st))return fail(log);
      if(ts.isTryStatement(st))return walk(Array.from(st.tryBlock.statements),log,next,
        steps=>walk(Array.from(st.catchClause.block.statements),steps,next,fail));
      const name=phase(st.expression.expression);
      const steps=log.concat(name),yes=next(steps),no=fail(steps);
      return yes===no?yes:"("+name+"Ok ? "+yes+" : "+no+")";
    }
    return walk([firstWrite.parent,reconcile],[],log=>finish(log,true),log=>finish(log,false));
  }
  const presets=dsh("interaction/permission-presets/src/index.ts");
  check(presets,"defaultPreset:z.string().volatile()","constdefaultPreset=config.defaultPreset.get()??inferredDefault",
    "if(!Object.hasOwn(this.presets,defaultPreset))","return{defaultPreset}");
  const rejected=conflict.expression.getText().replace("expected !== undefined","supplied").replace("descriptor.revision","actual");
  const fn=(n,args,type,expr)=>"function "+n+"("+args+"): "+type+" { return "+expr+"; }";
  write([fn("defaultRevisionConflict","supplied: boolean, expected: number, actual: number","boolean",rejected),
    fn("defaultEditorCalls","writeOk: boolean, activateOk: boolean, restoreOk: boolean","string[]",compileEditor("trace")),
    fn("defaultEditorAccepted","writeOk: boolean, activateOk: boolean","boolean",compileEditor("result")),
    fn("defaultSection","","string",JSON.stringify(section)),fn("defaultField","","string",JSON.stringify(path[0])),
    fn("defaultUpdate","","string",JSON.stringify(modes[0])),fn("defaultReplace","","string",JSON.stringify(modes[1])),
    fn("defaultMutate","","string",JSON.stringify(modes[2])),
    ...["Names","Sandboxes","Approvals"].map((n,i)=>fn("stockPreset"+n,"","string[]",JSON.stringify(bundles.map(b=>b[i+1]))))
  ].join("\n")+"\n");
};
