// Compile the fixed select member with Typert's lookup discovery and descriptor
// emitter. Only portable primitive string boundaries occur in this signature.
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
module.exports=function descriptor(root,z){
  const compiler=process.env.DSH_TYPERT_PROJECT||path.join(root,"packages/typert/generator");
  const fx=require("./source-fixture.cjs")(compiler,root);
  const {ts}=require("../lemmascript-catalog/source.cjs")(compiler);
  assert.equal(ts.version,"6.0.3");
  const base=fs.realpathSync(root),folders=["preset/agent-preset-registry","core/agent","core/session","typert/protocol","util/brand"];
  const pkgs=folders.map(x=>{const dir=path.join(base,"packages",x);return {dir,name:require(path.join(dir,"package.json")).name};});
  const paths=Object.fromEntries(pkgs.flatMap(p=>[[p.name,[path.join(p.dir,"src/index.ts")]],[p.name+"/types",[path.join(p.dir,"src/types.ts")]]]));
  const entry=path.join(pkgs[0].dir,"src/index.ts");
  const program=ts.createProgram([entry],{paths,types:[],noEmit:true,strictNullChecks:true,target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.ESNext,moduleResolution:ts.ModuleResolutionKind.Bundler});
  const tree=fx.file("typert/generator/src/analyzer.ts"),checker=program.getTypeChecker();
  const get=(t,n,env={})=>fx.load(fx.declarations(t,n),"({"+n.join(",")+"})",env);
  const helpers=["memberName","stringLiteralValue","preferredDeclaration","isTypeDeclaration","optionalParent","isRemoteSegment","visibilityOf","hasModifier","isStandardLibraryFile","slash"];
  const Analyzer=fx.methods(tree,["remoteMarker","remoteOptions","gatewayBinding","gatewayFieldBinding","gatewayServiceBinding","gatewayBindingArguments","isTypeMetaSymbol","resolveSymbol","invocationModel","remoteResultType","isNeverType","requiredType","symbolAtType","isWorkspaceClass","isGlobalAbortSignal","lookupDeclarations","contextDeclarations","typeMetaMapMembers"],{...get(tree,helpers,{ts}),ts,documentationOf:()=>({tags:[]})});
  let stringGraph;
  const a=Object.assign(new Analyzer(),{checker,program,mode:"check",location:()=>({}),fail:(_n,m)=>{throw Error(m);},
    registrationForFile:f=>pkgs.find(p=>f.startsWith(p.dir+path.sep)),
    symbolId(sym){
      const decl=sym.declarations[0],pkg=this.registrationForFile(decl.getSourceFile().fileName);
      assert.ok(pkg,"unresolved nominal type "+sym.name);
      return pkg.name+(decl.getSourceFile().fileName.endsWith("/session/src/types.ts")?"/types":"")+"#"+sym.name;
    },
    remoteBoundary(node,key,requireNamed){
      const graph=require("./account-state-codec.cjs")(fx,ts,tree,node,checker,this);
      const resolved=graph.nodes.get(graph.root);
      if(stringGraph)assert.equal(graph.root,stringGraph.root);
      else stringGraph=graph;
      assert.equal(resolved.kind,"keyword");
      assert.equal(resolved.name,"string");
      const typeSymbol=requireNamed?this.symbolId(this.symbolAtType(node)):key;
      return {typeSymbol,acceptsUndefined:false,codecType:graph.root};
    }});
  const cls=program.getSourceFile(entry).statements.find(n=>n.name?.text==="AgentPresetRegistry");
  const member=cls.members.find(n=>n.name?.text==="select");
  const inv=a.invocationModel(pkgs[0],a.gatewayBinding(cls),member,a.remoteMarker(member));
  const emitter=fx.file("typert/generator/src/emitter.ts");
  const Emitter=fx.methods(emitter,["remoteInfoLiteral","invocationLiteral"],{...get(emitter,["quote","indent","strictCodec","parameterBoundaryKey","resultBoundaryKey"]),toolProjection:()=>undefined});
  const {schema}=stringGraph.emit(inv);
  const code=new Emitter().remoteInfoLiteral({name:pkgs[0].name,invocations:[inv]},schema);
  const createTypertRemoteInfo=fx.load(fx.file("typert/protocol/src/remote-info.ts").getText(),"createTypertRemoteInfo");
  return fx.load(schema.definitions.join("\n")+"\nconst info="+code+";","info",{z,createTypertRemoteInfo}).descriptors[0];
};
