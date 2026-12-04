// Extract the resolved unary result graph with Typert's own face analyzer.
// Documentation and source locations don't participate in codec selection.
module.exports=function accountStateCodec(fx,ts,tree,node,checker,opts){
  const {load,file,methods,declarations}=fx;
  const Analyzer=methods(tree,["resolvedRemoteCodecType","assertRemoteJsonType","isRemoteByteArray",
    "isRemotePhantomConstraint","includesRemoteAbsence","allocateNodeId","addNode","resolveSymbol"],{
    ts,EMPTY_DOCUMENTATION:{tags:[]},documentationOf:()=>({tags:[]}),
    ...load(declarations(tree,["isTypeDeclaration","preferredDeclaration","hasModifier","isStandardLibraryFile"]),
      "({preferredDeclaration,hasModifier,isStandardLibraryFile})",{ts})});
  const a=Object.assign(new Analyzer(),{checker,nodes:new Map(),nodeOrdinals:new Map(),
    registrationForFile:opts.registrationForFile,locationKey:()=>"result",location:()=>({}),
    fail:(_site,why)=>{throw Error(why);}});
  const root=a.resolvedRemoteCodecType(node,checker.getTypeFromTypeNode(node),"undefined-or-void",true);
  const emitter=file("typert/generator/src/emitter.ts"),model=file("typert/generator/src/model.ts");
  const childTypeNodeIds=load(declarations(model,["childTypeNodeIds"]),"childTypeNodeIds");
  const containsBytes=load(declarations(emitter,["containsBytes"]),"containsBytes",{childTypeNodeIds});
  const rendererSource=file("typert/generator/src/renderer.ts");
  const typeClass=(src,name)=>src.statements.find(n=>n.name?.text===name).getText();
  const Renderer=load(declarations(rendererSource,["nodeSignatures"])+"\n"+typeClass(rendererSource,"TypeGraphRenderer"),"TypeGraphRenderer",{childTypeNodeIds});
  const renderer=new Renderer({nodes:[...a.nodes.values()],declarations:[]});
  const emitHelpers=["quote","safeIdentifier","indent","resultBoundaryKey","parameterBoundaryKey",
    "invocationBoundaryRoots","invocationSchemas","RESULT_SNAPSHOT"];
  const emitterCode=declarations(emitter,emitHelpers)+
    "\n"+typeClass(emitter,"ResultEncoderEmitter")+"\n"+typeClass(emitter,"SchemaEmitter");
  const tools=load(emitterCode,"({invocationBoundaryRoots,invocationSchemas,resultBoundaryKey})",{containsBytes});
  function emit(invocation){
    const schema=tools.invocationSchemas(renderer,[],tools.invocationBoundaryRoots([invocation]));
    return {schema,encoder:schema.encoder(tools.resultBoundaryKey(invocation))};
  }
  return {root,nodes:a.nodes,emit};
};
