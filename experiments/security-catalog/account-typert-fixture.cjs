const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

// Run Typert's actual member discovery, decorator symbol resolution, binding,
// parameter inspection and invocation model construction. Non-routing codec
// contents, documentation and the global lookup registry are fixture boundaries.
module.exports = function accountMethods(compiler,dsh,z,onStateGraph){
  if(onStateGraph) compiler=process.env.DSH_TYPERT_PROJECT||path.resolve(dsh,"packages/typert/generator");
  const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
  if(onStateGraph) assert.equal(ts.version,"6.0.3");
  const {file,load,declarations,methods} = require("./source-fixture.cjs")(compiler,dsh);
  const accountDir=fs.realpathSync(path.join(dsh,"packages/account/deepseek-account"));
  const protocolDir=fs.realpathSync(path.join(dsh,"packages/typert/protocol"));
  const protocolName=JSON.parse(fs.readFileSync(path.join(protocolDir,"package.json"))).name;
  const files=fs.readdirSync(path.join(accountDir,"src")).filter(f=>f.endsWith(".ts")).map(f=>path.join(accountDir,"src",f));
  const opts={target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.ESNext,moduleResolution:ts.ModuleResolutionKind.Bundler,
    strictNullChecks:!!onStateGraph,paths:{[protocolName]:[path.join(protocolDir,"src/index.ts")]},types:[],noEmit:true};
  if(onStateGraph)opts.paths["@deepseek-ai/dsh-brand"]=[path.resolve(dsh,"packages/util/brand/src/index.ts")];
  const program=ts.createProgram(files,opts);
  const analyzer=file("typert/generator/src/analyzer.ts");
  const helpers=["memberName","stringLiteralValue","preferredDeclaration","isTypeDeclaration","optionalParent",
    "isRemoteSegment","visibilityOf","hasModifier","isStandardLibraryFile","slash"];
  const env=load(declarations(analyzer,helpers),"({"+helpers.join(",")+"})",{ts});
  const analyze=["collectInvocations","remoteMarker","remoteOptions","gatewayBinding","gatewayFieldBinding","gatewayServiceBinding",
    "gatewayBindingArguments","isTypeMetaSymbol","resolveSymbol","invocationModel","remoteResultType","isNeverType","requiredType",
    "symbolAtType","isWorkspaceClass","isGlobalAbortSignal","validateInvocationIdentity"];
  const Analyzer=methods(analyzer,analyze,{...env,ts,documentationOf:()=>({tags:[]})});
  let graph,stateKey;
  const a=Object.assign(new Analyzer(),{checker:program.getTypeChecker(),mode:"check",lookupDeclarations:()=>[],
    symbolId:symbol=>symbol.name,remoteBoundary(node,key){
      if(onStateGraph && key.endsWith("#account/getState:result")){
        graph=require("./account-state-codec.cjs")(require("./source-fixture.cjs")(compiler,dsh),ts,
          analyzer,node,this.checker,this);
        stateKey=key;
        return {typeSymbol:key,acceptsUndefined:false,codecType:graph.root};
      }
      return {typeSymbol:"account-fixture",acceptsUndefined:false};
    },location:()=>({}),fail:(_n,why)=>{throw Error(why);},
    registrationForFile(filename){
      const folder=[accountDir,protocolDir].find(dir=>filename.startsWith(dir+path.sep));
      return folder && {name:JSON.parse(fs.readFileSync(path.join(folder,"package.json"))).name};
    }});
  const registration=a.registrationForFile(files[0]);
  const srcFiles=files.map(f=>program.getSourceFile(f));
  assert.ok(srcFiles.every(Boolean));
  const invocations=a.collectInvocations(registration,srcFiles);
  a.validateInvocationIdentity([{invocations}]);
  const emitter=file("typert/generator/src/emitter.ts");
  const helpersForEmit=["quote","indent","strictCodec","parameterBoundaryKey","resultBoundaryKey"];
  const print=load(declarations(emitter,helpersForEmit),"({"+helpersForEmit.join(",")+"})");
  const Emitter=methods(emitter,["remoteInfoLiteral","invocationLiteral"],{...print,toolProjection:()=>undefined});
  const remoteInfo=file("typert/protocol/src/remote-info.ts");
  const create=load(remoteInfo.getText(),"createTypertRemoteInfo");
  const state=invocations.find(inv=>inv.method==="getState"&&inv.namespace==="account");
  let schema,stateResultKey;
  if(onStateGraph){
    assert.ok(graph&&state.result.typeSymbol===stateKey);
    stateResultKey=print.resultBoundaryKey(state);
    const emitted=graph.emit(state);
    schema=emitted.schema;
    onStateGraph({nodes:graph.nodes,root:graph.root,encoder:emitted.encoder});
  }
  const generated=new Emitter().remoteInfoLiteral({name:registration.name,invocations},
    {boundary:key=>key===stateResultKey?schema.boundary(key):"(() => z.unknown())",
      encoder:key=>key===stateResultKey?schema.encoder(key):undefined});
  const prelude=schema?.definitions.join("\n")??"";
  return load(prelude+"\nconst info = "+generated+";","info",{createTypertRemoteInfo:create,z}).descriptors;
};
