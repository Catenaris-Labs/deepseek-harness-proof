const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");

// Run Typert's actual member discovery, decorator symbol resolution, binding,
// parameter inspection and invocation model construction. Non-routing codec
// contents, documentation and the global lookup registry are fixture boundaries.
module.exports = function accountMethods(compiler,dsh,z){
  const {ts} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file,load,declarations,methods} = require("./source-fixture.cjs")(compiler,dsh);
  const accountDir=fs.realpathSync(path.join(dsh,"packages/account/deepseek-account"));
  const protocolDir=fs.realpathSync(path.join(dsh,"packages/typert/protocol"));
  const protocolName=JSON.parse(fs.readFileSync(path.join(protocolDir,"package.json"))).name;
  const files=fs.readdirSync(path.join(accountDir,"src")).filter(f=>f.endsWith(".ts")).map(f=>path.join(accountDir,"src",f));
  const opts={target:ts.ScriptTarget.ES2022,module:ts.ModuleKind.ESNext,moduleResolution:ts.ModuleResolutionKind.Bundler,
    paths:{[protocolName]:[path.join(protocolDir,"src/index.ts")]},types:[],noEmit:true};
  const program=ts.createProgram(files,opts);
  const analyzer=file("typert/generator/src/analyzer.ts");
  const helpers=["memberName","stringLiteralValue","preferredDeclaration","isTypeDeclaration","optionalParent",
    "isRemoteSegment","visibilityOf","hasModifier","isStandardLibraryFile","slash"];
  const env=load(declarations(analyzer,helpers),"({"+helpers.join(",")+"})",{ts});
  const analyze=["collectInvocations","remoteMarker","remoteOptions","gatewayBinding","gatewayFieldBinding","gatewayServiceBinding",
    "gatewayBindingArguments","isTypeMetaSymbol","resolveSymbol","invocationModel","remoteResultType","isNeverType","requiredType",
    "symbolAtType","isWorkspaceClass","isGlobalAbortSignal","validateInvocationIdentity"];
  const Analyzer=methods(analyzer,analyze,{...env,ts,documentationOf:()=>({tags:[]})});
  const a=Object.assign(new Analyzer(),{checker:program.getTypeChecker(),mode:"check",lookupDeclarations:()=>[],
    symbolId:symbol=>symbol.name,remoteBoundary:()=>({typeSymbol:"account-fixture",acceptsUndefined:false}),location:()=>({}),fail:(_n,why)=>{throw Error(why);},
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
  const generated=new Emitter().remoteInfoLiteral({name:registration.name,invocations},
    {boundary:()=>"(() => z.unknown())",encoder:()=>undefined});
  return load("const info = "+generated+";","info",{createTypertRemoteInfo:create,z}).descriptors;
};
