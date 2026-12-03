// Run the shipped editor, including its real YAML parser and rollback body. Model a single
// profile row, a file lock and one Loader entry. No real profile or filesystem state is edited.
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const {createRequire} = require("node:module");
const {isDeepStrictEqual} = require("node:util");
module.exports = function editorFactory(compiler,dsh) {
  const {file,load,methods,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const {parse} = require("../lemmascript-catalog/source.cjs")(compiler);
  const lookup = createRequire(path.resolve(dsh,"packages/boot/config-editor/package.json"));
  const packagePath = process.env.DSH_YAML_ROOT || "yaml";
  assert.equal(lookup(path.join(packagePath,"package.json")).version,"2.9.0");
  const yaml = lookup(packagePath);
  const include = parse(fs.readFileSync(path.join(dsh,"vendor/include/src/index.ts"),"utf8"));
  const parseEntryYaml = load(declarations(include,["JsExpr","yamlOptions","unresolvedAliases","parseEntryYaml"]),"parseEntryYaml",{
    ...yaml,isJsExpr:x=>x?.__jsExpr!==undefined
  });
  const tree=file("boot/config-editor/src/index.ts");
  const flatten=load(declarations(tree,["flatten"]),"flatten");
  return function makeEditor(base,initial,onLive) {
    const entry={id:"row-1",options:{id:"permission",name:"@deepseek-ai/dsh-permission-presets",config:initial},
      fiber:{state:"active",resolveConfig:next=>assert.deepEqual(next.presets,base.presets)}};
    const row=config=>({id:entry.options.id,name:entry.options.name,config});
    let disk=yaml.stringify(isDeepStrictEqual(base,initial)?[]:[row(initial)]);
    let original,attempts=[],argumentsWritten=[],failure,lock=Promise.resolve(),inside=false;
    const examine=doc=>{
      const parsed=parseEntryYaml(doc);
      assert.ok(Array.isArray(parsed));
      return parsed.findLast(x=>x.id==="permission")?.config??base;
    };
    // Return one already composed profile row. The real editor subsequently checks this row
    // against its candidate, before it can call writeFileAtomic.
    const Editor=methods(tree,["edit"],{...yaml,parseEntryYaml,flatten,join:path.join,isDeepStrictEqual,
      FiberState:{ACTIVE:"active"},Context:{root:Symbol("root")},loadProfileDirectory:()=>({}),
      composeEntries:layers=>layers.flat(),
      readProfilePatches:(_name,_profile,loaded)=>[row(loaded?examine(yaml.stringify(loaded.patches)):examine(disk))],
      withFileLock:(_path,body)=>{
        const job=lock.then(async()=>{
          assert.equal(inside,false); inside=true; original=disk; attempts=[];
          try{return await body();}finally{inside=false;}
        });
        lock=job.catch(()=>{});
        return job;
      },
      readFile:async()=>disk,
      writeFileAtomic:async(_path,text,options)=>{
        assert.equal(inside,true);assert.equal(options.mode,0o600);
        const phase=attempts.includes("write")?"restore":"write";
        attempts.push(phase);
        argumentsWritten.push(examine(text).defaultPreset);
        if(phase==="restore")assert.equal(text,original);
        if(failure?.has(phase))throw Error("fixture "+phase);
        disk=text;
      },
      reconcileProfilePatches:async(_root,patches,_name,ids)=>{
        assert.equal(inside,true);
        if(ids!==undefined || attempts.includes("restore")) {
          const phase=ids===undefined?"reactivate":"activate";
          if(ids)assert.deepEqual(ids,[entry.options.id]);
          else assert.deepEqual(patches[0].config,examine(original));
          attempts.push(phase);
          if(failure?.has(phase))throw Error("fixture "+phase);
        }
        entry.options.config=patches[0].config;
        onLive(entry.options.config);
      }
    });
    const editor=Object.assign(new Editor(),{ownerContext:{profileContext:{dir:"/offline"},get:()=>undefined},
      documentPath:"/offline/profile.yml",entries:()=>[entry],inherited:()=>base});
    return {editor,entry,attempts:()=>attempts,argumentsWritten:()=>argumentsWritten,
      refuse:phases=>{failure=new Set(phases);attempts=[];argumentsWritten=[];}};
  };
};
