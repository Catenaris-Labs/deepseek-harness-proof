// Shared fixture for the stock Session constructor and append/commit methods.
module.exports = function journalSession(compiler,dsh,{now=Date.now,validate=()=>{}}={}) {
  const {file,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const source = file("core/session/src/index.ts");
  const members = source.statements.find(n => n.name?.text === "Session").members;
  const ctor = members.find(m => m.getText().startsWith("private constructor("));
  const selected = ["fromRestore","append","#appendEvents","#appendRecord","commit","publicationEntry"];
  const required = ["validateSessionHeader","validateRestoredSessionHeader","snapshotAppend","createAppendEvent"];
  const attachments = new WeakMap();
  const env = {
    attachments, Date:{now}, SessionSeq:x=>x, SessionLogOffset:x=>x, SESSION_FORMAT_VERSION:2,
    isAbsolute:require("node:path").isAbsolute, deepFreeze:Object.freeze,
    snapshotJsonValue:structuredClone, validateSessionEventData:validate, assertSessionEventEnvelope(){},
    assertPluginRecordEvent(){}, SurfaceManager:class {validateNext(){} prepareBatch(){return ()=>{};}},
    collectSessionCallbacks(){return [];}, invokeContainedSessionObservers(){},
  };
  const Session = load(declarations(source,required)+"\nclass Session {log=[]; get seq(){return this.log.length;}\n"+
    ctor.getText()+"\n"+members.filter(m=>m.body && selected.includes(m.name?.getText())).map(m=>m.getText()).join("\n")+
    '\nplugin(){return this.#appendRecord("fixture/record",{sample:true});} }',"Session",env);
  return {Session,attachments};
};
