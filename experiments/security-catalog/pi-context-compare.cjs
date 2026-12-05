// Run the pinned SessionManager entry points and the standalone builder.
const assert = require("node:assert/strict");
const [compiler, pi, out] = process.argv.slice(2);
const { file, load, methods, declarations } = require("./source-fixture.cjs")(compiler, pi);
const { literal, oracle } = require("./oracle.cjs");
const source = file("coding-agent/src/core/session-manager.ts");
const helpers = file("coding-agent/src/core/messages.ts");
const helperNames = ["createCustomMessage", "createBranchSummaryMessage", "createCompactionSummaryMessage"];
const helpersEnv = Object.fromEntries(helperNames.map(name => [name, load(declarations(helpers, [name]), name)]));
const names = ["buildEntryIndex", "buildSessionPath", "getSessionContextSettings",
  "sessionEntryToContextMessages", "buildContextEntries", "projectContextEntry", "buildSessionProjection"];
const code = names.map(name => {
  const defs = source.statements.filter(s => s.name?.text === name);
  assert.equal(defs.length, 1, name);
  return defs[0].getText();
}).join("\n");
const api = load(code, "({buildContextEntries,buildSessionProjection})", helpersEnv);
const Session = methods(source, ["_buildIndex","getEntries","buildContextEntries","buildSessionProjection","buildSessionContext"], api);
const timestamp = "2025-04-01T12:00:01.123Z";
const row = (id, parentId, type, fields) => ({id, parentId, type, timestamp, ...fields});
const msg = (id, parent, role, content, other) => row(id, parent, "message", {message:{role, content, ...other}});
const edit = (id, parent, targetId, replacement) => row(id, parent, "context_edit", {targetId, replacement});
const root = msg("a", null, "user", "hello");
const shared = [root, row("level","a","thinking_level_change",{thinkingLevel:"low"}),
  row("model","level","model_change",{provider:"test",modelId:"first"}),
  msg("sys","model","system",null), msg("answer","sys","assistant",null,{model:"second",provider:"test"}),
  msg("tool","answer","toolResult",undefined,{toolCallId:"call"}),
  row("custom","tool","custom_message",{customType:"note",display:true,details:null}),
  row("brief","custom","branch_summary",{summary:"earlier",fromId:"a"}),
  row("blank","brief","branch_summary",{summary:"",fromId:"a"})];
const checkpoint = (id,parent,firstKeptEntryId,systemMessage) => row(id,parent,"compaction",
  {summary:id,tokensBefore:12,firstKeptEntryId,systemMessage});
const left = [edit("e1","blank","answer",{content:"old"}), checkpoint("c1","e1","model"),
  edit("e2","c1","answer",{content:"revised"}),edit("e3","e2","tool",{content:"result"}),
  checkpoint("c2","e3","answer",{role:"system",content:"checkpoint"}),
  edit("e4","c2","custom",{content:[{type:"text",text:"updated"}]}),
  edit("e5","e4","brief",null),edit("e6","e5","sys",{content:"unchanged role"}),
  msg("leaf","e6","user",null)];
const right = [edit("right","a","a",null),row("side","right","model_change",{provider:"other",modelId:"other"})];
const fixtures = [
  [], shared, [...shared,...left], [...shared,...left,...right],
  [root,checkpoint("missing-kept","a","absent"),row("next","missing-kept","custom",{data:{note:1}})],
  [msg("orphan","unknown","user","tail")],
  [root,edit("hide","a","a",null),checkpoint("cut","hide","cut"),msg("new","cut","assistant",[])],
  [root, msg("a",null,"user","overwritten"), msg("child","a","assistant","reply")],
  [root, msg("system","a","system","system"),edit("system-edit","system","system",{content:"other"}),
    row("custom","system-edit","custom_message",{customType:"x",display:false,content:"base"}),
    edit("rev","custom","custom",{content:"custom replacement"}),edit("user","rev","a",{content:"user replacement"})]
];
const json = data => "(json " + literal(JSON.stringify(data)) + ")";
const defs = ["open PiContextProjection PiBranchFile Lean",
  "private def json (s : String) := (Json.parse s).toOption.getD .null",
  "private def millis (s : String) : Json := if s = "+literal(timestamp)+" then toJson "+Date.parse(timestamp)+" else .null"];
const checks = oracle(out, "PiContextObservations", "PiContextProjection", defs);
let cases = 0;
const header = {type:"session",id:"session",version:3};
for (const [i, rows] of fixtures.entries()) {
  const session = Object.assign(new Session(), {fileEntries:[header,...rows],byId:new Map(),
    labelsById:new Map(),labelTimestampsById:new Map()});
  session._buildIndex();
  const data = "rows"+i;
  defs.push("private def "+data+" : List Json := ["+rows.map(json).join(",")+"]");
  for (const leaf of new Set([null, undefined, "", "missing", ...rows.map(e=>e.id)])) {
    session.leafId = leaf;
    const projection = session.buildSessionProjection();
    const {entries,...context} = projection;
    assert.deepEqual(session.buildSessionContext(), context);
    assert.deepEqual(api.buildSessionProjection(rows,leaf), projection);
    assert.deepEqual(session.buildContextEntries(), entries.map(p=>p.sourceEntry));
    const request = leaf === null ? ".empty" : leaf === undefined ? ".latest" : "(.named "+literal(leaf)+")";
    const expression = "(restore millis ("+data+".foldl indexEntry (fun _ => none)) "+
      data+".getLast? "+rows.length+" "+request+").map asJson";
    checks.observe("("+expression+" == some "+json(projection)+")", true);
    cases++;
  }
}
console.log(checks.write()+" complete Pi session projections matched by the oracle across "+cases+" requests (Lean checks generated).");
