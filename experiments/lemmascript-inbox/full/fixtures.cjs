// Execute the original functions in isolation, retaining message objects and
// native JS Array.splice, Map iteration order, and Number.isSafeInteger.
const fs = require("node:fs");
const path = require("node:path");
const { createRequire } = require("node:module");
const { runInNewContext } = require("node:vm");
const [compiler, upstream] = process.argv.slice(2);
const ts = createRequire(path.resolve(compiler, "package.json"))("typescript");
function declaration(file, name) {
  const p = path.join(upstream, "packages/core/session/src", file);
  const src = ts.createSourceFile(p, fs.readFileSync(p, "utf8"), ts.ScriptTarget.Latest, true);
  return src.statements.find(n => ts.isFunctionDeclaration(n) && n.name.text === name).getText(src);
}
const js = ts.transpileModule(declaration("types.ts","queuedMoveSource") + "\n" +
  declaration("repair.ts","interruptedInboxRestores"), {
  compilerOptions: {target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.CommonJS}
}).outputText;
const recover = runInNewContext(js + "\ninterruptedInboxRestores", {exports: {}});
const m = (id, rev) => ({id, data: {rev, content: ["original", id]}});
const a = m("a",1), b = m("b",2), c = m("c",3);
const laneName = {step:"next-step", turn:"next-turn"};
const splice = (lane, start, count, inserted, outcome = null) =>
  ({tag:"agent/inbox/spliced",lane,start,count,inserted,outcome});
const move = (fromIndex,toIndex,id) => ({tag:"agent/inbox/moved",fromIndex,toIndex,id});
const admit = id => ({tag:"user/message",id});
let cases = 0, rejected = 0;
function fixture(name, events) {
  const decoded = events.map(e => ({lane:"step",start:0,count:0,inserted:[],outcome:null,id:"",
    fromIndex:0,toIndex:0,...e}));
  const input = decoded.map((e, seq) => {
    let data = {};
    if (e.tag === "agent/inbox/moved") data = {from:e.fromIndex,to:e.toIndex,message:m(e.id,999)};
    if (e.tag === "user/message") data = {id:e.id};
    if (e.tag === "agent/inbox/spliced") {
      data = {target:laneName[e.lane],start:e.start,inserted:e.inserted};
      if (e.count !== 0) data.removedCount = e.count;
      if (e.outcome !== null) data.outcome = e.outcome;
    }
    return {type:e.tag, seq, data};
  });
  let expected;
  try { expected = recover(input); }
  catch (err) {
    if (!String(err.message).startsWith("invalid persisted inbox move at session seq ")) throw err;
    expected = null;
    rejected++;
  }
  cases++;
  process.stdout.write(JSON.stringify({name, events:decoded, expected}) + "\n");
}

const push = (l,...ms) => splice(l,100,0,ms);
const claim = l => splice(l,0,10,[]);
const both = [push("turn",a,b),push("step",c),claim("turn"),claim("step")];
fixture("two lanes with distinct message payloads", both);
fixture("admit one", [...both,admit("b")]);
fixture("restore then reclaim appends at the end", [...both,push("turn",m("a",4)),claim("turn")]);
fixture("set existing ID updates value in-place", [push("step",a,b,m("a",4)),claim("step")]);
fixture("valid move retains the queued metadata", [push("turn",a,b),move(1,0,"b"),claim("step")]);
fixture("bad move ID", [push("turn",a),move(0,0,"b")]);
fixture("bad destination length", [push("turn",a),move(0,1,"a")]);
fixture("negative source", [push("turn",a),move(-1,0,"a")]);
fixture("canceled deletion", [push("turn",a),splice("turn",0,1,[],"canceled")]);
fixture("negative splice start", [push("turn",a,b,c),splice("turn",-2,1,[])]);
fixture("replacement", [push("turn",a,b),splice("turn",0,1,[c]),claim("turn")]);
fixture("overrun", [push("turn",a,b),splice("turn",-30,50,[])]);
fixture("negative removal count", [push("turn",a,b),splice("turn",0,-1,[]),claim("turn")]);
const actions = [push("turn",a,b),push("step",c),claim("turn"),claim("step"),admit("a"),
  move(0,0,"a"),...["turn/start","step/end","turn/end","irrelevant"].map(tag=>({tag}))];
function enumerate(prefix, depth) {
  fixture("schedule-"+cases, prefix);
  if (depth) for (const action of actions) enumerate([...prefix,action], depth-1);
}
enumerate([],3);
enumerate(both,3);
console.error(`TS oracle: ${cases - rejected} results, ${rejected} invalid moves`);
