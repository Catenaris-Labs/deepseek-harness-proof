const fs = require("node:fs/promises");
const path = require("node:path");
const assert = require("node:assert/strict");

module.exports = function fixture(compiler,dsh,out,format,zstd) {
  require("./extract-cold-rewrite.cjs")(compiler,dsh,out);
  const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
  const {file,methods,load,declarations} = require("./source-fixture.cjs")(compiler,dsh);
  const engine = file("session/session-persistence-jsonl/src/index.ts");
  const storage = file("session/session-persistence-jsonl/src/storage.ts");
  const contract = file("session/session-persistence/src/storage-contract.ts");
  const handle = only(storage, node => ts.isClassDeclaration(node) && node.name?.text === "JsonlSessionHandle");
  const validated = load(declarations(contract,["materializeAppendBatch","assertContiguous"]),
    "({materializeAppendBatch,assertContiguous})",{snapshotJsonValue:structuredClone});
  const Handle = load(handle.getText(), "JsonlSessionHandle", validated);
  const lean = ["import ColdRewrite", "open HarnessSecurity HarnessSecurity.ColdRewrite",
    "set_option maxRecDepth 12000","set_option maxHeartbeats 1600000"];
  const buffers = new Map();
  let checks = 0, scenarios = 0;
  function bytes(buf) {
    const key = buf.toString("hex");
    if (!buffers.has(key)) {
      const name = "b" + buffers.size;
      buffers.set(key,name);
      lean.push("private def " + name + " : LogScan.Bytes := [" + Array.from(buf).join(",") + "]");
    }
    return buffers.get(key);
  }
  const seqs = rows => "[" + rows.map(row => row.seq).join(",") + "]";
  const opt = n => n === undefined ? "none" : "(some " + n + ")";
  function observe(term, value) { lean.push("#guard ("+term+") == "+value); checks++; }

  async function sample({root,compression,dest,full,cold,device}) {
    const id = "case" + scenarios++;
    const batch = [0,1].map(i => ({seq:cold.events.length+i,time:2000+i,type:"agent/inbox/spliced",
      data:{target:"next-turn",start:0,inserted:[{role:"user",id:"resumed"+i,source:{kind:"user",rpcId:"fresh"+i},
        content:[{type:"text",text:"恢复 "+i}]}]}}));
    let fault, phase;
    const trace = [];
    const injected = new Error("fixture I/O failure");
    const Disk = methods(engine,["open","truncateTornTail","repair","persistBatch","encodeEventBatch","appendLines","rollbackAppend"],{
      ...format,...zstd,JsonlSessionHandle:Handle,dirname:path.dirname,name:"jsonl",
      async truncate(p,n) {
        assert.equal(p,dest); trace.push("trim");
        if (fault === "before") throw injected;
        await fs.truncate(p,n);
      },
      async open(p,flag) {
        assert.equal(p,dest);
        const h = await fs.open(p,flag);
        return {
          stat:() => h.stat(), close:() => h.close(), truncate:n => h.truncate(n),
          async writeFile(content) {
            if (flag === "a" && fault === phase+"Partial") {
              await h.writeFile(Buffer.from(content).subarray(0,5));
              throw injected;
            }
            await h.writeFile(content);
          },
          async sync() {
            if ((flag === "r+" && phase === "trim" && fault === "after") ||
                (flag === "a" && fault === phase+"Sync")) throw injected;
            await h.sync();
          }
        };
      }
    });
    const original = new Disk();
    const tracker = {pendingOf:() => undefined,claimWrite(){},adopt:h => h};
    const disk = Object.assign(original,{root,compression,coldLogMemo:new Map(),tracker,ctx:{logger:{warn(){}}},
      ensureRootEncoding:async () => {},findLog:async () => ({currentPath:dest}),
      requireStoredLog:async () => device().readStoredLog(dest,cold.meta.id),
      acquireLease:async () => ({release:async () => {}})});
    const persist = disk.persistBatch.bind(disk);
    disk.persistBatch = (header,rows,...args) => {
      phase = rows[0].seq < cold.events.length ? "replay" : "fresh";
      trace.push(phase);
      return persist(header,rows,...args);
    };
    const writer = await disk.open(cold.meta.id,"write");
    const old = id+"Old", enc = id+"Encode";
    const pending = seqs(cold.recoveredTail);
    lean.push("private def "+old+" : LogScan.Recovery Nat := ⟨⟨"+seqs(cold.events)+","+
      cold.inheritedEventCount+",0⟩,"+opt(cold.tornTruncateTo)+","+pending+"⟩");
    const codec = device();
    const encodedBatch = bytes(Buffer.from(await codec.encodeEventBatch(batch)));
    const encodedTail = cold.recoveredTail.length ? bytes(Buffer.from(await codec.encodeEventBatch(cold.recoveredTail))) : "[]";
    lean.push("private def "+enc+" (xs : List Nat) : LogScan.Bytes := if xs == "+seqs(batch)+
      " then "+encodedBatch+" else if xs == "+pending+" then "+encodedTail+" else []");
    let state = "opened "+bytes(full)+" "+old;
    const stateImage = async () => "⟨"+bytes(await fs.readFile(dest))+","+writer.state.cursor+","+
      opt(writer.state.tornTruncateTo)+","+(writer.state.recoveredTail === undefined ? "none" : "(some "+seqs(writer.state.recoveredTail)+")")+"⟩";
    observe(state,await stateImage());
    async function fromNewProcess() {
      const execFile = require("node:util").promisify(require("node:child_process").execFile);
      const child = await execFile(process.execPath,[process.argv[1],compiler,dsh,out,"--cold-read",root,dest,cold.meta.id,compression,"events"]);
      return JSON.parse(child.stdout);
    }
    const plans = ["empty","invalid"];
    if (cold.tornTruncateTo !== undefined) plans.push("before","after");
    if (cold.recoveredTail.length) plans.push("replayPartial","replaySync");
    plans.push("freshPartial","freshSync","ok");
    for (const name of plans) {
      fault = name; phase = "trim";
      trace.length = 0;
      const offered = name === "empty" ? [] : name === "invalid" ?
        [batch[0], {...batch[1], seq:batch[1].seq+1}] : batch;
      let success = true;
      try { await writer.append(offered); } catch (error) {
        if (name === "invalid") assert.match(error.message,/append seq mismatch/);
        else assert.equal(error,injected);
        success=false;
      }
      assert.equal(success,name === "empty" || name === "ok");
      const plan = {before:"{trim := .before}",after:"{trim := .after}",
        replayPartial:"{replay := .shortWrite 5}",replaySync:"{replay := .sync}",
        freshPartial:"{fresh := .shortWrite 5}",freshSync:"{fresh := .sync}"}[name] || "{}";
      const result = id+"R"+checks;
      lean.push("private def "+result+" := checkedRun id "+enc+" "+plan+" ("+state+") "+seqs(offered));
      observe(result,"."+ (success ? "ok " : "error ") + await stateImage());
      if (name === "empty" || name === "invalid") assert.deepEqual(trace,[]);
      state = "(match "+result+" with | .ok s | .error s => s)";
      if (cold.recoveredTail.length && (name === "after" || name === "freshPartial")) {
        const snapshot = await fromNewProcess();
        const expected = name === "after" ? cold.events.slice(0,cold.events.length - cold.recoveredTail.length) : cold.events;
        assert.deepEqual(snapshot,{events:expected,known:[false,false],inherited:cold.inheritedEventCount,tail:[]});
        if (name === "after") observe("("+state+").pending.map List.length","(some "+(cold.events.length-snapshot.events.length)+")");
      }
    }
    const again = await device().readStoredLog(dest,cold.meta.id);
    assert.deepEqual(again.events,[...cold.events,...batch]);
    assert.equal(again.tornTruncateTo,undefined);
    assert.deepEqual(again.recoveredTail,[]);
    observe("("+state+").cursor",String(again.events.length));
    assert.equal(again.inheritedEventCount,cold.inheritedEventCount);
    const fromProcess = await fromNewProcess();
    assert.deepEqual(fromProcess,{events:[...cold.events,...batch],known:[true,true],inherited:cold.inheritedEventCount,tail:[]});
  }
  async function finish() {
    assert.ok(scenarios > 0);
    await fs.writeFile(path.join(out,"ColdRewriteObservations.lean"),lean.join("\n")+"\n");
    console.log("Cold reopen, repair, retry and fresh-read observations:",checks,"across",scenarios,"files");
  }
  return {sample,finish};
};
