// Execute the unchanged method bodies with deterministic loader/signal outcomes.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler, pi, dsh, out] = process.argv.slice(2);
const fixture = require("./source-fixture.cjs");
const { ts, only } = require("../lemmascript-catalog/source.cjs")(compiler);
const { literal } = require("./oracle.cjs");
const ps = fixture(compiler, pi),
  ds = fixture(compiler, dsh);
const tree = ps.file("coding-agent/src/core/auth-storage.ts");
const local = ds.file("credentials/credentials-local/src/index.ts");
const brands = ds.file("credentials/credentials/src/index.ts");
const brandString = ds.load(ds.declarations(ds.file("util/brand/src/index.ts"), ["brandString"]), "brandString");
const parser = ds.load(
  ds.declarations(brands, ["KEY_SEGMENT_PATTERN", "credentialKey", "parseCredentialKey"]),
  "parseCredentialKey",
  { brandString },
);
const result = ["import CredentialList", "open HarnessSecurity.CredentialListIR HarnessSecurity.CredentialList"];
const owner = (tree, name) => only(tree, (n) => ts.isClassDeclaration(n) && n.name?.text === name);
const list = (xs) => "[" + xs.join(", ") + "]";
const pair = ([a, b]) => "(" + literal(a) + ", " + literal(b) + ")";
const fixtures = [
  [],
  [["one/a", "api_key"]],
  [
    ["org/second", "oauth"],
    ["org/first", "api_key"],
  ],
  [
    ["key/ok", "oauth"],
    ["bad", "api_key"],
    ["also/bad/shape", "oauth"],
  ],
  [["Bad/id", "api_key"]],
  [
    ["z", "api_key"],
    ["10", "oauth"],
    ["2", "api_key"],
  ],
];
const guardModes = [undefined, {}, { stops: [] }, { stops: ["before"] }, { stops: [null, "after"] }];
let count = 0;
async function trial(name, rows, stop, failedRead, payload) {
  const trace = [];
  const isLocal = name === "dshLocal";
  const source = isLocal ? "localMap" : name === "piStored" ? "piLatest" : "piLoad";
  const data = new Map(
    rows.map(([id, tag]) => [
      id,
      isLocal ? { kind: tag, key: payload } : { type: tag, key: payload, access: payload, refresh: payload },
    ]),
  );
  const supply = () => {
    trace.push(".read ." + source);
    if (failedRead) throw new Error("read failed");
    return isLocal ? data : Object.fromEntries(data);
  };
  let method, receiver;
  if (isLocal) {
    const Store = ds.methods(owner(local, "LocalCredentialProvider"), ["listRecords"], {
      parseCredentialKey: parser,
      Promise: {
        resolve(value) {
          trace.push(".resolve");
          return Promise.resolve(value);
        },
      },
    });
    receiver = {
      get records() {
        return supply();
      },
    };
    method = Store.prototype.listRecords;
  } else {
    const cls = owner(tree, name === "piStored" ? "AuthStorage" : "ReadOnlyAuthStorage");
    const Store = ps.methods(cls, ["list"]);
    method = Store.prototype.list;
    receiver = {
      load: supply,
      readLatestData: async (opts) => {
        assert.equal(opts, options);
        return supply();
      },
    };
  }
  let index = 0;
  const options = stop?.stops
    ? {
        signal: {
          throwIfAborted() {
            trace.push(".guardSignal");
            const message = stop.stops[index++];
            if (message) throw new Error(message);
          },
        },
      }
    : stop;
  const reason = (e) => literal(e.name + ": " + e.message);
  let outcome, promise;
  try {
    promise = method.call(receiver, options);
  } catch (e) {
    outcome = ".threw " + reason(e);
  }
  if (promise) {
    assert.equal(typeof promise.then, "function");
    try {
      const value = await promise;
      outcome = ".fulfilled " + list(value.map((row) => list(Object.entries(row).map(pair))));
    } catch (e) {
      outcome = ".rejected " + reason(e);
    }
  }
  // The model receives native enumeration order at the storage boundary.
  const ordered = isLocal ? rows : Object.entries(Object.fromEntries(rows));
  const input = failedRead ? '.error "Error: read failed"' : ".ok " + list(ordered.map(pair));
  const guards = list((stop?.stops ?? []).map((x) => (x ? "some " + literal("Error: " + x) : "none")));
  const host = "⟨fun _ => " + input + ", checkedKey, " + Boolean(stop?.stops) + "⟩";
  result.push(
    "#guard " +
      name +
      ".observe " +
      host +
      " (fun _ _ => " +
      literal(payload) +
      ") " +
      guards +
      " == ⟨" +
      list(trace) +
      ", " +
      outcome +
      "⟩",
  );
  count++;
}
(async () => {
  for (const rows of fixtures)
    for (const secret of ["secret-a", "secret-b"]) {
      await trial("dshLocal", rows, undefined, false, secret);
      for (const name of ["piReadOnly", "piStored"])
        for (const stop of guardModes)
          for (const failed of [false, true]) await trial(name, rows, stop, failed, secret);
    }
  fs.writeFileSync(path.join(out, "CredentialListObservations.lean"), result.join("\n") + "\n");
  console.log(count + " complete listing outcomes and ordered host traces");
})().catch((e) => {
  console.error(e);
  process.exitCode = 1;
});
