// The fixture assigns each real undo to the async call chain in which it ran.
// Each source snapshot is checked against the same prefix of the Lean schedule.
const assert = require("node:assert/strict");
const { AsyncLocalStorage } = require("node:async_hooks");
module.exports = async function compareShared({ world, define, guard, deferred, turn, list }) {
  async function race(winner, alias, timing, failure) {
    const loser = 1 - winner,
      origin = new AsyncLocalStorage(),
      log = [];
    const w = world((id) => {
      const lane = origin.getStore();
      assert.ok(lane === 0 || lane === 1);
      log.push([lane, id]);
    });
    for (let id = 0; id < 5; id++) w.register(id);
    const early = await w.acquire(),
      closed = await w.acquire();
    closed.dispose();
    const unrelated = w.mask(0),
      common = w.mask(1),
      overlap = w.mask(1),
      own = [w.mask(0), w.mask(1)],
      gate = deferred();
    const masked = await w.acquire();
    const promises = [],
      states = [],
      events = [],
      roots = [];
    function launch(i) {
      assert.equal(promises[i], undefined);
      states[i] = "pending";
      promises[i] = origin.run(i, () => {
        const finish = (ok) => {
          states[i] = ok ? "ok" : "failed";
        };
        try {
          return Promise.resolve(w.refs[roots[i]]()).then(
            () => finish(true),
            () => finish(false),
          );
        } catch {
          finish(false);
          return Promise.resolve();
        }
      });
    }
    const group = w.group(1, (p) =>
      (function* () {
        yield w.collect(p, "direct", common, w.refs[common]);
        return w.collect(p, "host", 0, () => {
          if (timing === "reentrant") launch(loser);
          return gate.promise;
        });
      })(),
    );
    const indirect = await w.refs[group];
    for (const i of [0, 1]) {
      const useAlias = i === loser && alias;
      roots.push(
        w.group(i, (p) =>
          (function* () {
            yield w.collect(p, "direct", own[i], w.refs[own[i]]);
            yield w.collect(p, "direct", overlap, w.refs[overlap]);
            return w.collect(p, useAlias ? "awaited" : "direct", group, useAlias ? indirect : w.refs[group]);
          })(),
        ),
      );
    }
    const { c, es } = w.snapshot(),
      originRoots = define("Nat → Nat", "fun i => if i = 0 then " + roots[0] + " else " + roots[1]);
    const run = (i, reply = "ok") => events.push(".run " + i + " ." + reply);
    function drainOther() {
      run(loser);
      run(loser);
      run(loser);
      run(loser);
    }
    function observe(finished = false) {
      const st = define(
        "World",
        "HarnessSecurity.NestedCleanup.Shared.execute " + c + " " + es + " " + originRoots + " " + list(events),
      );
      if (finished) {
        guard(
          "normalTrace " +
            c +
            " " +
            es +
            " [0,1] (initial " +
            originRoots +
            ") " +
            list(events) +
            " == " +
            states.every((x) => x === "ok"),
        );
      }
      guard(st + ".log.reverse == " + list(log.map(([i, id]) => "(" + i + "," + id + ")")));
      for (const id of w.installed) guard("(" + st + ".log.map Prod.snd).contains " + id + " == " + w.visible(id));
      const live = define(
        "RestrictionOwner.State",
        "(undos " + c + " " + st + ").foldl RestrictionOwner.release (seed " + c + ")",
      );
      for (const [set, captured, same, shut] of [
        [early, true, true, false],
        [early, true, false, false],
        [masked, false, true, false],
        [closed, true, true, true],
      ]) {
        const actual = w.installed.map((id) => w.admitted(id, set, same));
        guard(
          "(List.range 5).map (heldView " +
            live +
            " " +
            captured +
            " " +
            same +
            " " +
            shut +
            ") == " +
            list(actual),
        );
      }
      for (const i of [0, 1]) {
        if (!states[i]) continue;
        const ph = { pending: "waiting", ok: "running", failed: "failed" }[states[i]];
        guard("(" + st + ".lane " + i + ").phase == ." + ph);
        if (states[i] !== "pending") guard("(" + st + ".lane " + i + ").todo.isEmpty");
      }
    }
    launch(winner);
    run(winner);
    run(winner);
    run(winner, "wait");
    if (timing === "reentrant") drainOther();
    events.push(".publish " + group);
    if (timing === "published") {
      launch(loser);
      drainOther();
    }
    await turn();
    const joined = timing === "published" && !alias;
    assert.equal(states[winner], "pending");
    if (timing !== "late") assert.equal(states[loser], joined ? "pending" : "ok");
    observe();
    if (failure) gate.reject(new Error("fixture"));
    else gate.resolve();
    run(winner, failure ? "fail" : "ok");
    if (!failure) run(winner);
    events.push(".settleTask " + group + " " + !failure);
    if (!failure) {
      run(winner);
      run(winner);
    }
    if (joined) {
      run(loser);
      run(loser);
      run(loser);
    }
    await promises[winner];
    if (timing === "late") {
      launch(loser);
      drainOther();
    }
    await promises[loser];
    assert.equal(states[winner], failure ? "failed" : "ok");
    assert.equal(states[loser], failure && joined ? "failed" : "ok");
    assert.equal(new Set(w.released).size, w.released.length);
    assert.equal(w.visible(unrelated), false);
    observe(true);
  }
  for (const winner of [0, 1])
    for (const alias of [false, true])
      for (const timing of ["reentrant", "published", "late"])
        for (const failure of [false, true]) await race(winner, alias, timing, failure);
};
