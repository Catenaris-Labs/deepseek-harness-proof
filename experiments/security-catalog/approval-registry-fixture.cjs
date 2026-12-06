// Actual Cordis registration, bound proxies, removal, callback selection and
// waterfall execution. Fiber effects and context tracing terminate in memory.
module.exports = function registryFixture(compiler, dsh) {
  const {file, methods, load, declarations} = require("./source-fixture.cjs")(compiler, dsh);
  const filter = Symbol("Context.filter");
  const Events = methods(file("../vendor/cordis/src/events.ts"),
    ["_resolve","on","register","unregister","bail","emit","waterfall"], {Context:{filter}});
  const ReflectService = methods(file("../vendor/cordis/src/reflect.ts"), ["bind"], {});
  const reflect = Object.assign(new ReflectService(), {trace:x => x});
  function bus() {
    const events = new Events();
    events._hooks = Object.create(null);
    events.ctx = {reflect, fiber:{assertActive(){}, effect:fn => fn()}};
    return events;
  }
  // Exercise the actual constructor when the proof depends on its internal
  // listeners. Trace and fiber effect ownership still terminate in memory.
  function stockService() {
    const core = file("../vendor/cordis/src/events.ts");
    const utils = file("../vendor/cordis/src/utils.ts");
    const misc = file("../vendor/cosmokit/src/misc.ts");
    const {ts,only} = require("../lemmascript-catalog/source.cjs")(compiler);
    const define = only(misc,n=>ts.isFunctionDeclaration(n) && n.name?.text === "defineProperty" && !!n.body);
    const deps = {
      Context:{filter}, symbols:{tracker:Symbol.for("cordis.tracker")},
      DisposableList:load(declarations(utils,["DisposableList"]),"DisposableList"),
      defineProperty:load(define.getText(),"defineProperty"),
    };
    return load(declarations(core,["isBailed","EventsService"]),"EventsService",deps);
  }
  let Stock;
  function stockBus() {
    Stock ??= stockService();
    return new Stock({reflect, fiber:{_hooks:Object.create(null), assertActive(){}, effect:fn=>fn()}});
  }
  return {bus, stockBus, filter, reflect};
};
