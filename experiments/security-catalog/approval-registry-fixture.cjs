// Actual Cordis registration, bound proxies, removal, callback selection and
// waterfall execution. Fiber effects and context tracing terminate in memory.
module.exports = function registryFixture(compiler, dsh) {
  const {file, methods} = require("./source-fixture.cjs")(compiler, dsh);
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
  return {bus, filter, reflect};
};
