// Instantiate the synchronous Cordis effect runner from the vendored source.
module.exports = function scopeEffectFixture(compiler, root) {
  const { ts, only } = require("../lemmascript-catalog/source.cjs")(compiler);
  const { file, load, declarations } = require("./source-fixture.cjs")(compiler, root);
  const from = (tree, names, env = {}) => load(declarations(tree, names), "({" + names.join(",") + "})", env);
  const fiber = file("../vendor/cordis/src/fiber.ts"),
    util = file("../vendor/cordis/src/utils.ts");
  const { DisposableList } = from(util, ["DisposableList"]);
  const misc = file("../vendor/cosmokit/src/misc.ts");
  const utils = from(util, ["buildOuterStack", "isObject", "handleError", "composeError"]);
  const enumNode = only(fiber, (n) => ts.isEnumDeclaration(n) && n.name.text === "FiberState");
  const FiberState = load(enumNode.getText(), "FiberState");
  const propertyFn = only(misc, (n) => ts.isFunctionDeclaration(n) && n.name?.text === "defineProperty" && n.body);
  const effectInertia = new WeakMap();
  const { symbols } = from(util, ["symbols"]);
  const defineProperty = load(propertyFn.getText(), "defineProperty");
  const bodies = ["_execute", "effect", "assertActive", "_setEpoch", "_unload", "_getState", "_updateState"].map((name) =>
    only(fiber, (n) => ts.isMethodDeclaration(n) && n.name.text === name && n.body).getText(),
  );
  const Fiber = load("class Fiber {" + bodies.join("\n") + "}", "Fiber", {
    ...utils,
    ...from(fiber, ["runDisposable"], { effectInertia }),
    effectInertia,
    ...from(fiber, ["INACTIVE"]),
    FiberState,
    symbols,
    CordisError: Error,
    ...from(misc, ["isNullable"]),
    defineProperty,
  });
  function makeFiber() {
    return Object.assign(new Fiber(), {
      uid: 1,
      state: FiberState.ACTIVE,
      _disposables: new DisposableList(),
      ctx: {
        logger: {
          error: (err) => {
            throw err;
          },
        },
      },
    });
  }
  return { makeFiber, FiberState, symbols, defineProperty };
};
