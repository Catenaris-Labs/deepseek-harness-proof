const path = require("node:path");
// Each call creates a fresh Pi module-level client slot. The returned builder
// retains it across requests, including the subclass and SDK withOptions path.
module.exports = function clientFixture(compiler, pi, sdk) {
  const { Anthropic } = require(path.join(sdk, "client.js"));
  const {
    file,
    load,
    declarations: code,
  } = require("./source-fixture.cjs")(compiler, pi);
  const api = file("ai/src/api/anthropic-messages.ts");
  const { decl } = require("../lemmascript-catalog/source.cjs")(compiler);
  const cacheDecl = decl(api, "federationClient").parent.parent.getText();
  return load(
    cacheDecl +
      "\n" +
      code(api, [
        "PiAnthropic",
        "mergeHeaders",
        "isOAuthToken",
        "createClient",
        "getAnthropicCompat",
      ]),
    "createClient",
    {
      Anthropic,
      getIdentityHeaders: () => ({}),
    },
  );
};
