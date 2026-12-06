// Extend the existing listing extraction at its three object-identity boundaries.
const fs = require("node:fs");
const path = require("node:path");
const assert = require("node:assert/strict");
const [compiler,dsh,out] = process.argv.slice(2);
const {ts,parse,decl,only} = require("../lemmascript-catalog/source.cjs")(compiler);
const source = p => parse(fs.readFileSync(path.join(dsh,"packages",p+".ts"),"utf8"));
const cache = source("llm/llm-deepseek/src/listing-cache");
const account = source("llm/llm-deepseek-account/src/index");
const text = node => node.getText();
const start=decl(cache,"start"), view=decl(cache,"view");
function checkOrder(method,parts) {
  let pos=0;
  for(const part of parts){const found=text(method).indexOf(part,pos);assert.notEqual(found,-1,part);pos=found+part.length;}
}
checkOrder(start,["if (this.inflight !== undefined) return this.inflight","this.generation += 1","const generation = this.generation",
  "const request = new AbortController()","this.request = request","deadline(request.signal, settings.timeoutMs, LISTING_TIMEOUT)",
  "this.dependencies.load(settings.url, headers, limit.signal)","if (generation !== this.generation) return","this.listing = listing",
  "if (generation !== this.generation) return","this.pending.delete(run)","if (this.inflight === run) this.inflight = undefined",
  "this.inflight = run","this.pending.add(run)"]);
checkOrder(decl(cache,"rescope"),["this.request?.abort()","this.scope = scope","this.listing = undefined","this.inflight = undefined","this.generation += 1"]);
checkOrder(decl(cache,"dispose"),["this.closed = true","this.generation += 1","this.request?.abort()","await Promise.allSettled(this.pending)"]);
checkOrder(view,["await this.dependencies.credential(settings.url)","signal?.throwIfAborted()","if (this.closed)",
  "if (scope !== this.scope) this.rescope(scope)","await abandonable(this.start(settings, headers), signal)","return this.current()"]);
const cb=only(account,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="credential"&&n.initializer.getText().includes("requestCredential"));
assert.equal(cb.initializer.getText(),"async url => (await requestCredential(settings().protocol.baseURL, url))?.headers");
const discover=only(account,n=>ts.isPropertyAssignment(n)&&n.name.getText()==="discoverModels").initializer;
const gate=only(discover,n=>ts.isIfStatement(n)&&n.expression.getText().includes("authenticated"));
assert.equal(text(gate.thenStatement),"return []");
assert.equal(text(gate.expression),"!view.authenticated");
const deadline=decl(source("util/timeout/src/index"),"deadline");
assert.ok(text(deadline).includes("AbortSignal.any([upstream, timer.signal])"));
const off=only(deadline,n=>ts.isIfStatement(n)&&n.expression.getText().includes("timeoutMs <="));
assert.ok(text(off.thenStatement).includes("upstream ?? new AbortController().signal"));
fs.writeFileSync(path.join(out,"CatalogFlightProgram.ts"),[
  "function listingHideModels(authenticated: boolean): boolean { return "+text(gate.expression).replace("view.authenticated","authenticated")+"; }",
  "function listingTimerOff(timeoutMs: number): boolean { return "+text(off.expression)+"; }",
].join("\n")+"\n");
