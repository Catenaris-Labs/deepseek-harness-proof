const assert = require("node:assert/strict");

// Translate the ordered guards of the actual async reader. The parameters stand
// for values at their own observation points, including the two abort reads.
module.exports = function ({ts,dsh,decl,only,field,lower,webProfile,write}) {
  const source = dsh("account/deepseek-account/src/index.ts");
  const method = name => only(source,n => ts.isMethodDeclaration(n) && n.name.getText() === name);
  const compact = n => n.getText().replace(/\s+/g,"");
  const reader = method("readCurrentGrant").body.statements;
  const output = [];
  const line = s => output.push(s);
  const fn = (name,parameters,body) => line("function " + name + "(" + parameters + "): string { return " + body + "; }");
  const guard = (stmt,vars,action) => {
    assert.ok(ts.isIfStatement(stmt) && !stmt.elseStatement);
    const exit = stmt.thenStatement;
    if (ts.isThrowStatement(exit)) {
      assert.equal(exit.expression.expression.getText(),"PlatformAuthError");
      assert.equal(exit.expression.arguments.length,1);
      action = exit.expression.arguments[0].getText();
    } else {
      assert.ok(ts.isReturnStatement(exit));
      assert.equal(exit.expression.getText(),"null");
    }
    return "if (" + lower(stmt.expression,vars) + ") return " + action + ";";
  };
  assert.equal(reader.length,8);
  line("function aiRead(closed: boolean, failed: boolean, missing: boolean, aborted: boolean, kind: string, valid: boolean, issuer: string, platform: string): string {");
  line(guard(reader[0],{"this.closed":"closed"},'"null"'));
  assert.equal(compact(reader[1]),"constrecord=awaitthis.ctx.credentials.readRecord(KEY)");
  line('if (failed) return "read-error";');
  line(guard(reader[2],{"record === undefined":"missing","lifetime.signal.aborted":"aborted"},'"null"'));
  line(guard(reader[3],{"record.kind":"kind"}));
  assert.equal(compact(reader[4]),"constparsed=grant.safeParse(record.payload)");
  line(guard(reader[5],{"parsed.success":"valid"}));
  line(guard(reader[6],{"parsed.data.issuer":"issuer","this.origin":"platform"}));
  assert.equal(compact(reader[7]),"returnparsed.data");
  line('return "grant"; }');
  for(const name of ["getPlatformSession","getDeviceIdentity"]){
    const annotations = ts.getDecorators(method(name)) ?? [];
    assert.equal(annotations.length,0);
  }
  const session = method("getPlatformSession").body.statements;
  assert.equal(session.length,5);
  assert.equal(compact(session[0]),"constlifetime=this.detailsLifetime");
  assert.equal(compact(session[1]),"conststored=awaitthis.readCurrentGrant(lifetime)");
  line("function aiSession(read: string, aborted: boolean): string {");
  line('if (read !== "grant") return read;');
  line(guard(session[2],{"stored === null":'read === "null"',"lifetime.signal.aborted":"aborted"},'"null"'));
  line('return "grant"; }');
  assert.equal(compact(session[3]),"constrequestHeaders={...this.accountRequestHeaders}");
  const obj = session[4].expression;
  assert.deepEqual(obj.properties.map(compact),["origin:this.origin","token:stored.token",
    "userId:this.lastProfile?.token===stored.token?this.lastProfile.profile.value.id||null:null",
    "...(this.embeddedPageDist?{embeddedPageDist:this.embeddedPageDist}:{})","requestHeaders"]);
  const id = field(obj,"userId");
  fn("aiCachedId","hasCache: boolean, cached: string, token: string, id: string",
    "hasCache && ("+lower(id.condition,{"this.lastProfile?.token":"cached","stored.token":"token"})+")"+' ? id : ""');
  const identity = method("getDeviceIdentity").body.statements;
  assert.equal(identity.length,3);
  assert.equal(compact(identity[0]),"const[record,session]=awaitPromise.all([this.ctx.credentials.readRecord(DEVICE),this.getPlatformSession(),])");
  assert.equal(compact(identity[1]),"constparsed=record?.kind==='grant'?device.safeParse(record.payload):undefined");
  assert.deepEqual(identity[2].expression.properties.map(compact),[
    "...parsed?.success?{deviceId:parsed.data.id}:{}","...session?.userId==null?{}:{userId:session.userId}","osVersion:deviceOsVersion()"]);
  assert.equal(compact(decl(source,"device").initializer),"z.object({id:z.uuid()})");
  const parseDevice = identity[1].declarationList.declarations[0].initializer;
  const deviceGuard = lower(parseDevice.condition,{"record?.kind":"kind"});
  fn("aiDeviceId","kind: string, valid: boolean, id: string",
    "(" + deviceGuard + ') && valid ? id : ""');
  const constructor = decl(dsh("credentials/credentials/src/index.ts"),"credentialKey");
  const encoded = constructor.body.statements.at(-1).expression.arguments[0];
  assert.equal(encoded.head.text,"");
  assert.deepEqual(encoded.templateSpans.map(s=>[s.expression.getText(),s.literal.text]),[["scope","/"],["id",""]]);
  for(const key of ["KEY","DEVICE"]) {
    const init=decl(source,key).initializer;
    assert.equal(init.expression.getText(),"credentialKey");
    assert.equal(init.arguments.length,2);
    fn(key==="KEY"?"aiGrantKey":"aiDeviceKey","",init.arguments.map(n=>JSON.stringify(n.text)).join(' + "/" + '));
  }
  const defaults=decl(source,"Config").initializer.arguments[0];
  assert.equal(compact(field(defaults,"embeddedPageDist")),"Schema.string().default('')");
  const update = method("cacheProfile").body.statements;
  assert.deepEqual(update.map(compact),["if(profile.status!=='ready')return",
    "constprevious=this.lastProfile?.profile.value.id||null","this.lastProfile={token,profile}",
    "if(previous!==(profile.value.id||null))this.changed('identity')"]);
  line("function aiSkipUpdate(status: string): boolean { return " +
    lower(update[0].expression,{"profile.status":"status"}) + "; }");
  const clear = method("invalidateDetails").body.statements;
  assert.deepEqual(clear.map(compact),["this.lastProfile=undefined","this.detailsLifetime.abort()",
    "this.detailsLifetime=newAbortController()"]);
  const assignments = [];
  function visit(node) {
    if(ts.isBinaryExpression(node) && compact(node.left)==="this.lastProfile") assignments.push(compact(node));
    ts.forEachChild(node,visit);
  }
  visit(source);
  assert.deepEqual(assignments,["this.lastProfile={token,profile}","this.lastProfile=undefined"]);
  for(const [row,pkg,name] of [
    ["product-analytics","@deepseek-ai/dsh-client-product-analytics","aiSkipAnalytics"],
    ["desktop-product-telemetry","@deepseek-ai/dsh-host-product-telemetry-otel","aiSkipExporter"]]) {
    const lines = webProfile.split("\n");
    const entry = "    - id: "+row;
    assert.equal(lines.filter(l=>l===entry).length,1);
    const start = lines.indexOf(entry);
    assert.equal(lines[start+1],"      name: '"+pkg+"'");
    const gate = JSON.parse(lines[start+2].replace(/^      disabled: !!js /,""));
    assert.equal(gate,"ctx.get('profileContext')?.name !== 'desktop'");
    line("function "+name+"(profile: string): boolean { return "+
      gate.replace("ctx.get('profileContext')?.name","profile")+"; }");
  }
  write(output.join("\n")+"\n");
};
