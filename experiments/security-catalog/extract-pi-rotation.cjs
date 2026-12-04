const assert = require("node:assert/strict");
module.exports = function extract({pi, ts, decl, only, lockTree, write}) {
  const resolve = pi("ai/src/auth/resolve.ts"), models = pi("ai/src/models.ts");
  const auth = pi("coding-agent/src/core/auth-storage.ts"), provider = pi("ai/src/auth/oauth/openai-chatgpt.ts");
  const compact = node => node.getText().replace(/\s+/g,"");
  const has = (node, ...snippets) => {for (const s of snippets) assert.ok(compact(node).includes(s),s);};
  for (const name of ["paths","abort","text"]) pi("coding-agent/src/utils/"+name+".ts");
  const f = decl(resolve,"refreshStoredOAuthCredential"), normal = decl(resolve,"resolveStoredOAuth");
  const modify = only(f,n => ts.isCallExpression(n) && n.expression.getText()==="credentials.modify");
  const callback = modify.arguments[1];
  assert.deepEqual(callback.body.statements.slice(0,4).map(n=>compact(n).split("//")[0]),[
    'signal.removeEventListener("abort",cancelLockWait);','signal.throwIfAborted();',
    'if(current?.type!=="oauth")returnundefined;', 'if(!needsRefresh(current))returnundefined;',
  ]);
  has(callback.body.statements[4], "returnawaitoauth.refresh(current,AbortSignal.timeout(DEFAULT_OAUTH_REFRESH_TIMEOUT_MS))");
  has(f, 'signal.addEventListener("abort",cancelLockWait,{once:true})',"if(signal.aborted)cancelLockWait()",
    'returnpost?.type==="oauth"?post:undefined');
  assert.equal(compact(modify.arguments[2]),"{signal:lockWait.signal}");
  has(decl(resolve,"resolveProviderAuth"),"returnraceWithAbortSignal(resolveProviderAuthWithSignal(");
  has(normal,"Math.max(DEFAULT_OAUTH_MINIMUM_VALIDITY_MS,minOAuthValidityMs??0)",
    "Date.now()+minimumValidityMs>=credential.expires","if(expiresSoon(credential))",
    "constpost=awaitrefreshStoredOAuthCredential(credentials,providerId,oauth,expiresSoon,signal)",
    "if(!post)returnundefined;","credential=post;","if(minOAuthValidityMs!==undefined&&expiresSoon(credential))",
    'return{auth:awaitoauth.toAuth(credential),source:"OAuth"}');
  has(decl(models,"resolveRefreshCredential"),"if(Date.now()<stored.expires)returnstored;",
    "if(signal.aborted)returnundefined;","(current)=>Date.now()>=current.expires");
  has(decl(provider,"openaiChatGPTOAuth"),"return{apiKey:credential.access}");
  const storage=only(auth,n=>ts.isClassDeclaration(n)&&n.name?.text==="AuthStorage");
  has(decl(storage,"modify"),"constcurrentData=this.parseStorageData(content)","awaitfn(currentData[provider])",
    "return{result:currentData[provider]}","[provider]:next","return{result:next,next:JSON.stringify(merged,null,2)}");
  const minimum=decl(resolve,"DEFAULT_OAUTH_MINIMUM_VALIDITY_MS").initializer.getText();
  const timeout=decl(resolve,"DEFAULT_OAUTH_REFRESH_TIMEOUT_MS").initializer.getText();
  assert.match(minimum,/^[\d\s*]+$/); assert.match(timeout,/^[\d_]+$/);
  const predicate=only(normal,n=>ts.isIfStatement(n)&&compact(n.expression).startsWith("minOAuthValidityMs!==undefined&&")).expression;
  const strict=compact(predicate).replace("minOAuthValidityMs!==undefined","explicit").replace("expiresSoon(credential)","expiresSoon");
  const backend=only(auth,n=>ts.isClassDeclaration(n)&&n.name?.text==="FileAuthStorageBackend");
  const acquire=decl(backend,"acquireLockAsync");
  has(acquire,"awaitlockfile.lock(this.authPath,{retries:0,stale:staleMs,onCompromised,})");
  const staleMs=decl(acquire,"staleMs").initializer.getText().replaceAll("_","");
  assert.match(staleMs,/^\d+$/);
  const impl=decl(lockTree,"acquireLock");
  has(impl,"options.fs.mkdir(lockfilePath,","mtimePrecision.probe(lockfilePath,options.fs,","callback(null,mtime,mtimePrecision)",
    "err.code!=='EEXIST'","options.stale<=0","err.code==='ENOENT'","!isLockStale(stat,options)",
    "removeLock(file,options,","acquireLock(file,{...options,stale:0},callback)");
  has(decl(lockTree,"resolveCanonicalPath"),"options.fs.realpath(file,callback)");
  has(only(lockTree,n=>ts.isFunctionDeclaration(n)&&n.name?.text==="lock"),"realpath:true","acquireLock(file,options,","constlock=locks[file]=");
  const staleExpr=only(decl(lockTree,"isLockStale"),ts.isReturnStatement).expression.getText();
  assert.equal(staleExpr,"stat.mtime.getTime() < Date.now() - options.stale");
  const lowered=staleExpr.replace("stat.mtime.getTime()","mtime").replace("Date.now()","now").replace("options.stale","prStaleMs()");
  write("function prStaleMs(): number {return "+staleMs+";}\n"+
    "function prStale(mtime: number, now: number): boolean { return "+lowered+"; }\n"+
    "function prMinimum(): number {return "+minimum+";}\n"+
    "function prTimeout(): number {return "+timeout.replaceAll("_","")+";}\n"+
    "function prRejectPost(explicit: boolean, expiresSoon: boolean): boolean {return "+strict+";}\n");
};
