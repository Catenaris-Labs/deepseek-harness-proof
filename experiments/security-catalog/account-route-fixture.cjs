// Source account provider and protocol shared by standalone and cold-file checks.
module.exports=function compileFixture({compiler,dsh,z,key,fetch,logger,delay}) {
  const {file,methods,load,declarations}=require("./source-fixture.cjs")(compiler,dsh);
  const pkg="account/deepseek-account/src/";
  const pick=(mod,ids,env)=>load(declarations(file(pkg+mod+".ts"),ids),"({"+ids.join(",")+"})",env);
  const classes=["PlatformAuthError","AccountUnauthorizedError"];
  const classText=classes.map(id=>file(pkg+"protocol.ts").statements.find(n=>n.name?.text===id).getText()).join("\n");
  const errors=load(classText,"({"+classes.join(",")+"})");

  const protocol=pick("protocol",["ACCOUNT_TOKEN_HEADER","envelope",
    "platformOrigin","platformHeaders","accountHeaders","requestAccount","requestNotifications","requestNotificationContent",
    "requestNotificationEvent","logoutAccount","callerCancelled","platformRequest"],{z,fetch,console:logger,...errors});
  Object.assign(protocol,errors);
  const details=pick("details",["queries","user","decimal","wallet","summary","projectProfile","accountPayload","readAccountDetail"],
    {z,...protocol,console:logger});
  const notices=pick("notifications",["action","notification","list","parse","project","readNotifications","readNotificationContent","sendNotificationEvent"],
    {z,...protocol,console:logger});
  const metadata=pick("client-metadata",["desktopClientHeaders","platformWireLocale","platformClientHeaders"]);
  const {revokeAccount}=pick("logout",["revokeAccount"],{...protocol,setTimeout:delay});
  const {grant}=pick("index",["grant"],{z});
  const cls=methods(file(pkg+"index.ts"),["resolveToken","resolveRequestCredential","readCurrentGrant","getProfile","getBalance","getDetail","detailHeaders","cacheProfile",
    "getNotifications","getNotificationContent","reportNotificationEvent","signOut","revoke","publishSignedOut"],
    {...protocol,...details,...notices,...metadata,revokeAccount,grant,KEY:key,Remote:()=>{}});
  return {protocol,cls};
};
