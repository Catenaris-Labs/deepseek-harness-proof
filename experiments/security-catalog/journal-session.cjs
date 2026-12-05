// Run the pinned Session and SessionStore with an in-memory Cordis event bus.
module.exports = function journalSession(compiler,dsh,now=Date.now) {
  const core=require("./session-format-fixture.cjs")(compiler,dsh,{now});
  function attach(session,dispatch) {
    const store=new core.SessionStore({inject(){},events:{dispatch},logger:{warn(message){throw Error(message);}}});
    store.enter(session);
    store.announce(session);
  }
  return {Session:core.Session,attach,version:core.session.SESSION_FORMAT_VERSION,
    appendPluginRecord:core.appendPluginRecord,createToolResultMessage:core.createToolResultMessage};
};
