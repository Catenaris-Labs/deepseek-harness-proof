import Model.RetiredCall


namespace Model

def networkForward (s : SessionState) (k : CardOccurrence) (socket : SocketEndpoint String) (path : String) :=
  sessionStep s (.service (.connect k socket path))

end Model
