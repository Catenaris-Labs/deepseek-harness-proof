import Model.Session


namespace Model

/-- Change only the batch writer and execution-field policy. The recorded patch
    stack uses (true,false); the separate Unit 4 patch freezes the fields. -/
def executionMachine (checkIds freeze : Bool) : Smh.Machine SessionState SessionOp where
  init := {}
  step s e := match e with
    | .batch t n calls => admitSessionBatch checkIds s t n calls
    | .dispatch k before after allowed => dispatchSession freeze s k before after allowed
    | _ => sessionStep s e

end Model
