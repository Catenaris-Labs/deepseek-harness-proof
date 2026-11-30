import Side.Model

namespace Side.Rules

private def originalCompleted (o : LookupOutput) : Bool :=
  !o.isError && o.ran == some "v1" && o.renderedBy == some "v1"

private def missingAtDispatch (o : LookupOutput) : Bool :=
  o.isError && o.ran.isNone && o.code == some "UNKNOWN_TOOL"

-- S1
def unchanged (i : LookupInput) (o : LookupOutput) : Bool :=
  i.change != "none" || originalCompleted o

-- S2
def snapshotInvalidation (i : LookupInput) (o : LookupOutput) : Bool :=
  !i.withToolSet || i.change == "none" || i.when == "body" || missingAtDispatch o

-- S3
def removal (i : LookupInput) (o : LookupOutput) : Bool :=
  i.change != "remove" || i.when == "body" || missingAtDispatch o

-- S4
def renderer (o : LookupOutput) : Bool :=
  o.isError || (o.ran.isSome && o.renderedBy == o.ran)

-- S5
def startedBody (i : LookupInput) (o : LookupOutput) : Bool :=
  i.when != "body" || originalCompleted o

def documented (i : LookupInput) (o : LookupOutput) : Bool :=
  unchanged i o && snapshotInvalidation i o && removal i o && renderer o && startedBody i o

/-- Author question. Would a programmatic call also retain prepared identity?
Either stopping or running the original body preserves that identity. -/
def retainPrepared (i : LookupInput) (o : LookupOutput) : Bool :=
  documented i o && (i.withToolSet || i.when == "body" ||
    !(["replace", "shadow"].contains i.change) || o.ran.isNone || o.ran == some "v1")

end Side.Rules
