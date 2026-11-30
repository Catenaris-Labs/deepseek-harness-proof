import Side.Model

namespace Side.Rules

/-- S1–S5. Read the body and renderer separately. Only an actual step snapshot
carries the documented guarantee for a same-name change before dispatch. -/
def documented (i : LookupInput) (o : LookupOutput) : Bool := Id.run do
  if !o.isError && (o.ran.isNone || o.renderedBy != o.ran) then return false
  if i.change == "none" || i.when == "body" then
    return !o.isError && o.ran == some "v1" && o.renderedBy == some "v1"
  if i.withToolSet || i.change == "remove" then
    return o.isError && o.ran.isNone && o.code == some "UNKNOWN_TOOL"
  return true

/-- Author question. Would a programmatic call also retain prepared identity?
Either stopping or running the original body preserves that identity. -/
def retainPrepared (i : LookupInput) (o : LookupOutput) : Bool :=
  documented i o && (i.withToolSet || i.when == "body" ||
    !(["replace", "shadow"].contains i.change) || o.ran.isNone || o.ran == some "v1")

end Side.Rules
