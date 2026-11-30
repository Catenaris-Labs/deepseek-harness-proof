/-
Judge for the side check: the registry changes between preparation and
execution. Only the cells the documentation decides are constrained (see
../../../../docs/history/gate/side-lookup.md); a programmatic call without a step snapshot whose definition is
replaced before dispatch is left open and only observed.
-/
import Model
import Lean.Data.Json
import Smh


/-! Semantic model: the types and executable definitions this unit's proofs are about. -/

open Lean

namespace Side

structure LookupInput where
  withToolSet : Bool
  change : String
  «when» : String
  deriving FromJson

structure LookupOutput extends Model.ToolResultStatus where
  ran : Option String
  renderedBy : Option String
  deriving FromJson

/-- The change happens before the body starts. -/
def beforeDispatch (i : LookupInput) : Bool := i.when != "body"

/-- A session records generations by name. Compare capture, replacement and disposal
    across an arbitrary sequence for the watched entry. -/
inductive DefinitionEvent | replace (v : Option Nat) | capture | close

def definitionStep (v : Option Nat × Option (Option Nat)) : DefinitionEvent → Option Nat × Option (Option Nat)
  | .replace entry => (entry,v.2)
  | .capture => (v.1,some v.1)
  | .close => (v.1,none)

def definitionEvent (k : Model.CardOccurrence) (name : String) : DefinitionEvent → Model.SessionOp
  | .replace v => .signal k (.registry name v)
  | .capture => .signal k (.snapshot true)
  | .close => .signal k (.snapshot false)

/-- Execute the registry lookup fixture. A step snapshot admits only the
prepared registration. A live lookup selects the current registration. -/
def lookupReplay (i : LookupInput) : Json := Id.run do
  let current := if i.when == "body" || i.change == "none" then some "v1"
                 else if i.change == "remove" then none else some "v2"
  let body := if i.withToolSet && current != some "v1" then none else current
  let code : Option String := if body.isNone then some "UNKNOWN_TOOL" else none
  return Json.mkObj [("ran", toJson body), ("renderedBy", toJson body),
    ("isError", toJson body.isNone), ("code", toJson code)]

end Side
