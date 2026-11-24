import Model.Identifiers
import Lean.Data.Json


namespace Model

theorem identifier_json_roundtrip (i : Identifier domain) :
    Lean.fromJson? (Lean.toJson i) = Except.ok i := by cases i; rfl

end Model
