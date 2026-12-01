import Unit50.Model

/-! The semantic model's prediction of the Worker network observation for one request.
The deployment is fixed with placeholder endpoints (a loopback proxy and a private
destination); `predict` and `hops` depend only on which endpoint the Worker dials and
which path it asks for. The Host's control read always reaches the destination. -/

open Lean

namespace Unit50

structure ObserveInput where
  mode : String
  deriving FromJson

def endpoint (address : String) (port : Nat) : Json := Json.mkObj [("address", toJson address), ("port", toJson port)]

def observe (i : ObserveInput) : Json := Id.run do
  let proxy := endpoint "127.0.0.1" 1
  let destination := endpoint "10.0.0.1" 2
  let request := Json.mkObj [
    ("cfg", Json.mkObj [("proxy", proxy), ("destination", destination), ("resource", toJson "/document")]),
    ("socket", if i.mode == "direct" then destination else proxy),
    ("path", toJson (if i.mode == "unlisted" then "/not-listed" else "/document"))]
  let some r := (fromJson? request : Except String ProxyRequest).toOption | return Json.null
  return (predict r).mergeObj (Json.mkObj [
    ("control", toJson true), ("controlHops", toJson [("destination", "/document")]),
    ("hops", toJson (hops r)), ("runError", Json.null)])

end Unit50
