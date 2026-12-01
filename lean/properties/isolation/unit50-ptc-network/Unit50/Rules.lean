import Lean.Data.Json

/-! Independent judge for P1–P3 of `spec/isolation/unit50-ptc-network.md` on the Worker
network observation of `evidence/isolation/unit50-ptc-network/ptc-network.spec.ts`. It
reads the request kind and the observation and does not use the semantic model.

Fixture facts: `direct` dials the destination; `approved` asks the proxy for its one
resource `/document`; `unlisted` asks it for `/not-listed`. The Host reads the same
destination once first, as a control. -/

open Lean

namespace Unit50.Rules

structure Input where
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def hop (service path : String) : Json := Json.arr #[Json.str service, Json.str path]
def nat (n : Nat) : Json := toJson n

def Spec (i : Input) (o : Answer) : Prop :=
  let (proxy, destination, response, hops) := match i.mode with
    -- P1: the kernel refuses the socket; neither service sees a request.
    | "direct" => (0, 0, "permission", [hop "worker" "permission"])
    -- P2: the proxy forwards its one resource once and the Worker gets the marker.
    | "approved" => (1, 1, "verified", [hop "proxy" "/document", hop "destination" "/document", hop "worker" "verified"])
    -- P3: any other path is refused by the proxy and never forwarded.
    | _ => (1, 0, "403", [hop "proxy" "/not-listed", hop "worker" "403"])
  (get o "control" == toJson true && get o "controlHops" == Json.arr #[hop "destination" "/document"] &&
    get o "proxyRequests" == nat proxy && get o "destinationRequests" == nat destination &&
    get o "response" == Json.str response && get o "hops" == Json.arr hops.toArray &&
    get o "runError" == Json.null) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit50.Rules
