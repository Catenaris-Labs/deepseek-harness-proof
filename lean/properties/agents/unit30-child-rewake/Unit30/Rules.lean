import Lean.Data.Json

/-! Independent judge for W1–W4 of `spec/agents/unit30-child-rewake.md` on the Web
observation of `evidence/agents/unit30-child-rewake/child-rewake.e2e.ts`. It reads the
schedule and the observation and does not use the semantic model.

Fixture facts: the first call always uses `unit30-reused`; the wake call reuses it unless
`reuse` is false; the old body returns `OLD_LATE_VALUE` after the stop and the new one
`NEW_GOOD_VALUE`. Sessions are reported as `parent` and `child`, child Turns count from
the child's first owned Turn. -/

open Lean

namespace Unit30.Rules

structure Input where
  provider : String
  timing : String
  reuse : Bool
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def str (s : String) : Json := Json.str s
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def nat (n : Nat) : Json := toJson n

def oldId := "unit30-reused"
def newId (i : Input) := if i.reuse then "unit30-reused" else "unit30-distinct"
def draining (i : Input) := i.timing == "draining"

def notice (reason : String) (values : List String) : Json :=
  Json.mkObj [("sender", str "child"), ("reason", str reason), ("values", strs values)]

/-- W3: one notice per settled activation, with its stop reason and output. -/
def notices (i : Input) : List Json :=
  (if draining i then [] else [notice "aborted" []]) ++ [notice "completed" ["NEW_GOOD_VALUE"]]

def card (turn : Nat) (id state : String) (cancelled : Bool) (values : List String) : Json :=
  Json.mkObj [("turn", nat turn), ("state", str state), ("id", str id), ("cancelled", toJson cancelled),
    ("values", strs values)]

/-- W4: one card per Turn's call, the old one cancelled, the new one with only the new value. -/
def cards (i : Input) : Json :=
  Json.arr #[card 1 oldId "error" true [], card 2 (newId i) "ok" false ["NEW_GOOD_VALUE"]]

def indexOf (xs : List Json) (x : String) : Nat := (xs.findIdx? (· == str x)).getD xs.length

def w1 (o : Json) : Bool :=
  get o "oldValueToModel" == toJson false && get o "oldValueOnDisk" == toJson false &&
    get o "oldValueShown" == nat 0 && get o "modelValues" == strs ["NEW_GOOD_VALUE"] &&
    (match arr (get o "audit") with
      | [a, _] => get a "turn" == nat 1 && get a "callId" == str oldId && get a "failed" == toJson true &&
          get a "code" == str "ABORTED" && get a "values" == strs []
      | _ => false) &&
    (match arr (get o "ends") with
      | [a, _] => get a "turn" == nat 1 && get a "reason" == str "aborted"
      | _ => false) &&
    (match arr (get o "bodies") with
      | [old, _] => get old "abortedAtReturn" == toJson true && get old "abortedAtStart" == toJson false
      | _ => false)

def w2 (i : Input) (o : Json) : Bool :=
  let order := arr (get o "order")
  get o "stopAccepted" == toJson true && get o "afterStop" == strs ["stop"] && get o "woken" == str "child" &&
    order.head? == some (str "stop") && indexOf order "oldEnd" < indexOf order "newStart" &&
    indexOf order "oldReturn" < indexOf order "oldEnd" && indexOf order "newStart" < order.length &&
    get (get o "barrier") "tokens" == nat 2 && get o "requests" == strs ["old", "new"] &&
    get o "header" == Json.mkObj [("id", str "child"), ("parentSession", str "parent"), ("origin", str "subagent")] &&
    get o "descriptors" == strs [i.provider] &&
    (match arr (get o "keys") with
      | [a, b] => get a "turn" == nat 1 && get a "callId" == str oldId && get a "generation" == str "old" &&
          get b "turn" == nat 2 && get b "callId" == str (newId i) && get b "generation" == str "new"
      | _ => false) &&
    (match arr (get o "audit") with
      | [_, b] => get b "turn" == nat 2 && get b "callId" == str (newId i) && get b "failed" == toJson false &&
          get b "code" == Json.null && get b "values" == strs ["NEW_GOOD_VALUE"]
      | _ => false) &&
    (match arr (get o "ends") with
      | [_, b] => get b "turn" == nat 2 && get b "reason" == str "completed"
      | _ => false) &&
    (match arr (get o "bodies") with
      | [_, b] => get b "callId" == str (newId i) && get b "ownAgent" == toJson true &&
          get b "abortedAtStart" == toJson false && get b "abortedAtReturn" == toJson false
      | _ => false) &&
    get o "modelResults" == Json.arr #[Json.mkObj [("callId", str (newId i)), ("isError", toJson false)]] &&
    if draining i then
      -- Woken while the old body drains: the same Agent object, no notice yet.
      get o "released" == toJson false && get (get o "barrier") "sameAgent" == toJson true &&
        indexOf order "wake" < indexOf order "oldReturn" &&
        get o "whileDraining" == Json.mkObj [("order", strs ["stop", "wake"]), ("requests", strs ["old"]),
          ("returned", strs [])]
    else
      -- Woken after release: a cold resume with a new Agent object.
      get o "released" == toJson true && get (get o "barrier") "sameAgent" == toJson false &&
        indexOf order "oldEnd" < indexOf order "wake" && get o "whileDraining" == Json.null

def w3 (i : Input) (o : Json) : Bool :=
  let expected := Json.arr (notices i).toArray
  get o "diskNotices" == expected && get o "modelNotices" == expected &&
    get (get o "barrier") "notices" == Json.arr (notices i).dropLast.toArray &&
    (match (arr (get o "frames")).getLast? with
      | some f => get f "notices" == expected && get f "returned" == strs ["OLD_LATE_VALUE", "NEW_GOOD_VALUE"]
      | none => false)

def w4 (i : Input) (o : Json) : Bool := get o "shown" == cards i && get o "reloaded" == cards i

def Spec (i : Input) (o : Answer) : Prop := (w1 o && w2 i o && w3 i o && w4 i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit30.Rules
