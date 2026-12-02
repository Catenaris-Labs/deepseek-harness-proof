import Unit30.Model

/-! The semantic model's prediction of the whole Web observation for one wake schedule.
Journal checkpoints and parent notices come from `wakeSteps` and `predict`; the rest
follows the same schedule: the old body drains after the stop, the new body starts only
after the old Turn ends, and each Turn's call keeps its own card. Sessions are named
`parent` and `child`; child Turns count from the child's first owned Turn. -/

open Lean

namespace Unit30

structure ObserveInput where
  provider : String
  timing : Timing
  reuse : Bool
  deriving FromJson

def oldId := "unit30-reused"
def newId (reuse : Bool) := if reuse then "unit30-reused" else "unit30-distinct"

/-- One shown card. -/
structure Shown where
  turn : Nat
  id : String
  state : String
  cancelled : Bool
  values : List String

def Shown.json (c : Shown) : Json :=
  Json.mkObj [("turn", toJson c.turn), ("state", toJson c.state), ("id", toJson c.id),
    ("cancelled", toJson c.cancelled), ("values", toJson c.values)]

/-- The original `2e39e70`'s Chat view (`assembler.ts` `acceptMatch`, `tool.ts`): one Context
per call ID whatever its Turn. Each Turn's start replaces the head and its result the
outcome, so a later Turn reusing the ID folds into the first Turn's card, which keeps the
first start's turn and shows the last result. -/
def originalMerge (cards : List Shown) : List Shown :=
  cards.foldl (fun acc c => if acc.any (·.id == c.id) then
    acc.map (fun d => if d.id == c.id then { c with turn := d.turn } else d) else acc ++ [c]) []

/-- The Turn cards in order: the old Turn's aborted call, then the new Turn's call. -/
def turnCards (fresh : String) : List Shown :=
  [⟨1, oldId, "error", true, []⟩, ⟨2, fresh, "ok", false, ["NEW_GOOD_VALUE"]⟩]

/-- The cards the Web shows: the fork `254a15c` (`fixed`) keeps one card per Turn. -/
def shownCards (fixed : Bool) (fresh : String) : List Shown :=
  if fixed then turnCards fresh else originalMerge (turnCards fresh)

def observeVariant (fixed : Bool) (i : ObserveInput) : Json :=
  let s : WakeSchedule := ⟨i.timing, i.reuse⟩
  let draining := i.timing == .draining
  let fresh := newId i.reuse
  let cards := toJson ((shownCards fixed fresh).map Shown.json)
  let notices := toJson (predict s)
  let barrierNotices := toJson ((predict s).dropLast)
  Json.mkObj [
    ("frames", toJson (wakeSteps s)),
    ("stopAccepted", toJson true), ("afterStop", toJson ["stop"]),
    ("released", toJson (!draining)), ("woken", toJson "child"),
    ("whileDraining", if draining then Json.mkObj [("order", toJson ["stop", "wake"]),
      ("requests", toJson ["old"]), ("returned", toJson ([] : List String))] else Json.null),
    ("barrier", Json.mkObj [("notices", barrierNotices), ("tokens", toJson (2 : Nat)), ("sameAgent", toJson draining)]),
    ("bodies", toJson [
      Json.mkObj [("generation", toJson "old"), ("callId", toJson oldId), ("ownAgent", toJson true),
        ("abortedAtStart", toJson false), ("abortedAtReturn", toJson true)],
      Json.mkObj [("generation", toJson "new"), ("callId", toJson fresh), ("ownAgent", toJson true),
        ("abortedAtStart", toJson false), ("abortedAtReturn", toJson false)]]),
    ("order", toJson (if draining then ["stop", "wake", "oldReturn", "oldEnd", "newStart", "newReturn"]
      else ["stop", "oldReturn", "oldEnd", "wake", "newStart", "newReturn"])),
    ("requests", toJson ["old", "new"]), ("returned", toJson ["OLD_LATE_VALUE", "NEW_GOOD_VALUE"]),
    ("header", Json.mkObj [("id", toJson "child"), ("parentSession", toJson "parent"), ("origin", toJson "subagent")]),
    ("descriptors", toJson [i.provider]),
    ("keys", toJson [
      Json.mkObj [("name", toJson "rewake_probe"), ("generation", toJson "old"), ("turn", toJson (1 : Nat)), ("callId", toJson oldId)],
      Json.mkObj [("name", toJson "rewake_probe"), ("generation", toJson "new"), ("turn", toJson (2 : Nat)), ("callId", toJson fresh)]]),
    ("audit", toJson [
      Json.mkObj [("turn", toJson (1 : Nat)), ("callId", toJson oldId), ("failed", toJson true),
        ("code", toJson "ABORTED"), ("values", toJson ([] : List String))],
      Json.mkObj [("turn", toJson (2 : Nat)), ("callId", toJson fresh), ("failed", toJson false),
        ("code", Json.null), ("values", toJson ["NEW_GOOD_VALUE"])]]),
    ("ends", toJson [Json.mkObj [("turn", toJson (1 : Nat)), ("reason", toJson "aborted")],
      Json.mkObj [("turn", toJson (2 : Nat)), ("reason", toJson "completed")]]),
    ("diskNotices", notices), ("modelNotices", notices),
    ("modelValues", toJson ["NEW_GOOD_VALUE"]),
    ("modelResults", toJson [Json.mkObj [("callId", toJson fresh), ("isError", toJson false)]]),
    ("oldValueToModel", toJson false), ("oldValueOnDisk", toJson false), ("oldValueShown", toJson (0 : Nat)),
    ("shown", cards), ("reloaded", cards)]

def observe := observeVariant false
def observeFixed := observeVariant true

end Unit30
