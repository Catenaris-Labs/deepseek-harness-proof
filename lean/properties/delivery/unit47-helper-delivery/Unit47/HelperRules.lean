import Lean.Data.Json

/-! Independent judge for H1–H3 of `spec/delivery/unit47-helper-delivery.md` on the Web
download observation of `evidence/delivery/unit47-helper-delivery/helper-delivery.e2e.ts`.
It reads the transport, the link state and the observation and does not use the
semantic model.

Fixture facts: a delivery card names `delivery.bin`. The Host's own file at that path
holds 256 KiB + 1 of `S`; the helper's file holds random bytes of the same length. The
workspace files are served by the SSH file provider over a real local helper process
(a pipe, or SSH). `offline`: the helper's link closes at its next byte read. Digests are
reported by origin (`source` for the helper's file, `host` for the Host's copy, `other`).
Frames sample the downloads, the received bytes' origin, the save failure and the card
before, during and after the download; `reads` counts the helper's audited reads. -/

open Lean

namespace Unit47.HelperRules

structure Input where
  transport : String
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def arr (j : Json) : List Json := (j.getArr?.toOption.map Array.toList).getD []
def yes : Json := toJson true
def no : Json := toJson false

def frame (downloads : Nat) (digest failed : Json) : Json :=
  Json.mkObj [("downloads", toJson downloads), ("digest", digest), ("failed", failed), ("card", yes)]

/-- H1: the helper's file is read, once, in the helper process, and delivered whole; the
Host's copy is neither read nor changed. H2: a lost link fails the read without falling
back to the Host's copy or returning part of it. H3: the failed download is reported and
produces no file. -/
def Spec (i : Input) (o : Answer) : Prop :=
  (let online := i.mode == "online"
   let got : Json := if online then Json.str "source" else Json.null
   let settled := if online then frame 1 got no else frame 0 Json.null yes
   (match (arr (get o "frames")).reverse with
    | last :: earlier => last == settled && !earlier.isEmpty && earlier.all (· == frame 0 Json.null no)
    | [] => false) &&
   get o "received" == got && get o "reply" == got && get o "reads" == toJson (1 : Nat) &&
   get o "helperProcess" == yes && get o "hostCopyUnchanged" == yes &&
   get o "feedback" == toJson (!online) && get o "downloads" == toJson (if online then 1 else (0 : Nat))) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit47.HelperRules
