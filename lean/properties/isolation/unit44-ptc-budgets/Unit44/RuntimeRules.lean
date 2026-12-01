import Lean.Data.Json

/-! Independent judge for B1–B5 of `spec/isolation/unit44-ptc-budgets.md` on the real
runtime observations of `evidence/isolation/unit44-ptc-budgets/ptc-budgets.spec.ts`. It
reads the engine, the case and the observation and does not use the semantic model.

Fixture facts: a program calls `tools.mark("before")`, prints, then calls
`tools.mark("after")`. `fits` prints `hello`, `overflow` 128 `x`, both with a 64-byte
budget; `deadline` (256-byte budget) and `tight-deadline` (64) print `began` and then wait
forever under a 750 ms deadline. Afterwards a fresh run prints `fresh`. The observation
reports the retained text, the truncation flag, the callbacks that ran, the settlement,
the fresh run's text and the serialized size of the failure diagnostic. `late-callback`:
run `old` (750 ms) waits in a callback past its deadline; a fresh run `fresh` starts and
waits; then `old`'s callback returns, then `fresh`'s. Stages report the callbacks each run
made after each step; outputs are the two runs' texts. -/

open Lean

namespace Unit44.RuntimeRules

structure Input where
  engine : String
  mode : String
  deriving FromJson

abbrev Answer := Json

def get (j : Json) (k : String) : Json := (j.getObjVal? k).toOption.getD Json.null
def strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
def text (o : Json) : String := (get o "text").getStr?.toOption.getD ""
def charge (o : Json) : Nat := (get o "terminalBytes").getNat?.toOption.getD 0

/-- B3: the serialized size of the retained output entries. -/
def serialized (s : String) : Nat := (Json.compress (Json.arr (if s.isEmpty then #[] else #[Json.str s]))).utf8ByteSize

def emitted (i : Input) : String :=
  if i.mode == "fits" then "hello\n" else if i.mode == "overflow" then String.ofList (List.replicate 128 'x') ++ "\n"
  else "began\n"

def cap (i : Input) : Nat := if i.mode == "deadline" then 256 else 64

/-- B1–B4: an ordered prefix of the output is kept, truncation is flagged exactly when
something was dropped, the kept output and the diagnostic fit the budget together, and
truncation alone does not fail the run or skip later callbacks. B5: at the deadline the
output captured so far is kept and later callbacks do not run. -/
def configured (i : Input) (o : Json) : Bool :=
  let timedOut := i.mode == "deadline" || i.mode == "tight-deadline"
  let t := text o
  (emitted i).startsWith t && get o "truncated" == toJson (t != emitted i) &&
    serialized t + charge o ≤ cap i &&
    get o "calls" == strs (if timedOut then ["before"] else ["before", "after"]) &&
    get o "error" == Json.str (if timedOut then "timeout" else "success") &&
    get o "fresh" == Json.str "fresh\n" &&
    (if timedOut then charge o > 0 else charge o == 0) &&
    -- B5: with room to spare, the output captured before the deadline is kept whole.
    (i.mode != "deadline" || t == "began\n") && (i.mode != "fits" || t == "hello\n")

/-- B5: the expired run settles as a timeout and keeps none of the output it would have
produced after its deadline; its late callback's continuation never runs; the fresh run
is unaffected. -/
def lateCallback (o : Json) : Bool :=
  get o "expiredError" == Json.str "timeout" && get o "doneError" == Json.null &&
    get o "outputs" == strs ["", "fresh\n"] &&
    get o "stages" == Json.arr #[Json.arr #[strs ["old-enter"], strs []], Json.arr #[strs ["old-enter"], strs []],
      Json.arr #[strs ["old-enter"], strs ["fresh-enter"]], Json.arr #[strs ["old-enter"], strs ["fresh-enter"]],
      Json.arr #[strs ["old-enter"], strs ["fresh-enter", "fresh-after"]]]

def Spec (i : Input) (o : Answer) : Prop :=
  (if i.mode == "late-callback" then lateCallback o else configured i o) = true

instance (i : Input) (o : Answer) : Decidable (Spec i o) := by unfold Spec; infer_instance

end Unit44.RuntimeRules
