namespace HarnessSecurity.ImageStoreIR

/-- File-namespace requests and named directory-durability helpers. A single
    normalized image supplies exactly one chunk to the stage writer. -/
inductive Op
  | home | stagingDir | create | write | flush | close | objectDir | link
  | hashExisting | unlinkStage | protect | syncShard | syncObjects
  deriving Repr, DecidableEq, BEq

inductive Reply | ok | exists | failed deriving Repr, DecidableEq, BEq

inductive Code
  | pure (result : Reply)
  | issue (op : Op)
  | seq (a b : Code)
  | onError (a recovery : Code)
  | onExists (a recovery : Code)
  | ignoreError (a : Code)
  deriving Repr

abbrev Trace := List (Op × Reply)
abbrev Outcome := Reply × Trace

/-- Exhaustive abstract interpretation. An issue records the request even on
    failure. Sequential composition and handlers preserve the preceding trace. -/
private def chain (takeNext : Reply → Bool) (xs ys : List Outcome) : List Outcome :=
  xs.flatMap fun (r, before) =>
    if takeNext r then ys.map fun (s, after) => (s, before ++ after) else [(r, before)]

private def answers (op : Op) : List Reply :=
  if op == .link then [.ok, .exists, .failed] else [.ok, .failed]

def paths : Code → List Outcome
  | .pure r => [(r, [])]
  | .issue op => (answers op).map fun r => (r, [(op, r)])
  | .seq a b => chain (· == .ok) (paths a) (paths b)
  | .onError a b => chain (· != .ok) (paths a) (paths b)
  | .onExists a b => chain (· == .exists) (paths a) (paths b)
  | .ignoreError a => (paths a).map fun x => (.ok, x.2)

/-- A host reply can depend on the entire history, including earlier failures.
    Only link gives EEXIST its own catch branch; other errors are collapsed. -/
abbrev Host := Trace → Op → Reply

private def classify (op : Op) (r : Reply) :=
  if op != .link && r == .exists then .failed else r

private def continueRun (go : Reply → Bool) (a : Outcome) (next : Trace → Outcome) : Outcome :=
  if go a.1 then
    let b := next a.2
    (b.1,a.2 ++ b.2)
  else a

def execute (host : Host) (history : Trace) : Code → Outcome
  | .pure r => (r,[])
  | .issue op =>
    let r := classify op (host history op)
    (r,[(op,r)])
  | .seq a b => continueRun (· == .ok) (execute host history a) (fun t => execute host (history ++ t) b)
  | .onError a b => continueRun (· != .ok) (execute host history a) (fun t => execute host (history ++ t) b)
  | .onExists a b => continueRun (· == .exists) (execute host history a) (fun t => execute host (history ++ t) b)
  | .ignoreError a => (.ok,(execute host history a).2)

private theorem continue_mem (go : Reply → Bool) (a : Outcome) (next : Trace → Outcome)
    (xs ys : List Outcome) (left : a ∈ xs) (right : ∀ t, next t ∈ ys) :
    continueRun go a next ∈ chain go xs ys := by
  obtain ⟨r,t⟩ := a
  apply List.mem_flatMap.mpr
  refine ⟨(r,t),left,?_⟩
  cases cond : go r with
  | false => simp [continueRun,cond]
  | true =>
    simp only [continueRun,cond,↓reduceIte]
    exact List.mem_map.mpr ⟨next t,right t,rfl⟩

theorem execution_covered (host : Host) (history : Trace) (p : Code) :
    execute host history p ∈ paths p := by
  induction p generalizing history with
  | pure r => exact List.mem_singleton_self _
  | issue op =>
    apply List.mem_map.mpr
    refine ⟨classify op (host history op),?_,rfl⟩
    cases host history op <;> cases op <;> simp +decide [classify,answers]
  | seq a b ha hb => exact continue_mem _ _ _ _ _ (ha _) (fun _ => hb _)
  | onError a b ha hb => exact continue_mem _ _ _ _ _ (ha _) (fun _ => hb _)
  | onExists a b ha hb => exact continue_mem _ _ _ _ _ (ha _) (fun _ => hb _)
  | ignoreError a ha => exact List.mem_map.mpr ⟨_,ha history,rfl⟩

def successful (p : Code) : List Trace :=
  (paths p).filterMap fun (r, t) => if r == .ok then some t else none

theorem success_mem (p : Code) (t : Trace) (h : (.ok,t) ∈ paths p) : t ∈ successful p :=
  List.mem_filterMap.mpr ⟨(.ok,t),h,rfl⟩

end HarnessSecurity.ImageStoreIR
