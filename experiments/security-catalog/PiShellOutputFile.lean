import PiShellOutputSource

namespace HarnessSecurity.PiShellOutput
open PiShellOutputSource

inductive Shell | bash | powershell deriving DecidableEq, Repr

def Shell.label : Shell → String
  | .bash => bashPrefix
  | .powershell => powershellPrefix

/-- The OS temp directory and eight bytes returned by crypto at this attempt.
    join is the platform path operation. Neither operand comes from command text. -/
structure Site where
  tmp : String
  bytes : Vector UInt8 8
  deriving DecidableEq, Repr

private def digit (n : Nat) := "0123456789abcdef".toList[n % 16]!

def pathAt (join : String → String → String) (sh : Shell) (site : Site) :=
  let hex := String.ofList (site.bytes.toList.flatMap fun b => [digit (b.toNat / 16),digit b.toNat])
  join site.tmp (basename sh.label hex)

inductive Trigger
  | buffered (raw decoded lines bytes limit : Nat)
  | snapshot (persist : Bool) (decoded lines bytes limit : Nat)
  deriving Repr

def needed : Trigger → Bool
  | .buffered r d n b l => over r d n b l
  | .snapshot persist d n b l => persist && (d > b || n > l)

/-- Events at a single accumulator. Stream callbacks are attached to the stream
    returned at creation. A synchronous create exception leaves it uninstalled. -/
inductive Event
  | ensure (reason : Trigger) (site : Site) (returned : Bool)
  | opened | error | readFull
  deriving Repr

structure File where
  site : Site
  opened : Bool := false
  failed : Bool := false
  removed : Bool := false
  deriving DecidableEq, Repr

inductive Request
  | create (path flag : String) (mode : Nat)
  | remove (path : String) (force : Bool)
  | read (path mode : String)
  deriving DecidableEq, Repr, BEq

def step (join : String → String → String) (sh : Shell) : Option File → Event → Option File × List Request
  | none, .ensure reason site returned =>
    if needed reason then
      (if returned then some { site } else none, [.create (pathAt join sh site) flags mode])
    else (none,[])
  | none, _ => (none,[])
  | some f, .ensure .. => (some f,[])
  | some f, .opened => (some {f with opened := true},[])
  | some f, .error =>
    if f.opened && !f.removed then
      (some {f with failed := true, removed := true},[.remove (pathAt join sh f.site) true])
    else (some {f with failed := true},[])
  | some f, .readFull =>
    (some f,if f.failed then [] else [.read (pathAt join sh f.site) readMode])

def before (join : String → String → String) (sh : Shell) (events : List Event) :=
  events.foldl (fun state event => (step join sh state event).1) none

def trace (join : String → String → String) (sh : Shell) (state : Option File) : List Event → List Request
  | [] => []
  | ev :: tail =>
    let (next,out) := step join sh state ev
    out ++ trace join sh next tail

/-- Evaluation of the effectful fragment used by the pinned open/error
    listeners. removeOnce interprets the nullish assignment to the cleanup
    promise. The path operand is captured in the stream constructor. -/
def applyCmd (join : String → String → String) (sh : Shell) (f : File) : Cmd → File × List Request
  | .markOpen => ({f with opened := true},[])
  | .markFailed => ({f with failed := true},[])
  | .removeOnce =>
    if f.removed then (f,[]) else ({f with removed := true},[.remove (pathAt join sh f.site) true])
  | .whenOpened cmd => if f.opened then applyCmd join sh f cmd else (f,[])
  | .whenSaved cmd => if f.failed then (f,[]) else applyCmd join sh f cmd

def evalHandler (join : String → String → String) (sh : Shell) (f : File) : List Cmd → File × List Request
  | [] => (f,[])
  | cmd :: cmds =>
    let (next,out) := applyCmd join sh f cmd
    let (last,more) := evalHandler join sh next cmds
    (last,out ++ more)

def sourceStep (join : String → String → String) (sh : Shell) : Option File → Event → Option File × List Request
  | some f, .opened =>
    let (next,out) := evalHandler join sh f openHandler
    (some next,out)
  | some f, .error =>
    let (next,out) := evalHandler join sh f errorHandler
    (some next,out)
  | state, ev => step join sh state ev

theorem callback_translation (join) (sh) (state : Option File) (ev : Event) :
    sourceStep join sh state ev = step join sh state ev := by
  cases state with
  | none => cases ev <;> rfl
  | some f =>
    cases ev with
    | ensure _ _ _ | readFull => rfl
    | opened => rfl
    | error =>
      obtain ⟨site,op,bad,gone⟩ := f
      cases op <;> cases bad <;> cases gone <;> rfl

def sourceTrace (join : String → String → String) (sh : Shell) (state : Option File) : List Event → List Request
  | [] => []
  | ev :: rest =>
    let (next,out) := sourceStep join sh state ev
    out ++ sourceTrace join sh next rest

theorem trace_translation (join) (sh) (state : Option File) (events : List Event) :
    sourceTrace join sh state events = trace join sh state events := by
  induction events generalizing state with
  | nil => rfl
  | cons ev tail ih => simp [sourceTrace,trace,callback_translation,ih]

theorem stock_threshold (raw decoded lines : Nat) :
    needed (.buffered raw decoded lines byteLimit lineLimit) = true ↔
      raw > 51200 ∨ decoded > 51200 ∨ lines > 2000 := by
  simp [needed,over,byteLimit,lineLimit,or_assoc]

/-- A resource-level certificate at the precise callback, including the
    accumulator's state immediately before the call to Node. -/
def permits (join : String → String → String) (sh : Shell) (state : Option File) (ev : Event) : Request → Prop
  | .create path flag mask => ∃ reason site returned, ev = .ensure reason site returned ∧
      state = none ∧ needed reason = true ∧ path = pathAt join sh site ∧ flag = "wx" ∧ mask = 384
  | .remove path force => ∃ f, state = some f ∧ ev = .error ∧ f.opened = true ∧
      f.removed = false ∧ path = pathAt join sh f.site ∧ force = true
  | .read path flag => ∃ f, state = some f ∧ ev = .readFull ∧ f.failed = false ∧
      path = pathAt join sh f.site ∧ flag = "r"

private theorem at_step (join) (sh) (state : Option File) (ev : Event) (req : Request)
    (issued : req ∈ (step join sh state ev).2) : permits join sh state ev req := by
  cases state with
  | none =>
    cases ev with
    | ensure r site returned =>
      by_cases need : needed r = true <;> simp [step,need] at issued
      subst req
      exact ⟨r,site,returned,rfl,rfl,need,rfl,rfl,rfl⟩
    | _ => simp [step] at issued
  | some f =>
    cases ev with
    | ensure r site ret => simp [step] at issued
    | opened => simp [step] at issued
    | error =>
      cases op : f.opened <;> cases rm : f.removed <;> simp [step,op,rm] at issued
      subst req
      exact ⟨f,rfl,rfl,op,rm,rfl,rfl⟩
    | readFull =>
      cases bad : f.failed <;> simp [step,bad] at issued
      subst req
      exact ⟨f,rfl,rfl,bad,rfl,rfl⟩

theorem origin (join) (sh) (events : List Event) (req : Request) (hit : req ∈ trace join sh none events) :
    ∃ prior ev tail, events = prior ++ ev :: tail ∧ permits join sh (before join sh prior) ev req := by
  have locate (start : Option File) (xs : List Event) (seen : req ∈ trace join sh start xs) :
      ∃ prior ev tail, xs = prior ++ ev :: tail ∧
        permits join sh (prior.foldl (fun s e => (step join sh s e).1) start) ev req := by
    induction xs generalizing start with
    | nil => simp [trace] at seen
    | cons e rest ih =>
      obtain here | later := List.mem_append.mp seen
      · exact ⟨[],e,rest,rfl,at_step _ _ _ _ _ here⟩
      · obtain ⟨prior,ev,tail,eq,ok⟩ := ih _ later
        exact ⟨e::prior,ev,tail,by simp [eq],ok⟩
  exact locate none events hit

/-- Once a stream is installed, later events retain its original path inputs. -/
private theorem retains (join) (sh) (f : File) (ev : Event) :
    ∃ g, (step join sh (some f) ev).1 = some g ∧ g.site = f.site := by
  cases ev <;> simp [step]
  split <;> simp

private theorem fromRight {P : List α → Prop} (xs : List α)
    (nil : P []) (append_singleton : ∀ xs e, P xs → P (xs ++ [e])) : P xs := by
  have go (ys : List α) : P ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons e rest ih => simpa using append_singleton rest.reverse e ih
  simpa using go xs.reverse

theorem installed_at (join) (sh) (prior : List Event) (f : File)
    (has : before join sh prior = some f) :
    ∃ reason, Event.ensure reason f.site true ∈ prior ∧ needed reason = true := by
  induction prior using fromRight generalizing f with
  | nil => cases has
  | append_singleton xs ev ih =>
    have last : (step join sh (before join sh xs) ev).1 = some f := by
      simpa [before,List.foldl_append] using has
    cases was : before join sh xs with
    | some g =>
      obtain ⟨next,atNext,site⟩ := retains join sh g ev
      rw [was,atNext] at last
      cases Option.some.inj last
      obtain ⟨reason,old,need⟩ := ih g was
      exact ⟨reason,List.mem_append_left _ (site ▸ old),need⟩
    | none =>
      rw [was] at last
      cases ev with
      | ensure reason site returned =>
        cases ok : needed reason <;> cases returned <;> simp [step,ok] at last
        subst f
        exact ⟨reason,by simp,ok⟩
      | _ => simp [step] at last

private def spent : Option File → Nat
  | none => 0
  | some f => if f.removed then 1 else 0

private def removal : Request → Bool
  | .remove .. => true
  | _ => false

private theorem removal_balance (join) (sh) (s : Option File) (e : Event) :
    ((step join sh s e).2.countP removal) + spent s = spent (step join sh s e).1 := by
  cases s with
  | none =>
    cases e with
    | ensure reason site returned =>
      cases ok : needed reason <;> cases returned <;> simp [step,spent,removal,ok]
    | _ => rfl
  | some f =>
    cases e with
    | error => cases a : f.opened <;> cases b : f.removed <;> simp [step,spent,removal,a,b]
    | readFull => cases bad : f.failed <;> simp [step,spent,removal,bad]
    | _ => simp [step,spent]

theorem cleanup_once (join) (sh) (events : List Event) :
    (trace join sh none events).countP removal ≤ 1 := by
  have total (state : Option File) :
      (trace join sh state events).countP removal + spent state =
        spent (events.foldl (fun s e => (step join sh s e).1) state) := by
    induction events generalizing state with
    | nil => simp [trace]
    | cons ev rest ih =>
      change (((step join sh state ev).2 ++ trace join sh (step join sh state ev).1 rest).countP removal) + _ = _
      rw [List.countP_append]
      have one := removal_balance join sh state ev
      have tail := ih (step join sh state ev).1
      simp only [List.foldl_cons]
      omega
  have t := total none
  simp only [spent,Nat.add_zero] at t
  rw [t]
  cases events.foldl (fun s e => (step join sh s e).1) none with
  | none => decide
  | some f => cases yes : f.removed <;> simp [yes]

end HarnessSecurity.PiShellOutput
