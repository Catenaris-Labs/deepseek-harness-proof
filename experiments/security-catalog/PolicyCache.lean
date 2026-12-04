import WebPermissionCommand
import Escalation
import «PolicyCacheProgram.types»

namespace HarnessSecurity.PolicyCache
open Pure

abbrev Row (α : Type) := Nat × α

structure Cell (σ : Type) where
  count : Nat
  state : σ
  deriving DecidableEq, Repr

inductive Read (σ : Type) | ok (cell : Cell σ) | gap (retained : Cell σ)
  deriving DecidableEq, Repr

def cursor (count : Nat) : Int := (count : Int) - 1

def numbered (n : Nat) : List α → List (Row α)
  | [] => []
  | e::es => (n,e)::numbered (n+1) es

theorem numbered_append (n : Nat) (xs ys : List α) :
    numbered n (xs++ys) = numbered n xs ++ numbered (n+xs.length) ys := by
  induction xs generalizing n with
  | nil => simp [numbered]
  | cons x xs ih => simp [numbered,ih,Nat.add_assoc,Nat.add_comm 1]

def build (step : σ → α → σ) (init : σ) (rows : List (Row α)) : Cell σ :=
  ⟨(rows.getLast?.map (fun r => r.1+1)).getD 0,rows.foldl (fun s r => step s r.2) init⟩

def scan (step : σ → α → σ) : Nat → Cell σ → List (Row α) → Read σ
  | 0,c,_ => .ok c
  | _+1,c,[] => .gap c
  | k+1,c,(seq,e)::es => if pcGap false seq c.count then .gap c
    else scan step k ⟨c.count+1,step c.state e⟩ es

def advance (step : σ → α → σ) (c : Cell σ) (rows : List (Row α)) (endCount : Nat) : Read σ :=
  if pcCaught (cursor c.count) (cursor endCount) then .ok c
  else scan step (endCount-c.count) c (rows.drop c.count)

def read (step : σ → α → σ) (init : σ) (cached : Option (Cell σ)) (rows : List (Row α)) :=
  match cached with
  | none => Read.ok (build step init rows)
  | some c => advance step c rows rows.length

def drive (step : σ → α → σ) (init : σ) (cached : Option (Cell σ)) (rows : List (Row α)) (r : Row α) :=
  let append := fun c : Cell σ => Read.ok ⟨r.1+1,step c.state r.2⟩
  match cached with
  | none => append (build step init (rows.take r.1))
  | some c => if pcCaught (cursor c.count) r.1 then .ok c else
    match advance step c rows r.1 with
    | .gap partialCell => .gap partialCell
    | .ok caught => append caught

theorem scan_numbered (step : σ → α → σ) (s : σ) (n : Nat) (xs : List α) :
    scan step xs.length ⟨n,s⟩ (numbered n xs) = .ok ⟨n+xs.length,xs.foldl step s⟩ := by
  induction xs generalizing n s with
  | nil => simp [scan,numbered]
  | cons x xs ih => simp [scan,numbered,pcGap,ih]; omega

theorem numbered_length (n : Nat) (xs : List α) : (numbered n xs).length = xs.length := by
  induction xs generalizing n with | nil => rfl | cons x xs ih => simp [numbered,ih]

private theorem numbered_last (n : Nat) (x : α) (xs : List α) :
    ((numbered n (x::xs)).getLast?.map (fun r => r.1+1)).getD 0 = n+xs.length+1 := by
  induction xs generalizing n x with
  | nil => simp [numbered]
  | cons y ys ih =>
    change ((numbered (n+1) (y::ys)).getLast?.map _).getD 0 = _
    rw [ih]; simp; omega

private theorem numbered_fold (step : σ → α → σ) (n : Nat) (xs : List α) (s : σ) :
    (numbered n xs).foldl (fun s r => step s r.2) s = xs.foldl step s := by
  induction xs generalizing n s with | nil => rfl | cons x xs ih => simp [numbered,ih]

theorem cold_read (step : σ → α → σ) (s : σ) (xs : List α) :
    read step s none (numbered 0 xs) = .ok ⟨xs.length,xs.foldl step s⟩ := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [read,build,numbered_last,numbered_fold]

theorem prefix_advance (step : σ → α → σ) (s : σ) (pre tail : List α) :
    advance step ⟨pre.length,pre.foldl step s⟩ (numbered 0 (pre++tail)) (pre++tail).length =
      .ok ⟨(pre++tail).length,(pre++tail).foldl step s⟩ := by
  cases tail with
  | nil => simp [advance,pcCaught,cursor]
  | cons x xs =>
    have later : pcCaught (cursor pre.length) (cursor (pre++x::xs).length) = false := by
      simp [pcCaught,cursor]
    have drop : (numbered 0 (pre++x::xs)).drop pre.length = numbered pre.length (x::xs) := by
      rw [numbered_append, ← numbered_length 0 pre, List.drop_left]; simp [numbered_length]
    unfold advance
    rw [later]; simp only [Bool.false_eq_true,ite_false,drop,List.length_append,Nat.add_sub_cancel_left,
      scan_numbered,List.foldl_append]

private theorem scan_with_future (step : σ → α → σ) (s : σ) (n : Nat) (xs : List α) (future : List (Row α)) :
    scan step xs.length ⟨n,s⟩ (numbered n xs ++ future) = .ok ⟨n+xs.length,xs.foldl step s⟩ := by
  induction xs generalizing n s with
  | nil => simp [scan]
  | cons x xs ih => simp [scan,numbered,pcGap,ih]; omega

theorem drive_catchup (step : σ → α → σ) (s : σ) (pre gap : List α) (e : α) (future : List α) :
    let n := pre.length+gap.length
    drive step s (some ⟨pre.length,pre.foldl step s⟩)
      (numbered 0 (pre++(gap++e::future))) (n,e) =
      .ok ⟨n+1,step ((pre++gap).foldl step s) e⟩ := by
  dsimp only
  have admiss : pcCaught (cursor pre.length) ((pre.length+gap.length : Nat) : Int) = false := by
    simp [pcCaught,cursor]; omega
  have suffix : (numbered 0 (pre++(gap++e::future))).drop pre.length =
      numbered pre.length gap ++ numbered (pre.length+gap.length) (e::future) := by
    rw [numbered_append, ← numbered_length 0 pre, List.drop_left]; simp [numbered_length,numbered_append]
  simp only [drive,admiss,Bool.false_eq_true,ite_false]
  cases gap with
  | nil => simp [advance,pcCaught,cursor]
  | cons x xs =>
    have ahead : pcCaught (cursor pre.length) (cursor (pre.length+(x::xs).length)) = false := by
      simp [pcCaught,cursor]
    unfold advance
    rw [ahead]
    simp only [Bool.false_eq_true,ite_false,suffix,Nat.add_sub_cancel_left,scan_with_future,List.foldl_append]

theorem warm_read (step : σ → α → σ) (s : σ) (pre tail : List α) :
    read step s (some ⟨pre.length,pre.foldl step s⟩) (numbered 0 (pre++tail)) =
      .ok ⟨(pre++tail).length,(pre++tail).foldl step s⟩ := by
  simpa [read,numbered_length] using prefix_advance step s pre tail

theorem repeated_delivery (step : σ → α → σ) (s : σ) (c : Cell σ) (rows : List (Row α))
    (r : Row α) (old : r.1 < c.count) : drive step s (some c) rows r = .ok c := by
  simp [drive,pcCaught,cursor]; omega

/-- If a gap interrupts catch-up, the mutable live cell has exactly the
    valid prefix. A cold restore uses a local accumulator and propagates an error. -/
theorem gap_prefix (step : σ → α → σ) (s : σ) (n : Nat) (xs : List α)
    (rest : List (Row α)) (bad : rest.head?.all (fun r => r.1 != n+xs.length) = true) (k : Nat) :
    scan step (xs.length+(k+1)) ⟨n,s⟩ (numbered n xs ++ rest) =
      .gap ⟨n+xs.length,xs.foldl step s⟩ := by
  induction xs generalizing s n with
  | nil => cases rest with
    | nil => simp [numbered,scan]
    | cons r rs => simp [numbered,scan,pcGap] at *; grind
  | cons x xs ih =>
    have cut : n+(x::xs).length = (n+1)+xs.length := by simp; omega
    rw [cut] at bad ⊢
    change scan step ((xs.length+1)+(k+1)) _ _ = _
    rw [show xs.length+1+(k+1) = (xs.length+(k+1))+1 by omega]
    simpa [numbered,scan,pcGap] using ih (step s x) (n+1) bad

structure Checkpoint (σ : Type) where
  version : Int
  watermark : Int
  /-- The versioned state's schema parser can reject its payload. -/
  parsed : Option σ

inductive Cold (σ : Type) | reread | invalid | gap | ok (watermark : Int) (state : σ)
  deriving Repr, DecidableEq

def lastSeq (base : Nat) (xs : List (Row α)) :=
  (xs.getLast?.map (fun r => (r.1 : Int))).getD (cursor base)

def restore (step : σ → α → σ) (init : σ) (version : Int) (row : Option (Checkpoint σ))
    (base : Nat) (xs : List (Row α)) : Cold σ := Id.run do
  let endSeq := lastSeq base xs
  let before := cursor base
  let ver := (row.map Checkpoint.version).getD 0
  let water := (row.map Checkpoint.watermark).getD before
  let usable := pcUsable row.isSome ver version water before endSeq
  if pcRetry usable base then return .reread
  let some s := (if usable then row.bind Checkpoint.parsed else some init) | return .invalid
  let index := (pcStart (if usable then water else before) base).toNat
  let remaining := xs.drop index
  match scan step remaining.length ⟨base+index,s⟩ remaining with
  | .gap _ => return .gap
  | .ok c => return .ok endSeq c.state

private theorem last_numbered (base : Nat) (xs : List α) :
    lastSeq base (numbered base xs) = cursor (base+xs.length) := by
  cases xs with
  | nil => simp [lastSeq,numbered]
  | cons x xs =>
    induction xs generalizing base x with
    | nil => simp [lastSeq,numbered,cursor]
    | cons y ys ih =>
      change lastSeq (base+1) (numbered (base+1) (y::ys)) = _
      rw [ih]; simp [cursor]; omega

theorem full_refold (step : σ → α → σ) (s : σ) (version : Int) (xs : List α) :
    restore step s version none 0 (numbered 0 xs) = .ok (cursor xs.length) (xs.foldl step s) := by
  simp [restore,pcRetry,pcUsable,pcStart,cursor,last_numbered,numbered_length,scan_numbered]

/-- The supplied slice may begin before the checkpoint. Its overlapping
    events are skipped exactly once. The row must describe the actual prefix. -/
theorem checkpoint_replay (step : σ → α → σ) (s : σ) (v : Int) (pre overlap tail : List α) :
    let cut := pre.length+overlap.length
    restore step s v (some ⟨v,cursor cut,some ((pre++overlap).foldl step s)⟩)
      pre.length (numbered pre.length (overlap++tail)) =
        .ok (cursor (cut+tail.length)) ((pre++overlap++tail).foldl step s) := by
  dsimp only
  have h : pcUsable true v v (cursor (pre.length+overlap.length)) (cursor pre.length)
      (lastSeq pre.length (numbered pre.length (overlap++tail))) = true := by
    simp [last_numbered,pcUsable,cursor]
  have start : (pcStart (cursor (pre.length+overlap.length)) pre.length).toNat = overlap.length := by
    simp [pcStart,cursor]; omega
  have drop : (numbered pre.length (overlap++tail)).drop overlap.length =
      numbered (pre.length+overlap.length) tail := by
    rw [numbered_append, ← numbered_length pre.length overlap, List.drop_left]
  simp only [last_numbered,List.length_append] at h
  simp [restore,h,pcRetry,start,drop,numbered_length,scan_numbered,last_numbered,List.foldl_append,Nat.add_assoc]

/-- Observing an in-range schema-valid row does not authenticate its state.
    With an empty suffix the stored mode is returned verbatim. -/
theorem checkpoint_empty_tail (step : σ → α → σ) (s stored : σ) (v : Int) (base : Nat) :
    restore step s v (some ⟨v,cursor base,some stored⟩) base [] = .ok (cursor base) stored := by
  simp [restore,lastSeq,pcUsable,pcRetry,pcStart,cursor,scan]

abbrev E := Escalation.Event
def mode (old : Option String) (e : E) :=
  if escalationModeEvent e.tag then some e.mode else old
def policy (old : Option String) (e : E) :=
  if escalationPolicyEvent e.tag then some e.policy else old

/-- This convenience view is defined on contiguous histories with a matching cached prefix.
    warm_read proves its gap branch is unreachable on this domain. -/
def selected (step : Option String → E → Option String) (pre tail : List E) : Option String :=
  match read step none (some ⟨pre.length,pre.foldl step none⟩) (numbered 0 (pre++tail)) with
  | .ok c => c.state
  | .gap _ => none

theorem selected_replay (step : Option String → E → Option String) (pre tail : List E) :
    selected step pre tail = (pre++tail).foldl step none := by rw [selected,warm_read]

theorem after_last (prior tail : List E) (e : E) (isMode : escalationModeEvent e.tag = true)
    (later : ∀ x ∈ tail, escalationModeEvent x.tag = false) :
    (prior++e::tail).foldl mode none = some e.mode := by
  have irrelevant (s : Option String) : tail.foldl mode s = s := by
    induction tail generalizing s with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (by intro y hy; exact later y (List.mem_cons_of_mem x hy))]
      simp [mode,later x (by simp)]
  simp [List.foldl_append,mode,isMode,irrelevant]

/-- Mode is read at tool preparation. The approval service may read the
    approval policy at a later cut. Both samples belong to the same selected
    Session. A call without an agent uses deployment settings. -/
def tool (f : Escalation.Family) (p : Escalation.Policy) (c : Escalation.Call)
    (a : Escalation.Args) (d : Escalation.Decision) (mp mt ap atail : List E) :=
  let m := if c.agent.isSome then selected mode mp mt else none
  let v := if c.agent.isSome then selected policy ap atail else none
  Escalation.apply f {p with mode := m.getD p.mode} c a {d with policy := v.getD d.policy}

theorem independent_cuts (f : Escalation.Family) (p : Escalation.Policy) (c : Escalation.Call)
    (a : Escalation.Args) (d : Escalation.Decision) (mp mt ap atail : List E) (out : Escalation.Policy)
    (agent : c.agent.isSome = true) (entered : (tool f p c a d mp mt ap atail).output = some out) :
    let standing := ((mp++mt).foldl mode none).getD p.mode
    let decision := {d with policy := ((ap++atail).foldl policy none).getD d.policy}
    out.mode = standing ∨
      (∃ why, a.desired = some out.mode ∧ a.justification = some why ∧ a.blank = false ∧
        escalationWider standing out.mode = true ∧ Escalation.admitted c decision ∧
        (tool f p c a d mp mt ap atail).asked = some (Escalation.question c out.mode why) ∧
        out.workspaceRoot = p.workspaceRoot ∧ out.extra = p.extra ∧ out.sessionId = p.sessionId) := by
  dsimp only
  by_cases same : out.mode = ((mp++mt).foldl mode none).getD p.mode
  · exact .inl same
  · right
    simp only [tool,agent,ite_true,selected_replay] at entered ⊢
    exact Escalation.changed_requires_approval _ _ _ _ _ _ entered same

def modeRecord (m : String) : E := ⟨pcModeTag,pcModeValue m,""⟩

/-- A last mode write committed by the stock /permission command carries
    both session-object and policy provenance, even if the command later fails
    or the tool consults its projection after more unrelated events. -/
theorem command_standing (env : WebPermissionCommand.Environment) (req : WebPermissionCommand.Request)
    (id : Nat) (m : String) (committed : (id,Presets.Event.sandbox m) ∈ (WebPermissionCommand.trace env req).edits)
    (mp mt prior tail : List E) (atRead : mp++mt = prior++modeRecord m::tail)
    (lastWrite : ∀ x ∈ tail, escalationModeEvent x.tag = false) :
    selected mode mp mt = some m ∧
    ∃ live name b, env.lookup req.sid = some live ∧ id = live.objectId ∧
      (WebPermissionCommand.trace env req).start = some (id,name) ∧
      (env.owner = true ∨ (env.available = true ∧ ∃ i,
        Remote.permittedAt (env.policy req) WebPermissionCommand.endpoint i (Remote.session req.sid))) ∧
      Presets.resolve env.presets env.auto (JsText.trim name) = some b ∧ b.sandbox = m := by
  constructor
  · rw [selected_replay,atRead,after_last prior tail (modeRecord m) (by rfl) lastWrite]
    rfl
  · obtain ⟨live,name,b,lookup,_,oid,start,_,auth,sel,_,event⟩ :=
      WebPermissionCommand.command_write_authority _ _ _ _ committed
    exact ⟨live,name,b,lookup,oid,start,auth,sel,by rcases event with h | h | h <;> simp_all⟩

theorem rpc_standing (req : Presets.Request) (owner available auto admit : Bool)
    (before after : Remote.IdGroups) (dec : Presets.Request → Remote.Snapshot)
    (sessions : String → Option Presets.Reads) (entries : List (String × Presets.Bundle))
    (defaults : Presets.Bundle) (capacity : Nat) (sid m : String)
    (committed : (sid,Presets.Event.sandbox m) ∈
      Presets.switchLog req owner available auto admit before after dec sessions entries defaults capacity)
    (mp mt prior tail : List E) (atRead : mp++mt = prior++modeRecord m::tail)
    (lastWrite : ∀ x ∈ tail, escalationModeEvent x.tag = false) :
    selected mode mp mt = some m ∧ sid = req.sid ∧ (req.target = "auto" → admit = true) ∧
      (owner = true ∨ (available = true ∧ ∃ i, Remote.permittedAt (dec req) Presets.action i (Remote.session req.sid))) ∧
      ∃ b, Presets.resolve entries auto req.target = some b ∧ b.sandbox = m := by
  obtain ⟨sidEq,autoOK,auth,_,b,_,sel,which⟩ := Presets.switch_log_provenance _ _ _ _ _ _ _ _ _ _ _ _ _ _ committed
  refine ⟨?_,sidEq,autoOK,auth,b,sel,?_⟩
  · rw [selected_replay,atRead,after_last prior tail (modeRecord m) (by rfl) lastWrite]
    rfl
  · rcases which with h | h | h <;> simp_all

/-- Interpret the state event committed at one exact position in a command's
    edit list. Another Session object's row cannot supply this occurrence. -/
def commandModeAt (oid : Nat) (env : WebPermissionCommand.Environment)
    (req : WebPermissionCommand.Request) (index : Nat) : Option E := do
  let (dest,Presets.Event.sandbox m) ← (WebPermissionCommand.trace env req).edits[index]? | none
  if dest = oid then some (modeRecord m) else none

theorem tool_after_command (f : Escalation.Family) (p : Escalation.Policy) (c : Escalation.Call)
    (a : Escalation.Args) (d : Escalation.Decision) (env : WebPermissionCommand.Environment)
    (req : WebPermissionCommand.Request) (oid index : Nat) (m : String)
    (row : (WebPermissionCommand.trace env req).edits[index]? = some (oid,.sandbox m))
    (prior tail ap atail : List E) (noLater : ∀ x ∈ tail, escalationModeEvent x.tag = false)
    (out : Escalation.Policy) (agent : c.agent.isSome = true)
    (sent : (tool f p c a d prior ((commandModeAt oid env req index).toList++tail) ap atail).output = some out) :
    (env.owner = true ∨ (env.available = true ∧ ∃ i,
      Remote.permittedAt (env.policy req) WebPermissionCommand.endpoint i (Remote.session req.sid))) ∧
    (∃ live name b, env.lookup req.sid = some live ∧ oid = live.objectId ∧
      (WebPermissionCommand.trace env req).start = some (oid,name) ∧
      Presets.resolve env.presets env.auto (JsText.trim name) = some b ∧ b.sandbox = m) ∧
    (out.mode = m ∨ (∃ why, a.desired = some out.mode ∧ a.justification = some why ∧
      escalationWider m out.mode = true ∧
      Escalation.admitted c {d with policy := ((ap++atail).foldl policy none).getD d.policy})) := by
  have hit : commandModeAt oid env req index = some (modeRecord m) := by simp [commandModeAt,row]
  rw [hit] at sent
  obtain ⟨standing,live,name,b,lookup,ident,start,auth,selectedBundle,val⟩ :=
    command_standing env req oid m (List.mem_of_getElem? row) prior (modeRecord m::tail) prior tail rfl noLater
  have result := independent_cuts f p c a d prior (modeRecord m::tail) ap atail out agent sent
  rw [selected_replay] at standing
  simp only [standing,Option.getD_some] at result
  refine ⟨auth,⟨live,name,b,lookup,ident,start,selectedBundle,val⟩,?_⟩
  rcases result with base | ⟨why,wanted,reason,_,wide,grant,_⟩
  · exact .inl base
  · exact .inr ⟨why,wanted,reason,wide,grant⟩

end HarnessSecurity.PolicyCache
