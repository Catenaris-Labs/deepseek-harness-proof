import PolicyHistory

namespace HarnessSecurity.PresetHistory
open Pure PolicyCache PolicyPersistence PolicyHistory

/-- Values sampled by the gateway and the live preset service on one invocation. -/
structure Call where
  request : Presets.Request
  owner : Bool
  available : Bool
  auto : Bool
  admit : Bool
  before : Remote.IdGroups
  after : Remote.IdGroups
  policy : Presets.Request → Remote.Snapshot
  read : String → Option Presets.Reads
  entries : List (String × Presets.Bundle)
  defaults : Presets.Bundle
  capacity : Nat

def writes (c : Call) := Presets.switchLog c.request c.owner c.available c.auto c.admit
  c.before c.after c.policy c.read c.entries c.defaults c.capacity

def event : Presets.Event → E
  | .sandbox m => modeRecord m
  | .policy p => ⟨"approval/policy","",p⟩
  | .preset _ => ⟨"permission/preset","",""⟩
  | .endSeed => ⟨"session/end-seed","",""⟩
  | .unrelated => ⟨"other","",""⟩

inductive Source
  | rpc (call : Call) (edit : Presets.Event)
  | other (e : E)

def observed : Source → E
  | .rpc _ edit => event edit
  | .other e => e

inductive Input
  | rpc (call : Call)
  | other (e : E)

/-- Retain one entry for every append observed on the selected lifecycle,
    including preset and approval changes which advance the sequence number. -/
def rows (sid : String) : Input → List Source
  | .other e => [.other e]
  | .rpc c => (writes c).filterMap fun (dest,edit) =>
    if dest = sid then some (.rpc c edit) else none

def Authorized (c : Call) (sid m : String) : Prop :=
  c.request.sid = sid ∧ (c.request.target = "auto" → c.admit = true) ∧
  (c.owner = true ∨ (c.available = true ∧ ∃ i,
    Remote.permittedAt (c.policy c.request) Presets.action i (Remote.session sid))) ∧
  ∃ views bundle, c.read sid = some views ∧ Presets.resolve c.entries c.auto c.request.target = some bundle ∧
    bundle.sandbox = m ∧ bundle.sandbox ≠ (Presets.effective c.defaults views.forKnobs).sandbox

theorem rpc_row_authorized (sid : String) (inputs : List Input) (c : Call) (m : String)
    (hit : Source.rpc c (.sandbox m) ∈ inputs.flatMap (rows sid)) :
    Input.rpc c ∈ inputs ∧ Authorized c sid m := by
  obtain ⟨input,member,source⟩ := List.mem_flatMap.mp hit
  cases input with
  | other e => simp [rows] at source
  | rpc call =>
    obtain ⟨⟨dest,edit⟩,wrote,eq⟩ := List.mem_filterMap.mp source
    dsimp only at eq
    split at eq
    next same =>
      cases eq
      subst dest
      obtain ⟨target,auto,auth,views,b,live,found,which⟩ :=
        Presets.switch_log_provenance _ _ _ _ _ _ _ _ _ _ _ _ _ _ wrote
      have selected : b.sandbox = m ∧ b.sandbox ≠ (Presets.effective c.defaults views.forKnobs).sandbox := by
        rcases which with bad | ⟨diff,val⟩ | bad <;> simp_all
      exact ⟨member,target.symm,auto,by simpa [← target] using auth,
        views,b,by simpa [target] using live,found,selected⟩
    next => contradiction

/-- Cache I/O can interleave at any point. The routing premise compares
    session appends in order, and puts no restrictions on cache operations. -/
theorem recovered_source_at (sid : String) (v : Int) (h : Header) (inputs : List Input)
    (ops : List Op) (row : Option ModeRecord) (n : Int) (m : String) :
    let log := inputs.flatMap (rows sid)
    let final := ops.foldl (PolicyHistory.step v sid h) PolicyHistory.empty
    ops.filterMap eventOf = log.map observed →
    row ∈ [final.slot.memory,final.slot.file] →
    prepared mode none v row sid h (numbered 0 final.events) = .ok n (some m) →
    ∃ pre src tail, log = pre ++ src :: tail ∧ (observed src).mode = m ∧
      escalationModeEvent (observed src).tag = true ∧
      (∀ later ∈ tail, escalationModeEvent (observed later).tag = false) ∧
      (match src with
        | .other _ => True
        | .rpc c edit => edit = .sandbox m ∧ Input.rpc c ∈ inputs ∧ Authorized c sid m) := by
  dsimp only
  intro route member value
  obtain ⟨a,e,b,splitLog,isMode,eq,last⟩ :=
    recovered_has_last_writer v sid h ops row n m member value
  rw [events_of_run, PolicyHistory.empty] at splitLog
  simp only [List.nil_append,route] at splitLog
  obtain ⟨pre,rem,shape,_,mapped⟩ := List.map_eq_append_iff.mp splitLog
  cases rem with
  | nil => simp at mapped
  | cons src tail =>
    obtain ⟨atEvent,atTail⟩ := List.cons.inj mapped
    have srcMem : src ∈ inputs.flatMap (rows sid) := by rw [shape]; simp
    refine ⟨pre,src,tail,shape,atEvent ▸ eq,atEvent ▸ isMode,?_,?_⟩
    · intro later mem
      apply last
      rw [← atTail]
      exact List.mem_map_of_mem mem
    · cases src with
      | other => trivial
      | rpc c edit =>
        cases edit <;> simp [observed,event,modeRecord] at atEvent
            <;> subst e <;> try contradiction
        case sandbox val =>
          change val = m at eq
          subst val
          exact ⟨rfl,rpc_row_authorized sid inputs c m srcMem⟩

inductive Action
  | call (c : Call)
  | live (ticket : Nat)
  | cold (ticket : Nat)
  | settle (ticket : Nat) (outcome : Option PolicyPublication.Outcome)

def inputOf : Action → List Input
  | .call c => [.rpc c]
  | _ => []

def operations (sid : String) : Action → List Op
  | .call c => (rows sid (.rpc c)).map fun src => .append (observed src)
  | .live k => [.live k]
  | .cold k => [.cold k]
  | .settle k result => [.settle k result]

private theorem route_plan (sid : String) (plan : List Action) :
    (plan.flatMap (operations sid)).filterMap eventOf =
    ((plan.flatMap inputOf).flatMap (rows sid)).map observed := by
  induction plan with
  | nil => rfl
  | cons act rest ih =>
    simp only [List.flatMap_cons,List.filterMap_append,List.flatMap_append,List.map_append,ih]
    congr 1
    cases act <;> simp [operations,inputOf,eventOf,List.filterMap_cons,List.filterMap_map,Function.comp_def]

private theorem no_external (sid : String) (plan : List Action) (e : E) :
    Source.other e ∉ (plan.flatMap inputOf).flatMap (rows sid) := by
  intro mem
  obtain ⟨input,belongs,atInput⟩ := List.mem_flatMap.mp mem
  obtain ⟨a,_,atAction⟩ := List.mem_flatMap.mp belongs
  cases a <;> simp [inputOf] at atAction
  subst input
  obtain ⟨⟨dest,edit⟩,_,eq⟩ := List.mem_filterMap.mp atInput
  dsimp only at eq
  split at eq <;> simp at eq

private def ledger (sid : String) (plan : List Action) :=
  (plan.flatMap inputOf).flatMap (rows sid)

/-- Locate a log position inside one invocation's contribution. Repeated
    invocations with identical sampled values still have distinct positions. -/
private theorem locate (sid : String) (plan : List Action) (pos : Nat) (src : Source)
    (hit : (ledger sid plan)[pos]? = some src) :
    ∃ left c right j, plan = left ++ .call c :: right ∧
      (rows sid (.rpc c))[j]? = some src ∧ pos = (ledger sid left).length + j := by
  induction plan generalizing pos with
  | nil => simp [ledger] at hit
  | cons a rest ih =>
    change ((inputOf a ++ rest.flatMap inputOf).flatMap (rows sid))[pos]? = some src at hit
    rw [List.flatMap_append] at hit
    by_cases early : pos < ((inputOf a).flatMap (rows sid)).length
    · rw [List.getElem?_append_left early] at hit
      cases a with
      | call c => exact ⟨[],c,rest,pos,rfl,by simpa [inputOf] using hit,by simp [ledger]⟩
      | live k => simp [inputOf] at hit
      | cold k => simp [inputOf] at hit
      | settle k outcome => simp [inputOf] at hit
    · rw [List.getElem?_append_right (Nat.le_of_not_gt early)] at hit
      obtain ⟨left,c,right,j,shape,within,offset⟩ := ih _ hit
      refine ⟨a :: left,c,right,j,by rw [shape]; rfl,within,?_⟩
      change pos = ((inputOf a ++ left.flatMap inputOf).flatMap (rows sid)).length + j
      rw [List.flatMap_append,List.length_append]
      change pos - ((inputOf a).flatMap (rows sid)).length = (ledger sid left).length + j at offset
      change pos = ((inputOf a).flatMap (rows sid)).length + (ledger sid left).length + j
      omega

/-- In histories driven by these RPCs and cache operations the routing premise
    is discharged. Identify the last mode edit, even across failed or partial
    calls, inspection of other sessions, and out-of-order checkpoint puts. -/
theorem rpc_history_last_authority (sid : String) (v : Int) (h : Header) (plan : List Action)
    (row : Option ModeRecord) (n : Int) (m : String) :
    let inputs := plan.flatMap inputOf
    let final := (plan.flatMap (operations sid)).foldl (PolicyHistory.step v sid h) PolicyHistory.empty
    row ∈ [final.slot.memory,final.slot.file] →
    prepared mode none v row sid h (numbered 0 final.events) = .ok n (some m) →
    ∃ pre c tail, inputs.flatMap (rows sid) = pre ++ .rpc c (.sandbox m) :: tail ∧
      Authorized c sid m ∧ (∀ later ∈ tail, escalationModeEvent (observed later).tag = false) ∧
      ∃ left right j, plan = left ++ .call c :: right ∧
        (rows sid (.rpc c))[j]? = some (.rpc c (.sandbox m)) ∧
        pre.length = ((left.flatMap inputOf).flatMap (rows sid)).length + j := by
  dsimp only
  intro member value
  obtain ⟨pre,src,tail,shape,_,_,last,auth⟩ := recovered_source_at sid v h _ _ row n m
    (route_plan sid plan) member value
  cases src with
  | other e => exact False.elim (no_external sid plan e (by rw [shape]; simp))
  | rpc c edit =>
    obtain ⟨rfl,_,ok⟩ := auth
    have hit : (ledger sid plan)[pre.length]? = some (.rpc c (.sandbox m)) := by
      unfold ledger
      rw [shape,List.getElem?_append_right (Nat.le_refl _)]
      simp
    obtain ⟨left,writer,right,j,splitPlan,localRow,atPos⟩ := locate sid plan pre.length _ hit
    obtain ⟨⟨dest,payload⟩,_,tag⟩ := List.mem_filterMap.mp (List.mem_of_getElem? localRow)
    dsimp only at tag
    split at tag <;> cases tag
    exact ⟨pre,c,tail,shape,ok,last,left,right,j,splitPlan,localRow,atPos⟩

end HarnessSecurity.PresetHistory
