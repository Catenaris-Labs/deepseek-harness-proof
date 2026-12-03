import ColdRestore
import «RecoveryKeyProgram.types»

namespace HarnessSecurity.RecoveryKeys
open Lean Fork

/-- Entries for one public ID in the multi-call recovery table. -/
def select (key : String) (calls : List Call) := calls.filter (fun c => c.id == key)

/-- Replay only the fields the persisted-log reader consults for this ID. -/
def advance (key : String) (old : Option Call) (e : Json) : Option Call :=
  let d := data e
  let t := nat d "turn"
  let n := nat d "step"
  match kind e with
  | "turn/start" | "turn/end" | "step/end" => none
  | "assistant/message" =>
    if (arr (val (val d "message") "content")).any (fun b => Pure.rkToolBlock (kind b) && txt b "id" == key)
    then some ⟨key,t,n,none⟩ else old
  | "tool/call" =>
    if txt d "callId" = key then old.map (fun c => {c with started := some (seq e)}) else old
  | "tool/result" =>
    old.filter (fun c => !Pure.forkEndsCall (op e) (key == txt (val (val d "message") "source") "callId")
      c.turn c.step t n)
  | _ => old

private theorem register_select (key : String) (c : Call) (cs : List Call) :
    select key (register c cs) = if c.id = key then register c (select key cs) else select key cs := by
  induction cs with
  | nil => by_cases h : c.id = key <;> simp [register,select,h]
  | cons x xs ih =>
    by_cases hx : x.id = key <;> by_cases hc : c.id = key <;> by_cases eq : x.id = c.id <;>
      simp_all [register,select]

private def addBlock (t n : Nat) (cs : List Call) (b : Json) :=
  if kind b = "tool-call" then register ⟨txt b "id",t,n,none⟩ cs else cs

private theorem blocks_select (key : String) (t n : Nat) (blocks : List Json) (cs : List Call)
    (old : Option Call) (h : select key cs = old.toList) (canonical : ∀ c ∈ old, c.id = key) :
    select key (blocks.foldl (addBlock t n) cs) =
      (if blocks.any (fun b => kind b == "tool-call" && txt b "id" == key)
       then some (⟨key,t,n,none⟩ : Call) else old).toList := by
  induction blocks generalizing cs old with
  | nil => simpa using h
  | cons b bs ih =>
    simp only [List.foldl_cons,List.any_cons]
    by_cases tool : kind b = "tool-call"
    · by_cases id : txt b "id" = key
      · let fresh : Call := ⟨key,t,n,none⟩
        have one : select key (addBlock t n cs b) = (some fresh).toList := by
          simp only [addBlock,tool,ite_true,register_select,id,h]
          cases old with
          | none => rfl
          | some c =>
            have eq := canonical c (by simp)
            simp [register,eq,fresh]
        simpa [tool,id,fresh] using ih _ (some fresh) one (by simp [fresh])
      · simpa [tool,id] using ih (addBlock t n cs b) old
          (by simpa [addBlock,tool,register_select,id] using h) canonical
    · simpa [tool,addBlock] using ih cs old h canonical

private theorem mark_select (cs : List Call) (key id : String) (n : Nat) :
    select key (cs.map (fun c => if c.id = id then {c with started := some n} else c)) =
      if id = key then (select key cs).map (fun c => {c with started := some n}) else select key cs := by
  induction cs with
  | nil => simp [select]
  | cons c cs ih =>
    by_cases h : c.id = id <;> by_cases hk : id = key <;> by_cases ck : c.id = key <;>
      simp_all [select]

private theorem close_select (cs : List Call) (key id op : String) (t n : Nat) :
    select key (cs.filter (fun c => !Pure.forkEndsCall op (c.id == id) c.turn c.step t n)) =
      (select key cs).filter (fun c => !Pure.forkEndsCall op (key == id) c.turn c.step t n) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c.id = key <;>
      by_cases endCall : Pure.forkEndsCall op (c.id == id) c.turn c.step t n <;>
      simp_all [select]

private theorem canonical {key : String} {cs : List Call} {old : Option Call}
    (h : select key cs = old.toList) : ∀ c ∈ old, c.id = key := by
  intro c hc
  have member : c ∈ select key cs := by simpa [h] using hc
  exact beq_iff_eq.mp (List.mem_filter.mp member).2

private theorem step_select (key : String) (s : Tail) (old : Option Call) (e : Json)
    (h : select key s.calls = old.toList) :
    select key (observe s e).calls = (advance key old e).toList := by
  unfold observe advance
  dsimp only [Id.run]
  generalize ht : kind e = tag
  split
  · rfl
  · rfl
  · exact h
  · rfl
  · exact blocks_select _ _ _ _ _ _ h (canonical h)
  · change select key (s.calls.map _) = (if txt (data e) "callId" = key then old.map _ else old).toList
    rw [mark_select,h]
    split <;> cases old <;> rfl
  · change select key (s.calls.filter _) = (old.filter _).toList
    rw [close_select,h]
    cases old with
    | none => rfl
    | some c => simp [Option.filter,List.filter_cons]; split <;> simp_all
  · split <;> simp_all
    exact h

theorem single_id_replay (key : String) (events : List Json) :
    select key (events.foldl observe {}).calls = (events.foldl (advance key) none).toList := by
  induction events using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using (step_select key _ _ e ih)

theorem one_pending_per_id (key : String) (events : List Json) :
    (select key (events.foldl observe {}).calls).length ≤ 1 := by
  rw [single_id_replay]
  cases events.foldl (advance key) none <;> simp

/-- The first rows of a successful interrupted-turn repair are the tool results,
    numbered from the last observed seq and in pending-table iteration order. -/
theorem repair_tool_prefix (events output : List Json) (turn : Nat) (last : Json)
    (opened : (events.foldl observe {}).turn = some turn) (ending : events.getLast? = some last)
    (done : ColdRestore.repair events = some output) :
    let calls := (events.foldl observe {}).calls
    output.take calls.length =
      calls.zipIdx.map (fun (c,i) => recoveryResult true c (seq last + 1 + i) (val last "time")) := by
  cases inbox : events.foldlM ColdRestore.inboxEvent {} with
  | none => simp [ColdRestore.repair,opened,ending,inbox] at done
  | some state =>
    simp [ColdRestore.repair,opened,ending,inbox,-List.append_assoc] at done
    subst output
    dsimp only
    rw [List.append_assoc,List.append_assoc]
    apply List.take_left' (by simp)

def reference (c : Call) : Json :=
  match c.started with
  | none => .null
  | some n => toJson [n]

def wire (e : Json) := (txt (val (data e) "message") "toolCallId", val e "sourceEventSeqs")

theorem result_reference (cause : Bool) (c : Call) (n : Nat) (time : Json) :
    wire (recoveryResult cause c n time) = (c.id,reference c) := by
  cases cause <;> cases c with
  | mk id t s started => cases started <;> rfl

private theorem projected_results (calls : List Call) (base : Nat) (time : Json) :
    (calls.zipIdx.map (fun (c,i) => recoveryResult true c (base+i) time)).map wire =
    calls.map (fun c => (c.id,reference c)) := by
  calc
    _ = calls.zipIdx.map (fun p => (p.1.id,reference p.1)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p _
      exact result_reference _ _ _ _
    _ = (calls.zipIdx.map Prod.fst).map (fun c => (c.id,reference c)) := by rw [List.map_map]; rfl
    _ = _ := by rw [List.zipIdx_map_fst]

private theorem project_select (calls : List Call) (key : String) :
    ((calls.map (fun c => (c.id,reference c))).filter (fun pair => pair.1 == key)) =
      (select key calls).map (fun c => (c.id,reference c)) := by
  induction calls with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c.id = key <;> simp_all [select]

/-- Exact wire multiplicity and actual sourceEventSeqs for one ID among the
    synthetic tool results of a successfully repaired open turn. -/
theorem repair_references_per_id (events output : List Json) (turn : Nat) (last : Json) (key : String)
    (opened : (events.foldl observe {}).turn = some turn) (ending : events.getLast? = some last)
    (done : ColdRestore.repair events = some output) :
    (((output.take (events.foldl observe {}).calls.length).map wire).filter (fun pair => pair.1 == key)) =
      (events.foldl (advance key) none).toList.map (fun c => (c.id,reference c)) := by
  rw [repair_tool_prefix events output turn last opened ending done,projected_results,project_select,single_id_replay]

theorem result_uses_scope_and_id (key : String) (old : Option Call) (a b : Json)
    (ta : kind a = "tool/result") (tb : kind b = "tool/result") (sameOp : op a = op b)
    (sameId : txt (val (val (data a) "message") "source") "callId" =
              txt (val (val (data b) "message") "source") "callId")
    (turn : nat (data a) "turn" = nat (data b) "turn")
    (step : nat (data a) "step" = nat (data b) "step") :
    advance key old a = advance key old b := by
  simp [advance,ta,tb,sameOp,sameId,turn,step]

end HarnessSecurity.RecoveryKeys
