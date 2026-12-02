import Presets
import Lean.Data.Json

namespace HarnessSecurity.Fork
open Lean HarnessSecurity.Remote

def val (j : Json) (k : String) := (j.getObjVal? k).toOption.getD .null
def txt (j : Json) (k : String) := ((val j k).getStr?).toOption.getD ""
def nat (j : Json) (k : String) := ((val j k).getNat?).toOption.getD 0
def data (e : Json) := val e "data"
def kind (e : Json) := txt e "type"
def seq (e : Json) := nat e "seq"
def op (e : Json) := txt e "surfaceOp"
def arr (j : Json) := (j.getArr?.toOption.getD #[]).toList
def obj := Json.mkObj

def latestBoundary (events : List Json) : Option Nat := do
  let last ← events.reverse.find? (fun e => kind e == "turn/end")
  let suffix := (events.drop (seq last + 1)).takeWhile (fun e => !Pure.forkStopsTail (kind e) (op e))
  return suffix.foldl (fun _ e => seq e) (seq last)

structure Call where
  id : String
  turn : Nat
  step : Nat
  started : Option Nat

structure Tail where
  turn : Option Nat := none
  step : Option Nat := none
  calls : List Call := []

private def register (c : Call) : List Call → List Call
  | [] => [c]
  | h::t => if h.id = c.id then c::t else h::register c t

def observe (s : Tail) (e : Json) : Tail := Id.run do
  let d := data e
  let turn := nat d "turn"
  let step := nat d "step"
  match kind e with
  | "turn/start" => return ⟨some turn,none,[]⟩
  | "turn/end" => return {}
  | "step/start" => return {s with step := some step}
  | "step/end" => return {s with step := none,calls := []}
  | "assistant/message" =>
    let blocks := arr (val (val d "message") "content")
    return {s with calls := blocks.foldl (fun cs b =>
      if kind b = "tool-call" then register ⟨txt b "id",turn,step,none⟩ cs else cs) s.calls}
  | "tool/call" =>
    return {s with calls := s.calls.map (fun c =>
      if c.id = txt d "callId" then {c with started := some (seq e)} else c)}
  | "tool/result" =>
    let id := txt (val (val d "message") "source") "callId"
    return {s with calls := s.calls.filter fun c =>
      !(Pure.forkEndsCall (op e) (c.id == id) c.turn c.step turn step)}
  | _ => return s

private def carries (prior : List Json) (c : Call) : Prop :=
  ∀ n, c.started = some n → ∃ e ∈ prior, kind e = "tool/call" ∧ txt (data e) "callId" = c.id ∧ seq e = n

private theorem register_preserves (valid : Call → Prop) (r : Call) (cs : List Call)
    (newOk : valid r) (old : ∀ c ∈ cs, valid c) : ∀ c ∈ register r cs, valid c := by
  induction cs with
  | nil => simpa [register] using newOk
  | cons x xs ih =>
    by_cases eq : x.id = r.id
    · simp only [register,ite_eq_left eq,List.mem_cons]
      intro c mem
      rcases mem with rfl|m
      · exact newOk
      · exact old c (List.mem_cons_of_mem _ m)
    · simp only [register,ite_eq_right eq,List.mem_cons]
      intro c mem
      rcases mem with rfl|m
      · exact old c (by simp)
      · exact ih (fun y hy => old y (List.mem_cons_of_mem _ hy)) c m

private theorem assistant_preserves (prior : List Json) (turn step : Nat) (blocks : List Json) (cs : List Call)
    (ok : ∀ c ∈ cs, carries prior c) : ∀ c ∈ blocks.foldl (fun acc b =>
      if kind b = "tool-call" then register ⟨txt b "id",turn,step,none⟩ acc else acc) cs, carries prior c := by
  induction blocks generalizing cs with
  | nil => exact ok
  | cons b bs ih =>
    apply ih
    by_cases h : kind b = "tool-call"
    · simp only [ite_eq_left h]
      apply register_preserves _ _ _ _ ok
      simp [carries]
    · simpa only [ite_eq_right h] using ok

private theorem step_evidence (s : Tail) (prior : List Json) (e : Json)
    (ok : ∀ c ∈ s.calls, carries prior c) : ∀ c ∈ (observe s e).calls, carries (prior ++ [e]) c := by
  have old : ∀ c ∈ s.calls, carries (prior ++ [e]) c := by
    intro c hc n hn
    obtain ⟨r,hr,tag,id,i⟩ := ok c hc n hn
    exact ⟨r,List.mem_append_left _ hr,tag,id,i⟩
  unfold observe
  dsimp only [Id.run]
  generalize htag : kind e = k
  split
  · exact fun c hc => False.elim (List.not_mem_nil hc)
  · exact fun c hc => False.elim (List.not_mem_nil hc)
  · exact old
  · exact fun c hc => False.elim (List.not_mem_nil hc)
  · exact assistant_preserves _ _ _ _ _ old
  · intro c member n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp member
    by_cases eq : x.id = txt (data e) "callId"
    · simp [eq] at hn ⊢
      exact Or.inr (by tauto)
    · simpa [eq] using old x hx n (by simpa [eq] using hn)
  · intro c hc
    exact old c (List.mem_of_mem_filter hc)
  · exact old

theorem recovered_start_has_log_evidence (events : List Json) (c : Call) (n : Nat)
    (pending : c ∈ (events.foldl observe {}).calls) (started : c.started = some n) :
    ∃ e ∈ events, kind e = "tool/call" ∧ txt (data e) "callId" = c.id ∧ seq e = n := by
  have inv : ∀ x ∈ (events.foldl observe {}).calls, carries events x := by
    clear pending started
    induction events using List.reverseRecOn with
    | nil => simp
    | append_singleton xs e ih =>
      simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using step_evidence _ xs e ih
  exact inv c pending n started

def row (tag : String) (n : Nat) (time payload : Json) (more : List (String × Json) := []) :=
  obj ([("type",toJson tag),("seq",toJson n),("time",time),("data",payload)] ++ more)

def recoveryResult (interrupted : Bool) (c : Call) (n : Nat) (time : Json) :=
  let started := c.started.isSome
  let cause := if interrupted then "interrupted" else "forked"
  let message := if interrupted then (if started then Pure.resumeStartedText else Pure.resumeNotStartedText)
    else (if started then Pure.forkStartedText else Pure.forkNotStartedText)
  let msg := obj [("id",toJson (cause ++ "-tool-result-" ++ c.id ++ "-" ++ toString n)),("role","tool"),
    ("toolCallId",c.id),("isError",true),("source",obj [("kind","tool"),("callId",c.id)]),
    ("content",toJson [obj [("type","text"),("text",toJson message)]])]
  let error := obj [("name",toJson (if started then "ToolOutcomeUnknownError" else "ToolNotStartedError")),
    ("code",toJson (Pure.dshRepairCode started))]
  row "tool/result" n time (obj [("turn",toJson c.turn),("step",toJson c.step),("message",msg),("error",error)])
    ([("surfaceOp",Json.str "append")] ++ (c.started.toList.map fun i => ("sourceEventSeqs",toJson [i])))

def closers (events : List Json) (lastSeq : Nat) (time : Json) : List Json :=
  let s := events.foldl observe {}
  match s.turn with
  | none => []
  | some turn =>
    let results := s.calls.zipIdx.map (fun (c,i) => recoveryResult false c (lastSeq+1+i) time)
    let next := lastSeq + 1 + results.length
    let step := s.step.toList.map fun k => row "step/end" next time (obj [("turn",toJson turn),("step",toJson k)])
    results ++ step ++ [row "turn/end" (next + step.length) time (obj [("turn",toJson turn),("reason",obj [("kind","forked")])])]

def seed (events : List Json) (cut : Nat) (atCut : Json) :=
  let marker := row "session/end-seed" (cut+1) (val atCut "time") (obj [("inherited",true)])
  let base := events.take (cut+1) ++ [marker]
  base ++ closers base (cut+1) (val atCut "time")

theorem exact_inherited_prefix (events : List Json) (cut : Nat) (atCut : Json)
    (existsCut : events[cut]? = some atCut) :
    (seed events cut atCut).take (cut+1) = events.take (cut+1) := by
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp existsCut
  unfold seed
  rw [List.append_assoc]
  rw [List.take_append_of_le_length (by simp [List.length_take]; omega)]
  simp

structure Source where
  events : List Json
  persisted : Option Nat
  cwd : Option String
  preset : Option String

structure Creation where
  parentId : String
  inherited : Nat
  sharedEnd : Nat
  seed : List Json
  cwd : Option String
  preset : Option String

def prepare (sid : String) (atSeq : Option Nat) (source : Source) : Option Creation := do
  let cut ← atSeq.orElse (fun _ => latestBoundary source.events)
  let e ← source.events[cut]?
  if seq e ≠ cut then none else
    pure ⟨sid,cut+1,min (cut+1) (source.persisted.getD (cut+1)),seed source.events cut e,source.cwd,source.preset⟩

def remote (owner livePolicy : Bool) (sid : String) (atSeq : Option Nat) (before after : IdGroups)
    (snap : Snapshot) (preflight : Bool) (observeSource : String → Option Source) : Option Creation :=
  if gate owner "session/fork" (Presets.resources sid before after) livePolicy snap && preflight then do
    let s ← observeSource sid
    prepare sid atSeq s
  else none

theorem fork_source_authorized (owner available pass : Bool) (sid : String) (cut : Option Nat)
    (before after : IdGroups) (snap : Snapshot) (read : String → Option Source) (created : Creation)
    (ok : remote owner available sid cut before after snap pass read = some created) :
    (owner = true ∨ (available = true ∧ ∃ i, permittedAt snap "session/fork" i (session sid))) ∧
    pass = true ∧ ∃ source, read sid = some source ∧ prepare sid cut source = some created := by
  unfold remote at ok
  split at ok <;> rename_i h
  · obtain ⟨allow,pre⟩ := Bool.and_eq_true_iff.mp h
    refine ⟨?_,pre,?_⟩
    · cases owner with
      | true => exact Or.inl rfl
      | false => exact Or.inr (Presets.ordinary_gate_covers_session _ (by decide) _ _ _ _ _ allow)
    · cases hread : read sid <;> simp_all
  · simp at ok

theorem creation_uses_source_prefix (sid : String) (atSeq : Option Nat) (s : Source) (c : Creation)
    (ok : prepare sid atSeq s = some c) :
    ∃ cut e, atSeq.orElse (fun _ => latestBoundary s.events) = some cut ∧
      s.events[cut]? = some e ∧ seq e = cut ∧ c.parentId = sid ∧ c.inherited = cut+1 ∧
      c.sharedEnd = min c.inherited (s.persisted.getD c.inherited) ∧
      c.seed.take c.inherited = s.events.take (cut+1) ∧ c.cwd = s.cwd ∧ c.preset = s.preset := by
  unfold prepare at ok
  cases h : atSeq.orElse (fun _ => latestBoundary s.events) with
  | none => rw [h] at ok; simp at ok
  | some cut =>
    rw [h] at ok
    cases elem : s.events[cut]? with
    | none => simp [elem] at ok
    | some e =>
      by_cases eq : seq e = cut
      · simp [elem,eq] at ok
        subst c
        exact ⟨cut,e,rfl,elem,eq,rfl,rfl,rfl,exact_inherited_prefix _ _ _ elem,rfl,rfl⟩
      · simp [elem,eq] at ok

theorem other_sessions_private (owner available pass : Bool) (sid : String) (cut : Option Nat)
    (before after : IdGroups) (snap : Snapshot) (left right : String → Option Source)
    (observed : left sid = right sid) :
    remote owner available sid cut before after snap pass left =
      remote owner available sid cut before after snap pass right := by simp [remote,observed]

theorem explicit_cut_private (s t : Source) (sid : String) (cut : Nat)
    (item : s.events[cut]? = t.events[cut]?)
    (prefixEq : s.events.take (cut+1) = t.events.take (cut+1))
    (disk : s.persisted = t.persisted) (cwd : s.cwd = t.cwd) (preset : s.preset = t.preset) :
    prepare sid (some cut) s = prepare sid (some cut) t := by
  simp [prepare,seed,item,prefixEq,disk,cwd,preset]

end HarnessSecurity.Fork
