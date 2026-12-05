import PiNestedReceipt
import PiResultData
import Std.Data.TreeMap.Raw.WF
import Std.Data.TreeMap.Raw.Lemmas

namespace HarnessSecurity.PiResultPublication
open Lean PiNestedAudit PiNestedReceipt

structure Outcome where
  id : String
  name : String
  content : Json
  details : Option Json := none
  usage : Option Json := none
  failed : Bool := false
  duration : Option Nat := none
  stamp : Nat

def stock (o : Outcome) : Json :=
  PiResultData.result o.id o.name o.content o.details o.usage o.failed o.duration o.stamp

structure Address where
  id : String
  parent : Option String
  stamp : String
  token : Nat

structure Delivery where
  runner : Runner
  message : Json
  file : PiSessionAudit.State
  /-- Regular message rows for this occurrence written during delivery.
  The token is fresh for the occurrence, including across the first flush. -/
  rows : List Json := []

def field (j : Json) (key : String) : String :=
  ((j.getObjVal? key).toOption.bind (fun v => v.getStr?.toOption)).getD ""

def amended (codec : List Nat → Json) (base : Json) (calls : Option Summary) (usage : Option Json) :=
  let withCalls := enrich codec base calls
  match usage with
  | none => withCalls
  | some total => withCalls.setObjVal! "usage" total

/-- The optional usage argument denotes the result of the handler's separate
usage assignment, when it runs. Runner activity between the awaited events can
finish or rebind any recorder. Listener edits to the message are outside this trace. -/
def deliver (a : Address) (codec : List Nat → Json) (usage : Option Json)
    (between : Runner → Runner) (s : Delivery) (kind : String) : Delivery :=
  let role := field s.message "role"
  let result := event s.runner kind role (field s.message PiResultData.lookupField)
  let notified := Pure.nestedTake kind role
  let payload := if notified then amended codec s.message result.2 usage else s.message
  let file := PiSessionAudit.step s.file ⟨kind,role,a.token⟩
  let delta := PiSessionAudit.written (file.requests.drop s.file.requests.length)
  let current := delta.filter (fun row => row.token == a.token)
  let rows := PiSessionAudit.messageRows (fun _ => ⟨a.id,a.parent,a.stamp,payload⟩) current
  {runner := if notified then between result.1 else result.1, message := payload, file, rows := s.rows ++ rows}

def publish (n : Nat) (s : Runner) (file : PiSessionAudit.State) (o : Outcome) (a : Address)
    (codec : List Nat → Json) (usage : Option Json) (between : Runner → Runner) : Delivery :=
  (PiResultData.schedule.take n).foldl (deliver a codec usage between) ⟨s,stock o,file,[]⟩

private theorem role_key (o : Outcome) :
    field (stock o) "role" = "toolResult" ∧ field (stock o) PiResultData.lookupField = o.id ∧
    ((stock o).getObjVal? "nestedCalls").toOption = none := by
  obtain ⟨id,name,content,details,usage,failed,duration,stamp⟩ := o
  cases details <;> cases usage <;> cases duration <;> exact ⟨rfl,rfl,rfl⟩

private def ObjectWF (j : Json) := ∃ m, j = .obj m ∧ m.WF

private theorem stock_wf (o : Outcome) : ObjectWF (stock o) :=
  ⟨_,rfl,Std.TreeMap.Raw.WF.ofList⟩

private theorem updated_wf (j v : Json) (k : String) (h : ObjectWF j) : ObjectWF (j.setObjVal! k v) := by
  obtain ⟨m,rfl,wf⟩ := h
  exact ⟨_,rfl,wf.insert⟩

private theorem lookup_obj (m : Std.TreeMap.Raw String Json compare) (k : String) :
    ((Json.obj m).getObjVal? k).toOption = m[k]? := by
  change (match m.get? k with | some v => Except.ok v | none => Except.error _).toOption = m.get? k
  cases m.get? k <;> rfl

private theorem lookup_put (j v : Json) (k q : String) (h : ObjectWF j) :
    ((j.setObjVal! k v).getObjVal? q).toOption =
    if compare k q = .eq then some v else (j.getObjVal? q).toOption := by
  obtain ⟨m,rfl,wf⟩ := h
  change ((Json.obj (m.insert k v)).getObjVal? q).toOption = _
  rw [lookup_obj,lookup_obj,Std.TreeMap.Raw.getElem?_insert wf]

private theorem amended_lookup (o : Outcome) (codec : List Nat → Json) (calls : Option Summary)
    (usage : Option Json) (key : String) (other : compare "usage" key ≠ .eq) :
    ((amended codec (stock o) calls usage).getObjVal? key).toOption =
      if compare "nestedCalls" key = .eq then
        (calls.map (encoded codec)).orElse (fun _ => ((stock o).getObjVal? key).toOption)
      else ((stock o).getObjVal? key).toOption := by
  have wf := stock_wf o
  cases calls <;> cases usage <;> simp [amended,enrich,lookup_put,updated_wf,wf,other]

private theorem amended_role (o : Outcome) (codec : List Nat → Json) (calls : Option Summary)
    (usage : Option Json) : field (amended codec (stock o) calls usage) "role" = "toolResult" := by
  unfold field
  rw [amended_lookup o codec calls usage "role" (by decide)]
  exact (role_key o).1

private theorem amended_calls (o : Outcome) (codec : List Nat → Json) (calls : Option Summary)
    (usage : Option Json) : ((amended codec (stock o) calls usage).getObjVal? "nestedCalls").toOption =
      calls.map (encoded codec) := by
  rw [amended_lookup o codec calls usage "nestedCalls" (by decide), (role_key o).2.2]
  cases calls <;> rfl

/-- After the first awaited delivery the snapshot has been taken; the file
request trace is still exactly the pre-delivery trace. -/
theorem start_cut (s : Runner) (file : PiSessionAudit.State) (o : Outcome) (a : Address)
    (codec : List Nat → Json) (usage : Option Json) (between : Runner → Runner) :
    publish 1 s file o a codec usage between =
      ⟨between (takeRecord s o.id).1, amended codec (stock o) (takeRecord s o.id).2 usage, file, []⟩ := by
  simp [publish,PiResultData.schedule,deliver,(role_key o).1,(role_key o).2.1,event,
    Pure.nestedTake,PiSessionAudit.step,PiSessionAudit.entry,Pure.sessionEndEvent,
    PiSessionAudit.written,PiSessionAudit.messageRows]

/-- Both awaited callbacks returned on a previously flushed ordinary session.
The writer uses the same result object enriched at start. Its payload is
derived from the stock constructor, not supplied as a file-row hypothesis. -/
theorem result_row (s : Runner) (file : PiSessionAudit.State) (flushed : file.flushed = true)
    (o : Outcome) (a : Address) (codec : List Nat → Json) (usage : Option Json) (between : Runner → Runner) :
    let final := publish 2 s file o a codec usage between
    let payload := amended codec (stock o) (takeRecord s o.id).2 usage
    final.rows = [PiFilePlan.messageEntry a.id a.parent a.stamp payload] ∧
    final.file.requests = file.requests ++ [.append ⟨"message","toolResult",a.token⟩] ∧
    final.runner = between (takeRecord s o.id).1 := by
  have stages : publish 2 s file o a codec usage between =
      deliver a codec usage between (publish 1 s file o a codec usage between) "message_end" := rfl
  rw [stages,start_cut]
  have write := PiSessionAudit.subsequent_write file ⟨"message","toolResult",a.token⟩ flushed
  simp [deliver,amended_role,event,Pure.nestedTake,PiSessionAudit.step,PiSessionAudit.entry,
    Pure.sessionEndEvent,Pure.sessionCustomRole,Pure.sessionMessageRole,write,
    PiSessionAudit.written,PiSessionAudit.messageRows]

/-- Inspect the nestedCalls field of the concrete on-file message. Even when
the public id was reused or other calls finished in between, every present
field comes from the recorder selected at the start of this publication. -/
theorem recorded_origin (s : Runner) (file : PiSessionAudit.State) (flushed : file.flushed = true)
    (o : Outcome) (a : Address) (codec : List Nat → Json) (usage : Option Json) (between : Runner → Runner)
    (j : Json) :
    ((publish 2 s file o a codec usage between).rows.head?.bind fun row =>
      (row.getObjVal? "message").toOption.bind fun msg => (msg.getObjVal? "nestedCalls").toOption) = some j ↔
    ∃ scope v, s.scopes o.id = some scope ∧ snapshot (history (s.events scope.recorder)) = some v ∧
      encoded codec v = j ∧ (v.complete = true ↔ Fits (starts (s.events scope.recorder)) ∧
        ∀ i < (starts (s.events scope.recorder)).length, (latest i (s.events scope.recorder)).isSome = true) := by
  rw [(result_row s file flushed o a codec usage between).1]
  change ((amended codec (stock o) (takeRecord s o.id).2 usage).getObjVal? "nestedCalls").toOption = some j ↔ _
  rw [amended_calls]
  cases found : s.scopes o.id with
  | none => simp [takeRecord,found]
  | some scope =>
    cases got : snapshot (history (s.events scope.recorder)) with
    | none => simp [takeRecord,found,got]
    | some v => simp [takeRecord,found,got,complete_means_finished _ _ got]

end HarnessSecurity.PiResultPublication
