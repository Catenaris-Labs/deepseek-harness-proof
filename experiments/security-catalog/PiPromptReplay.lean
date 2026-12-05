import PiPromptRequest
import PiReplay

namespace HarnessSecurity.PiPromptReplay
open PiPromptFiles PiPromptRequest
open PiReplay (Msg Out State Model Normalizer)

def systemId : Msg → Option Nat
  | .system n => some n
  | _ => none

def emittedIds (rows : List Out) :=
  rows.filterMap (fun | .original m => systemId m | .synthetic _ => none)

private theorem ids_close (s : State) : emittedIds (PiReplay.close s) = s.held := by
  simp [PiReplay.close,emittedIds,List.filterMap_map,systemId]

private theorem original_cons (m : Msg) (xs : List Out) :
    emittedIds (.original m :: xs) = (systemId m).toList ++ emittedIds xs := by
  cases m <;> rfl

private theorem ids_run (s : State) (messages : List Msg)
    (valid : s.pending.isEmpty = true → s.held = []) :
    emittedIds (PiReplay.run s messages) = s.held ++ messages.filterMap systemId := by
  have app (a b : List Out) : emittedIds (a ++ b) = emittedIds a ++ emittedIds b := by
    simp [emittedIds]
  induction messages generalizing s with
  | nil => simp [PiReplay.run,ids_close]
  | cons m ms ih =>
    cases m with
    | assistant n src stop cs =>
      have closed : emittedIds (PiReplay.run (PiReplay.closed s) ms) = ms.filterMap systemId :=
        ih (PiReplay.closed s) (by simp [PiReplay.closed])
      have pending (cs : List PiReplay.Call) := ih {pending := cs} (by simp)
      cases h : Pure.replayDrop stop <;> cases cs <;>
        simp [PiReplay.run,h,app,ids_close,closed,pending,original_cons,
          List.filterMap_cons,systemId]
    | user n =>
      have closed : emittedIds (PiReplay.run (PiReplay.closed s) ms) = ms.filterMap systemId :=
        ih (PiReplay.closed s) (by simp [PiReplay.closed])
      simp [PiReplay.run,app,ids_close,closed,original_cons,List.filterMap_cons,systemId]
    | result n id name =>
      change emittedIds (PiReplay.run {s with seen := s.seen ++ [id]} ms) = s.held ++ ms.filterMap systemId
      exact ih _ valid
    | system n =>
      cases h : s.pending.isEmpty
      · have ok : (s.pending.isEmpty = true → s.held ++ [n] = []) := by simp [h]
        simp [PiReplay.run,h,ih {s with held := s.held ++ [n]} ok,systemId,List.append_assoc]
      · have empty := valid h
        change emittedIds (PiReplay.run s (.system n :: ms)) = s.held ++ n :: ms.filterMap systemId
        simp only [PiReplay.run,h,ite_true]
        change n :: emittedIds (PiReplay.run s ms) = _
        simp [ih _ valid,empty]

private theorem ids_normalize (target : Model) (adapt : Option Normalizer) (ids : PiReplay.IdMap)
    (messages : List Msg) :
    (PiReplay.normalize target adapt ids messages).filterMap systemId = messages.filterMap systemId := by
  induction messages generalizing ids with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | assistant n src stop cs =>
      cases h : Pure.replaySame src.provider src.api src.id target.provider target.api target.id <;>
        cases adapt <;> simp [PiReplay.normalize,h,List.filterMap_cons,systemId,ih]
    | _ => simp [PiReplay.normalize,List.filterMap_cons,systemId,ih]

/-- Every original system-message occurrence survives exactly once in input
    order (including repeated labels). Synthetic tool results contribute none. -/
theorem system_order_exact (target : Model) (adapt : Option Normalizer) (messages : List Msg) :
    emittedIds (PiReplay.replay target adapt messages) = messages.filterMap systemId := by
  rw [PiReplay.replay,PiReplay.extracted_scan_eq,ids_run _ _ (by simp)]
  simp [ids_normalize]

/-- Before provider message conversion only failed/aborted leading assistant
    turns can disappear. A successful assistant with empty content still
    occupies its index at the point where the provider chooses the renderer. -/
def leading : List Msg → Option Nat
  | [] => none
  | .system n :: _ => some n
  | .assistant _ _ stop _ :: tail => if Pure.replayDrop stop then leading tail else none
  | _ :: _ => none

def firstSystem (rows : List Out) := rows.head?.bind (fun
  | .original m => systemId m
  | .synthetic _ => none)

private theorem leading_scan (history : List Msg) :
    firstSystem (PiReplay.run {} history) = leading history := by
  induction history with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | assistant n src stop cs =>
      cases h : Pure.replayDrop stop
      · simp [PiReplay.run,h,leading,PiReplay.close,PiReplay.missing,firstSystem,systemId]
      · simpa [PiReplay.run,h,leading,PiReplay.close,PiReplay.missing,PiReplay.closed] using ih
    | _ => rfl

private theorem leading_normalize (target : Model) (adapt : Option Normalizer) (ids : PiReplay.IdMap)
    (messages : List Msg) : leading (PiReplay.normalize target adapt ids messages) = leading messages := by
  induction messages generalizing ids with
  | nil => rfl
  | cons m ms ih =>
    cases m with
    | assistant n src stop cs =>
      cases h : Pure.replaySame src.provider src.api src.id target.provider target.api target.id <;>
        cases adapt <;> simp [PiReplay.normalize,h,leading,ih]
    | _ => rfl

theorem leading_system_exact (target : Model) (adapt : Option Normalizer) (history : List Msg) :
    firstSystem (PiReplay.replay target adapt history) = leading history := by
  rw [PiReplay.replay,PiReplay.extracted_scan_eq,leading_scan,leading_normalize]

abbrev Payload := String × Patch
abbrev Payloads := Nat → Payload

def view (data : Payloads) : Msg → PiPromptRequest.Entry
  | .system n => .systemMsg (data n).1 (data n).2
  | _ => .user

/-- Reserve zero for the current update. Old system occurrences are shifted
    with their payloads; other occurrence IDs, including normalizer inputs,
    stay unchanged. -/
def reserve : Msg → Msg
  | .system n => .system (n + 1)
  | other => other

def withUpdate (history : List Msg) (data : Payloads) (now : Fields) : List Msg × Payloads :=
  let changes := diff (current (history.map (view data))) now
  (history.map reserve ++ (if changes.isEmpty then [] else [.system 0]),
   fun | 0 => ("", changes) | n+1 => data n)

def outputView (data : Payloads) : Out → PiPromptRequest.Entry
  | .original m => view data m
  | .synthetic _ => .user

def ordered (target : Model) (adapt : Option Normalizer) (history : List Msg) (data : Payloads) :=
  (PiReplay.replay target adapt history).map (outputView data)

def rendered (data : Payloads) (first : Bool) (id : Nat) : List String :=
  let (text, patch) := data id
  let value := if first then full text (patch.filterMap Prod.snd) else updateText text patch
  if value.isEmpty then [] else [value]

def renderIds (data : Payloads) (first : Bool) : List Nat → List String
  | [] => []
  | n :: ns => rendered data first n ++ renderIds data false ns

private theorem afterFirst (data : Payloads) (rows : List Out) :
    middle false (rows.map (outputView data)) = renderIds data false (emittedIds rows) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    cases row with
    | synthetic _ => exact ih
    | original m =>
      cases m with
      | system n => exact congrArg (rendered data false n ++ ·) ih
      | _ => exact ih

private theorem firstOrUpdate (data : Payloads) (rows : List Out) :
    middle true (rows.map (outputView data)) =
      renderIds data (firstSystem rows).isSome (emittedIds rows) := by
  cases rows with
  | nil => rfl
  | cons row rest =>
    cases row with
    | synthetic _ => exact afterFirst data rest
    | original m =>
      cases m with
      | system n => exact congrArg (rendered data true n ++ ·) (afterFirst data rest)
      | _ => exact afterFirst data rest

/-- A direct specification on the input history for the midstream adapter.
    ID rewrites, synthesized missing results and held messages all disappear
    from this expression, without assuming the original messages stayed put. -/
theorem pro_render_exact (target : Model) (adapt : Option Normalizer) (history : List Msg) (data : Payloads) :
    middle true (ordered target adapt history data) =
      renderIds data (leading history).isSome (history.filterMap systemId) := by
  rw [ordered, firstOrUpdate, leading_system_exact, system_order_exact]

/-- Mid-conversation formatting uses the index in the transformed array,
    before the adapter drops any assistant with no representable content. -/
def request (target : Model) (adapt : Option Normalizer) (history : List Msg) (data : Payloads)
    (trusted : Bool) (project globalFiles : PairView) (ctx : Context) :=
  let (messages, fields) := withUpdate history data (desired trusted project globalFiles ctx)
  if Pure.promptMidstream target.id then middle true (ordered target adapt messages fields)
  else instructions target.id (messages.map (view fields))

/-- Replace tool call lists and genuine result identities independently at
    each source occurrence, keeping the message roles and stop reasons. -/
def retool (calls : Nat → List PiReplay.Call → List PiReplay.Call)
    (result : Nat → String → String → String × String) : Msg → Msg
  | .assistant n src stop cs => .assistant n src stop (calls n cs)
  | .result n id name => .result n (result n id name).1 (result n id name).2
  | other => other

private theorem leading_retool (calls result) (ms : List Msg) :
    leading (ms.map (retool calls result)) = leading ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => cases m <;> simp [retool,leading,ih]

/-- Tool evidence may change how many synthetic results are added, or when a
    system message is flushed. It cannot change a system instruction or its
    rendering mode when the source roles, stop reasons and prompt inputs agree. -/
theorem tool_evidence_independent (target : Model) (adapt : Option Normalizer) (history : List Msg)
    (calls result) (data : Payloads) (trusted : Bool) (project globalFiles : PairView) (ctx : Context) :
    request target adapt (history.map (retool calls result)) data trusted project globalFiles ctx =
    request target adapt history data trusted project globalFiles ctx := by
  let edit := retool calls result
  have keep (fields : Payloads) : view fields ∘ edit = view fields := by
    funext m; cases m <;> rfl
  have ids : systemId ∘ edit = systemId := by funext m; cases m <;> rfl
  have commute : reserve ∘ edit = edit ∘ reserve := by funext m; cases m <;> rfl
  let now := desired trusted project globalFiles ctx
  let pair := withUpdate history data now
  have liftPair : withUpdate (history.map edit) data now = (pair.1.map edit, pair.2) := by
    simp only [withUpdate,pair,List.map_map,keep,commute,List.map_append]
    split <;> rfl
  unfold request
  rw [liftPair]
  change (if Pure.promptMidstream target.id then middle true (ordered target adapt (pair.1.map edit) pair.2)
    else instructions target.id ((pair.1.map edit).map (view pair.2))) =
    (if Pure.promptMidstream target.id then middle true (ordered target adapt pair.1 pair.2)
    else instructions target.id (pair.1.map (view pair.2)))
  simp only [pro_render_exact, List.filterMap_map, ids, List.map_map, keep, leading_retool, edit]

theorem denied_tool_history_request (target : Model) (adapt : Option Normalizer) (history : List Msg)
    (data : Payloads) (a b globalFiles : PairView) (ctx : Context) :
    request target adapt history data false a globalFiles ctx =
    request target adapt history data false b globalFiles ctx := by
  simp only [request, denied_desired a b globalFiles ctx]

theorem cached_change_requires_grant (events : List PiTrustCache.Event) (cwd : String)
    (r : PiTrustCache.Receipt) (hit : (PiTrustCache.run {} events).cache cwd = some r)
    (target : Model) (adapt : Option Normalizer) (history : List Msg) (data : Payloads)
    (a b g : PairView) (ctx : Context)
    (changed : request target adapt history data (PiTrustCache.verdict r.sample) a g ctx ≠
      request target adapt history data (PiTrustCache.verdict r.sample) b g ctx) :
    r.cwd = cwd ∧ PiTrustCache.origin events r ∧
      (r.sample.stored = some true ∨ (r.sample.stored = none ∧
        (r.sample.protectedNow = false ∨ PiTrustCache.consent r.sample))) := by
  obtain ⟨same,origin⟩ := PiTrustCache.cached_origin events cwd r hit
  cases h : PiTrustCache.verdict r.sample with
  | false => exact False.elim (changed (by rw [h]; exact denied_tool_history_request ..))
  | true => exact ⟨same,origin,(PiTrustCache.allows_iff _).mp h⟩

end HarnessSecurity.PiPromptReplay
