import Unit36.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean Unit31 Unit34 Unit35

open Model (LoggedCall LoggedResult)

namespace Unit36

/-- A durable start survives the crash even when it is absent from a browser page. -/
theorem repair_pending_start (a b x y : LoggedCall) (r : LoggedResult) (next : Nat)
    (distinct : key a ≠ key b) (first : key x = key a) (second : key y = key b)
    (settled : resultKey r = key a) :
    repair [x,y] [r] next [a,b] = [.appendResult (missing next b (some y))] := by
  simp [repair, first, second, settled, distinct]

theorem declaration_only_unknown (b y : LoggedCall) (next : Nat) (earlier : b.seq < next) :
    project [b] (missing next b (some y)) =
      ⟨⟨⟨b.turn, b.id, "error", ["unknown"]⟩, b.name⟩, [b.arg]⟩ := by
  rw [own_declaration_restores_head b _ rfl earlier]
  rfl

theorem declaration_only_separates_card_policies (b y : LoggedCall) (next : Nat) (earlier : b.seq < next) :
    let r := missing next b (some y)
    unknownCard false [] [b] r = row r none ∧
    unknownCard true [] [b] r = row r (some b) := by
  exact ⟨rfl, own_declaration_restores_head b _ rfl earlier⟩

theorem history_preserves_both (a b y : LoggedCall) (r : LoggedResult) (next : Nat)
    (steps : a.step ≠ b.step) (first : key a = resultKey r)
    (early : a.seq < r.seq) (late : b.seq < next) :
    [project [a,b] r, project [a,b] (missing next b (some y))] =
      [row r (some a), ⟨⟨⟨b.turn, b.id, "error", ["unknown"]⟩, b.name⟩, [b.arg]⟩] := by
  have pick : belongsTo r a = true := by simp [belongsTo, first, early]
  rw [same_id_wrong_step_cannot_supply_head a (missing next b (some y)) steps [b],
      declaration_only_unknown b y next late]
  simp [project, List.find?, pick]

theorem recovery_never_replays (starts : List LoggedCall) (r : LoggedResult) (decls : List LoggedCall)
    (next : Nat) (c : LoggedCall) : .dispatch c ∉ repair starts [r] next decls :=
  recovery_never_dispatches starts [r] decls next c

/-- The unknown-result card consults declarations only with fallback enabled. -/
def sharedRefinement (starts decls : List LoggedCall) (r : LoggedResult) : Smh.FnRefinement
    (Model.effectiveHead (starts.find? (belongsTo r))) (fun allow => unknownCard allow starts decls r) where
  input := fun allow => if allow then decls.find? (belongsTo r) else none
  output := row r
  agrees := by
    intro x
    cases x <;> rfl

def unknownWindowRefinement (r : LoggedResult) : Smh.Refinement
    (⟨([],[]), fun s p => (p.1 ++ s.1,p.2 ++ s.2)⟩ :
      Smh.Machine (List LoggedCall × List LoggedCall) (List LoggedCall × List LoggedCall))
    (pageBoth r) where
  state window := (window.1.find? (belongsTo r),window.2.find? (belongsTo r))
  event := some
  init := rfl
  step s p := by simp [pageBoth, Model.pageHead, List.find?_append]

theorem paged_unknown_matches_full_render (r : LoggedResult) (pages : List (List LoggedCall × List LoggedCall)) :
    let window := pages.foldl (fun s p => (p.1 ++ s.1,p.2 ++ s.2)) ([],[])
    let heads := (pageBoth r).run pages
    unknownCard true window.1 window.2 r = row r (heads.1.or heads.2) := by
  have same := (unknownWindowRefinement r).run pages
  simpa [unknownWindowRefinement,unknownCard,pageCard,Model.effectiveHead,Smh.Machine.run,Smh.Machine.runFrom] using
    congrArg (fun (heads : Option LoggedCall × Option LoggedCall) => row r (heads.1.or heads.2)) same

def sessionPageHeads (k : Model.CardOccurrence) (r : LoggedResult) : Smh.Refinement
    (Model.sessionProtocol {} (fun e : Sum (List LoggedCall) (List LoggedCall) => match e with
      | .inl rows => .signal k (.startPage rows) | .inr rows => .signal k (.declarationPage rows)))
    (pageBoth r) where
  state s := ((s.surfaces k).starts.find? (belongsTo r),(s.surfaces k).declarations.find? (belongsTo r))
  event := fun e => some (match e with | .inl rows => (rows,[]) | .inr rows => ([],rows))
  init := rfl
  step s e := by
    cases e <;> simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt,pageBoth,Model.pageHead,List.find?_append]

theorem sessionPageHeadsMixed (k : Model.CardOccurrence) (r : LoggedResult) :
    (Model.surfaceSlice k).Tracks ((sessionPageHeads k r).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionPageHeadsDecoder (k : Model.CardOccurrence) (r : LoggedResult) : Model.DecoderFor (sessionPageHeads k r) where
  read
    | .signal j (.declarationPage rows) => if j = k then some (.inr rows) else none
    | .signal j (.startPage rows) => if j = k then some (.inl rows) else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp

def sessionPageHeadsExecution (k : Model.CardOccurrence) (r : LoggedResult) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionPageHeads k r) (sessionPageHeadsDecoder k r)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionPageHeads k r) (sessionPageHeadsMixed k r) (sessionPageHeadsDecoder k r)

theorem unknownWindowRefinementInHost (r : LoggedResult) :
    Model.HostSubstitution (unknownWindowRefinement r) :=
  Model.substituteInHost _

theorem sessionPageHeadsInHost (k : Model.CardOccurrence) (r : LoggedResult) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionPageHeadsExecution k r)) :=
  Model.replayInHost _

end Unit36
