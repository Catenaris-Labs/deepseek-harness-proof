import Unit35.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean Unit31 Unit34

open Model (LoggedCall LoggedResult)

namespace Unit35

attribute [local simp] Model.effectiveHead

theorem result_only_has_no_head (r : LoggedResult) : project [] r = row r none := rfl

theorem prepend_unrelated (older loaded : List LoggedCall) (r : LoggedResult)
    (h : ∀ c ∈ older, belongsTo r c = false) :
    project (older ++ loaded) r = project loaded r := by
  induction older with
  | nil => rfl
  | cons c cs ih =>
    have no := h c (by simp)
    have rest : ∀ v ∈ cs, belongsTo r v = false := fun v hv => h v (by simp [hv])
    simpa [project, List.find?, no] using ih rest

theorem own_declaration_restores_head (c : LoggedCall) (r : LoggedResult)
    (same : key c = resultKey r) (earlier : c.seq < r.seq) :
    project [c] r = row r (some c) := by simp [project, belongsTo, same, earlier]

theorem same_id_wrong_step_cannot_supply_head (a : LoggedCall) (r : LoggedResult) (steps : a.step ≠ r.step)
    (loaded : List LoggedCall) : project (a :: loaded) r = project loaded r := by
  have diff : key a ≠ resultKey r := by
    intro h
    exact steps (congrArg (fun x => x.2.1) h)
  have no : belongsTo r a = false := by simp [belongsTo, beq_eq_false_iff_ne.mpr diff]
  simp [project, List.find?, no]

theorem page_without_start (decls : List LoggedCall) (r : LoggedResult) :
    pageCard [] decls r = project decls r := rfl

theorem visible_start_outranks_declaration (c : LoggedCall) (starts decls : List LoggedCall) (r : LoggedResult)
    (matchStart : belongsTo r c) : pageCard (c :: starts) decls r = row r (some c) := by
  simp [pageCard, List.find?, matchStart]

theorem declaration_fallback_requires_recovery (d : LoggedCall) (r : LoggedResult)
    (same : key d = resultKey r) (early : d.seq < r.seq) :
    windowCards [.declare d, .finish r none] = [row r none] ∧
    windowCards [.declare d, .finish r (some "TOOL_OUTCOME_UNKNOWN")] = [row r (some d)] := by
  simpa [windowCards, page_without_start, result_only_has_no_head] using
    (show project [] r = row r none ∧ project [d] r = row r (some d) from
      ⟨rfl, own_declaration_restores_head d r same early⟩)

theorem loading_pages_equals_loading_them_together (pages : List (List LoggedCall)) (s : VisibleResult)
    (initial : s.rendered = project s.declarations s.result) :
    let final := pages.foldl (prependPage true) s
    final.rendered = project (pages.reverse.flatten ++ s.declarations) s.result := by
  induction pages generalizing s with
  | nil => simpa using initial
  | cons p ps ih =>
    simpa [List.reverse_cons, List.flatten_append, prependPage, List.append_assoc] using
      ih (prependPage true s p) rfl

theorem declaration_needs_republication (d : LoggedCall) (r : LoggedResult)
    (same : key d = resultKey r) (early : d.seq < r.seq) :
    let s : VisibleResult := ⟨[], r, project [] r⟩
    (prependPage false s [d]).rendered = row r none ∧
    (prependPage true s [d]).rendered = row r (some d) := by
  exact ⟨rfl, own_declaration_restores_head d r same early⟩

/-- Project a full history to the matching declaration. The incremental machine
    retains only one candidate while the browser model keeps every loaded page. -/
def pagedHeadRefinement (r : LoggedResult) : Smh.Refinement
    (⟨[],fun loaded page => page ++ loaded⟩ : Smh.Machine (List LoggedCall) (List LoggedCall))
    (Model.pageHead (belongsTo r)) where
  state loaded := loaded.find? (belongsTo r)
  event := some
  init := rfl
  step loaded page := by simp [Model.pageHead, List.find?_append]

theorem paged_head_renders_after_every_prepend (r : LoggedResult) (pages : List (List LoggedCall)) :
    row r ((Model.pageHead (belongsTo r)).run pages) =
      project (pages.foldl (fun loaded page => page ++ loaded) []) r := by
  have h := (pagedHeadRefinement r).run pages
  simpa [pagedHeadRefinement, Smh.Machine.run, Smh.Machine.runFrom, project] using congrArg (row r) h.symm

def sessionDeclaration (k : Model.CardOccurrence) (r : LoggedResult) : Smh.Refinement
    (Model.sessionProtocol {} (fun rows => .signal k (.declarationPage rows)))
    (Model.pageHead (belongsTo r)) where
  state s := (s.surfaces k).declarations.find? (belongsTo r)
  event := some
  init := rfl
  step s e := by
    simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt,Model.pageHead,List.find?_append]

theorem sessionDeclarationMixed (k : Model.CardOccurrence) (r : LoggedResult) :
    (Model.surfaceSlice k).Tracks ((sessionDeclaration k r).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

private def sessionDeclarationDecoder (k : Model.CardOccurrence) (r : LoggedResult) : Model.DecoderFor (sessionDeclaration k r) where
  read
    | .signal j (.declarationPage val) => if j = k then some val else none
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; simp

def sessionDeclarationExecution (k : Model.CardOccurrence) (r : LoggedResult) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution (Model.surfaceSlice k) (sessionDeclaration k r) (sessionDeclarationDecoder k r)) :=
  Model.protocolExecutionProjection (Model.surfaceSlice k) (sessionDeclaration k r) (sessionDeclarationMixed k r) (sessionDeclarationDecoder k r)

theorem pagedHeadRefinementInHost (r : LoggedResult) :
    Model.HostSubstitution (pagedHeadRefinement r) :=
  Model.substituteInHost _

theorem sessionDeclarationInHost (k : Model.CardOccurrence) (r : LoggedResult) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionDeclarationExecution k r)) :=
  Model.replayInHost _

end Unit35
