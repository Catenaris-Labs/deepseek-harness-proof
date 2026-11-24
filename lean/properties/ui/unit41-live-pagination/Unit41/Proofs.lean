import Unit41.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit41

theorem page_live_commute (older tail live : List α) :
    appendLive (prepend older tail) live = prepend older (appendLive tail live) := by
  simp [appendLive,prepend,List.append_assoc]

theorem page_live_length (older tail live : List α) :
    (appendLive (prepend older tail) live).length = older.length + tail.length + live.length := by
  simp [prepend,appendLive,Nat.add_assoc]

theorem indexed_page_and_live_commute (w : SequenceWindow α) (p : Nat) (old live : List α)
    (adjacent : p + old.length = w.first) :
    let cursor := w.first + w.items.length
    livePage (olderPage w p old) cursor live = olderPage (livePage w cursor live) p old := by
  simp [olderPage, livePage, adjacent, List.length_append, ← Nat.add_assoc, List.append_assoc]

theorem rereading_page_is_inert (w : SequenceWindow α) (p : Nat) (old : List α)
    (adjacent : p + old.length = w.first) (nonempty : old ≠ []) :
    olderPage (olderPage w p old) p old = olderPage w p old := by
  have positive := List.length_pos_iff.mpr nonempty
  have shifted : w.first ≠ p := by omega
  simp [olderPage, adjacent, shifted]

theorem splitting_history_preserves_produced_messages (turns cut : Nat) :
    (producerMessages turns).take cut ++ (producerMessages turns).drop cut = producerMessages turns :=
  List.take_append_drop ..

theorem windows_end_at_same_messages (base history newPage : Page)
    (adjacent : history.first + history.values.length = base.first) :
    (windows ⟨base,history,newPage,true⟩).getLast? =
    (windows ⟨base,history,newPage,false⟩).getLast? := by
  simp only [windows, ↓reduceIte, List.getLast?_cons_cons, List.getLast?_singleton]
  unfold olderPage livePage
  simp [adjacent, List.length_append, ← Nat.add_assoc]
  split <;> simp

/-- Only a contiguous live page extends a loaded window. -/
def sharedRefinement (w : SequenceWindow α) (first : Nat) : Smh.FnRefinement
    (Model.contiguousPage w.first first w.items) (fun xs => (livePage w first xs).items) where
  input := id
  output := id
  agrees := by
    intro x
    by_cases h : first = w.first + w.items.length <;> simp [livePage, Model.contiguousPage, h]

def boundsRefinement (w : SequenceWindow α) : Smh.Refinement
    (⟨w,pageStep⟩ : Smh.Machine (SequenceWindow α) _) (Model.windowBounds (w.first,w.first + w.items.length)) where
  state v := (v.first,v.first + v.items.length)
  event e := some ⟨e.1,e.2.1,e.2.2.length⟩
  init := rfl
  step s e := by
    obtain ⟨edge,first,xs⟩ := e
    cases edge
    · by_cases h : first + xs.length = s.first <;>
        simp [pageStep, olderPage, Model.windowBounds, h, List.length_append, ← Nat.add_assoc]
    · by_cases h : first = s.first + s.items.length <;>
        simp [pageStep, livePage, Model.windowBounds, h, List.length_append, Nat.add_assoc]

def sessionBounds (k : Model.CardOccurrence) : Smh.Refinement
    (Model.sessionProtocol {} (fun e : Model.PageEdge × Nat × List Model.LoggedCall => .signal k (.page e.1 e.2.1 e.2.2)))
    (Model.windowBounds (0,0)) where
  state s := (s.surfaces k).pages
  event := fun e => some ⟨e.1,e.2.1,e.2.2.length⟩
  init := rfl
  step s e := by
    simp [Model.sessionProtocol,Model.sessionStep,Model.surfaceStep,Model.putAt]

theorem sessionBoundsMixed (k : Model.CardOccurrence) :
    (Model.surfaceSlice k).Tracks ((sessionBounds k).state) :=
  (Model.surfaceSlice k).tracks _ (fun _ => rfl)

def sessionBoundsExecution (k : Model.CardOccurrence) : Smh.Refinement Model.sessionMachine (Model.windowBounds (0,0)) :=
  Model.pageBoundsChannel.project k

theorem boundsRefinementInHost (w : SequenceWindow α) :
    Model.HostSubstitution (boundsRefinement w) :=
  Model.substituteInHost _

theorem sessionBoundsInHost (k : Model.CardOccurrence) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionBoundsExecution k)) :=
  Model.replayInHost _

theorem boundsRefinementNative (k : Model.CardOccurrence) :
    Model.NativeAgreement (boundsRefinement (⟨0,[]⟩ : SequenceWindow Model.LoggedCall)) (sessionBoundsExecution k) (nativeInput k) := by
  apply Model.nativeAgreement
  intro e
  cases e <;> try rfl
  case signal j op =>
    by_cases same : k = j <;> cases op <;>
      simp [nativeInput,boundsRefinement,sessionBoundsExecution,Model.SurfaceChannel.project,
        Model.pageBoundsChannel,same]
  case stop j => by_cases same : k = j <;> simp [nativeInput,sessionBoundsExecution,Model.SurfaceChannel.project,
      Model.pageBoundsChannel,same]

end Unit41
