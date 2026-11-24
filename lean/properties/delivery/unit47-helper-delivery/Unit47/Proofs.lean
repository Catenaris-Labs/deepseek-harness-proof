import Unit47.Model

/-! Proofs: theorems and refinements about the model in this unit. -/

open Lean

namespace Unit47

theorem exact (b host : α) : download (some b) host = some b := rfl

theorem lost_helper (host : α) : download none host = none := rfl

theorem independent (r : Option α) (a b : α) : download r a = download r b := rfl

theorem remote_failure_cannot_substitute_local_file (a b : Option α) :
    readDelivery .remote a (none : Option α) = readDelivery .remote b none ∧
    (readDelivery .remote a (none : Option α)).content = none := ⟨rfl,rfl⟩

theorem disconnect_after_stat (localFile remoteFile : Option α) :
    (finishRead ⟨.remote,localFile,remoteFile,false⟩).content = none ∧
    (finishRead ⟨.remote,localFile,remoteFile,true⟩).content = remoteFile := ⟨rfl,rfl⟩

/-- A remote read uses the remote source and requires a live connection. -/
def sharedRefinement : Smh.FnRefinement
    (fun p : Bool × Bool × Option String × Option String => Model.deliverFrom p.1 p.2.1 p.2.2.1 p.2.2.2) (fun t : HelperTransfer String => (finishRead t).content) where
  input := fun t => (decide (t.source = .remote), t.connected, t.localFile, t.remoteFile)
  output := id
  agrees := by
    intro x
    cases x with | mk source localFile remoteFile connected => cases source <;> rfl

def sourceRefinement (initial : HelperTransfer α) : Smh.Refinement
    (⟨initial,applyTransfer⟩ : Smh.Machine (HelperTransfer α) _)
    (selectedSource (routeView initial)) where
  state := routeView
  event | .localFile b => some (.replace false b) | .remoteFile b => some (.replace true b)
        | .link online => some (.link online)
  init := rfl
  step s e := by cases s with | mk src l r on => cases src <;> cases e <;> rfl

theorem selected_bytes_match_read (s : HelperTransfer α) :
    (finishRead s).content = if (routeView s).2.1 then (routeView s).2.2 else none := by
  cases s with | mk source l r on => cases source <;> cases on <;> rfl

theorem session_source_matches_helper (s : Model.SessionState) (path : String) (src : Source) :
    let disk :=  s.services.files ⟨.localDisk,path⟩
    let remote := s.services.files ⟨.helper,path⟩
    (finishRead ⟨src,disk,remote,s.services.helperOnline⟩).content =
      Model.sourceBytes s.services ⟨(match src with | .local => .localDisk | .remote => .helper),path⟩ := by
  cases src <;> cases h : s.services.helperOnline <;> simp [finishRead,readDelivery,Model.sourceBytes,h]

def sessionHelper (path : String) (src : Source) : Smh.Refinement
    (Model.sessionProtocol {} (fun e : SourceChange (List UInt8) =>
      match e with
      | .replace remote bs => .service (.store ⟨if remote then .helper else .localDisk,path⟩ bs)
      | .link on => .service (.link on)))
    (selectedSource (decide (src = .remote),false,(none : Option (List UInt8)))) where
  state s := (decide (src = .remote),decide (src = .remote) && s.services.helperOnline,
    s.services.files ⟨if src = .remote then .helper else .localDisk,path⟩)
  event := some
  init := by cases src <;> rfl
  step s e := by
    cases e with
    | replace remote bs => cases src <;> cases remote <;>
        simp [Model.sessionProtocol,Model.sessionStep,Model.serviceStep,selectedSource,Model.putAt]
    | link on => cases src <;> rfl

theorem sessionHelperMixed (path : String) (src : Source) :
    Model.servicesSlice.Tracks ((sessionHelper path src).state) :=
  Model.servicesSlice.tracks _ (fun _ => rfl)

private def sessionHelperDecoder (path : String) (src : Source) : Model.DecoderFor (sessionHelper path src) where
  read
    | .service (.store ⟨.localDisk,file⟩ bs) => if file = path then some (.replace false bs) else none
    | .service (.store ⟨.helper,file⟩ bs) => if file = path then some (.replace true bs) else none
    | .service (.link on) => some (.link on)
    | _ => none
  sound := by
    intro e x decoded
    split at decoded <;> simp_all <;> grind
  covers := by intro x; cases x <;> simp <;> grind

def sessionHelperExecution (path : String) (src : Source) : Smh.Refinement Model.sessionMachine
    (Model.protocolExecution Model.servicesSlice (sessionHelper path src) (sessionHelperDecoder path src)) :=
  Model.protocolExecutionProjection Model.servicesSlice (sessionHelper path src) (sessionHelperMixed path src) (sessionHelperDecoder path src)

theorem sourceRefinementInHost (initial : HelperTransfer α) :
    Model.HostSubstitution (sourceRefinement initial) :=
  Model.substituteInHost _

theorem sessionHelperInHost (path : String) (src : Source) (watchSession : Model.SessionId) :
    Model.HostReplayLaw ((Model.journalProjection watchSession).trans (sessionHelperExecution path src)) :=
  Model.replayInHost _

end Unit47
