import Unit47.Proofs

/-! The rules of `spec/delivery/unit47-helper-delivery.md` as theorems about the model.

`download` and `finishRead` read a file through the SSH helper. The original `2e39e70` and the fork `254a15c` agree on
this unit: its comparison shows no difference and no judge rejection on either. -/

open Lean

namespace Unit47.Spec

/-- H1: the bytes come from the helper's file, not the Host's file at the same path. -/
theorem h1_exact (b host : α) : download (some b) host = some b :=
  exact (b := b) (host := host)

theorem h1_independent (r : Option α) (a b : α) : download r a = download r b :=
  independent (r := r) (a := a) (b := b)

theorem h1_selected (s : HelperTransfer α) :
    (finishRead s).content = if (routeView s).2.1 then (routeView s).2.2 else none :=
  selected_bytes_match_read (s := s)

theorem h1_session (s : Model.SessionState) (path : String) (src : Source) :
    let disk :=  s.services.files ⟨.localDisk,path⟩
    let remote := s.services.files ⟨.helper,path⟩
    (finishRead ⟨src,disk,remote,s.services.helperOnline⟩).content =
      Model.sourceBytes s.services ⟨(match src with | .local => .localDisk | .remote => .helper),path⟩ :=
  session_source_matches_helper (s := s) (path := path) (src := src)


/-- H2, H3: with the transport lost the read fails and no local file is substituted. -/
theorem h2_lost (host : α) : download none host = none :=
  lost_helper (host := host)

theorem h2_no_substitute (a b : Option α) :
    readDelivery .remote a (none : Option α) = readDelivery .remote b none ∧
    (readDelivery .remote a (none : Option α)).content = none :=
  remote_failure_cannot_substitute_local_file (a := a) (b := b)

theorem h2_disconnect (localFile remoteFile : Option α) :
    (finishRead ⟨.remote,localFile,remoteFile,false⟩).content = none ∧
    (finishRead ⟨.remote,localFile,remoteFile,true⟩).content = remoteFile :=
  disconnect_after_stat (localFile := localFile) (remoteFile := remoteFile)


end Unit47.Spec
