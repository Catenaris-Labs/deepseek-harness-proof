import Unit24.Proofs

/-! The rules of `spec/isolation/unit24-web-identity.md` as theorems about the model.

Approval answers are `allowOnce`; file access is `fileResponse` and `mayReadTimeline`; the
media route as served is `routeStepsFor contentVersions`, with `contentVersions := false`
for the original `2e39e70` and `true` for the fork `254a15c` (the `fixed` variant). Where
the original breaks a rule the theorem is its negation with the counterexample, the owner
opening the delivered file's link, which the component comparison `--routeSteps`
reproduces on the real Host. -/

open Lean

namespace Unit24.Spec

/-- S2: a viewer's answer leaves the approval pending and runs nothing; the owner's answer,
bound to its own Peer and event, runs the call once. -/
theorem s2_owner_once (pending : PeerApproval) (waiting : pending.allowed = false) :
    let settled := allowOnce pending (ownerReply pending)
    settled.allowed = true ∧ settled.executions = pending.executions + 1 ∧
      allowOnce settled (ownerReply pending) = settled :=
  bound_owner_reply_runs_once pending waiting

/-- S3: a viewer is denied every file route whatever the file, even when the timeline is
shared; the owner gets the original bytes. -/
theorem s3_viewer_denied (file : FileDelivery) (subject : String) (route : FileRoute) :
    fileResponse route (.viewer subject) file = .denied :=
  viewer_cannot_use_owner_file_routes file subject route

theorem s3_shared_timeline (subject bytes : String) :
    mayReadTimeline (.viewer subject) ⟨bytes, true⟩ = true ∧
      fileResponse .readBytes (.viewer subject) ⟨bytes, true⟩ = .denied :=
  sharing_the_transcript_does_not_grant_a_download subject bytes

/-- S3 on the served media route: the owner's GET and HEAD of the delivered link are
answered with the file (200, the bytes and an empty HEAD body); a viewer's with 403, shared
or not, and its requests never reach the file handler. -/
def S3Route (contentVersions : Bool) : Prop :=
  (routeFramesFor contentVersions [.inspectOwner]).map (fun f => (f.status, f.fileBodies)) =
      [([200, 200], [some "sample", some ""])] ∧
    (routeFramesFor contentVersions [.share, .inspectViewer, .unshare, .inspectViewer]).map
      (fun f => (f.status, f.handlerVisits)) = [([], 0), ([403, 403], 0), ([], 0), ([403, 403], 0)]

instance (c : Bool) : Decidable (S3Route c) := by unfold S3Route; infer_instance

theorem s3_route_fixed : S3Route true := by decide

/-- S3 fails on the original (issue 7): the delivered link names the content digest while
the original versions files by metadata, so the owner's request is redirected (302) and
gets no file. Viewers are still denied. -/
theorem s3_route_original_fails : ¬ S3Route false := by decide

theorem s3_route_original_owner :
    (routeFramesFor false [.inspectOwner]).map (fun f => (f.status, f.fileBodies)) = [([302, 302], [none, none])] ∧
      (routeFramesFor false [.share, .inspectViewer]).map (·.status) = [[], [403, 403]] := by decide

end Unit24.Spec
