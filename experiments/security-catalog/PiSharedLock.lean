import PiShared

namespace HarnessSecurity.PiShared

open Predicates (Gate acquisition beforeCallback afterCallback)

structure BackendResult (α : Type) where
  cache : Cache α
  winner : Winner α
  released : Bool

/-- The callback used for a credential reload never returns a next file value.
    Gate outcomes include error messages from the lock, FS and abort primitives.
    A release failure is caught by the source and cannot replace the outcome. -/
def backend (initial : Cache α) (empty : α) (rev : Option String) (content : Content α)
    (fault : Gate → Option String) : BackendResult α :=
  match acquisition.findSome? fault with
  | some msg => ⟨initial,.failed msg,false⟩
  | none => match beforeCallback.findSome? fault with
    | some msg => ⟨initial,.failed msg,true⟩
    | none =>
      let (current, parsed) := locked initial empty true rev content
      match parsed with
      | .error msg => ⟨current,.failed msg,true⟩
      | .ok data => match afterCallback.findSome? fault with
        | some msg => ⟨current,.failed msg,true⟩
        | none => ⟨current,.returned data,true⟩

theorem backend_map (f : α → β) (initial : Cache α) (empty : α) (rev : Option String)
    (content : Content α) (fault : Gate → Option String) :
    backend (initial.map f) (f empty) rev (content.map f) fault =
      let b := backend initial empty rev content fault
      ⟨b.cache.map f,b.winner.map f,b.released⟩ := by
  cases pre : acquisition.findSome? fault <;> cases held : beforeCallback.findSome? fault <;>
    cases post : afterCallback.findSome? fault <;> cases content <;> simp [backend,pre,held,post,locked,publish,Cache.map,Content.map,Winner.map]

/-- Failure after publication can still return the newly decoded data to a
    signal-free reader, while a signalled reader sees the backend error. -/
theorem post_publication_fallback (initial : Cache α) (empty data : α) (rev : Option String)
    (fault : Gate → Option String) (reason : String) (pre : acquisition.findSome? fault = none)
    (held : beforeCallback.findSome? fault = none) (post : afterCallback.findSome? fault = some reason)
    (id ticket : Nat) (created signal : Bool) :
    let b := backend initial empty rev (.parsed data) fault
    b.cache.data = data ∧ b.cache.revision = rev ∧ b.released = true ∧
      answer (.shared id ticket created) signal initial.data b.cache.data (fun _ => b.winner) =
        (if signal then .error reason else .ok data) := by
  cases signal <;> simp [backend,pre,held,post,locked,publish,answer,fallbackOn,Predicates.fileFallback]

end HarnessSecurity.PiShared
