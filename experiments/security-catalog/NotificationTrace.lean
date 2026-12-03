import Downlink

namespace HarnessSecurity.NotificationTrace
open Lean Downlink

/-- An event subscription interleaved with other writers on the same socket.
external is a serialized output of another producer, including control frames.
take samples cancellation when the queue iterator resumes and failure of the
previous write when pump considers a just-yielded value. -/
inductive Tick
  | publish (n : EventFeed.Notification) (policy : EventFeed.Access) (closed : Bool)
  | take (cancelled previousFailed : Bool)
  | external (packet : Json)
  | start (ready : Bool)
  | release

structure Feed where
  items : List Json
  stopped : Bool

def added (c : EventFeed.Client) (n : EventFeed.Notification) (a : EventFeed.Access) (closed : Bool) :=
  if closed then [] else (EventFeed.publication c a n).toList

def advance (c : EventFeed.Client) (id : String) (s : Feed) : Tick → Feed × List (Op Json)
  | .publish n a closed => (⟨s.items ++ added c n a closed,s.stopped⟩,[])
  | .take cancelled failed =>
    if s.stopped || cancelled then (⟨s.items,true⟩,[]) else match s.items with
    | [] => (s,[])
    | v :: vs => if failed then (⟨vs,true⟩,[]) else (⟨vs,false⟩,[.put (some (DownlinkWire.item id (some v)))])
  | .external j => (s,[.put (some j)])
  | .start ready => (s,[.start ready])
  | .release => (s,[.release])

def compile (c : EventFeed.Client) (id : String) (s : Feed) : List Tick → List (Op Json)
  | [] => []
  | hd::tail =>
    let (next,ops) := advance c id s hd
    ops ++ compile c id next tail

private theorem preserves (c : EventFeed.Client) (id : String) (s : Feed) (ticks : List Tick)
    (P F : Json → Prop) (initial : ∀ v ∈ s.items, P v)
    (pub : ∀ n a closed, Tick.publish n a closed ∈ ticks → ∀ v ∈ added c n a closed, P v)
    (foreign : ∀ j, Tick.external j ∈ ticks → F j) :
    ∀ j ∈ (compile c id s ticks).flatMap encoded, F j ∨ ∃ v, P v ∧ j = DownlinkWire.item id (some v) := by
  induction ticks generalizing s with
  | nil => simp [compile]
  | cons hd tail ih =>
    have valid : ∀ v ∈ (advance c id s hd).1.items, P v := by
      cases hd with
      | publish n a closed =>
        exact fun v hv => (List.mem_append.mp hv).elim (initial v) (pub n a closed (by simp) v)
      | take aborted failed =>
        by_cases stop : (s.stopped || aborted) = true
        · simpa [advance,stop] using initial
        · cases eq : s.items with
          | nil => simp [advance,stop,eq]
          | cons first rest =>
            have tailValid : ∀ v ∈ rest, P v := fun v hv => initial v (by simp [eq,hv])
            cases failed <;> simpa [advance,stop,eq] using tailValid
      | external | start | release => exact initial
    have rest := ih (advance c id s hd).1 valid (fun n a cl h => pub n a cl (by simp [h]))
      (fun j h => foreign j (by simp [h]))
    intro j hj
    simp only [compile,List.flatMap_append,List.mem_append] at hj
    rcases hj with now | later
    · cases hd with
      | publish | start | release => simp [advance,encoded] at now
      | external x =>
        have eq : j = x := by simpa [advance,encoded] using now
        exact Or.inl (eq ▸ foreign x (by simp))
      | take aborted failed =>
        simp only [advance] at now
        split at now
        · simp at now
        · cases eq : s.items with
          | nil => simp [eq] at now
          | cons first vs =>
            cases failed with
            | true => simp [eq] at now
            | false =>
              have pointed : j = DownlinkWire.item id (some first) := by simpa [eq,encoded] using now
              exact Or.inr ⟨first,initial first (by simp [eq]),pointed⟩
    · exact rest j later

/-- For arbitrary finite queue sizes, delays and other producers, every write
belongs to an external input or to an earlier authorized broadcast. Apply this
result to the prefix ending at a given actual write for temporal provenance. -/
theorem written_origin (c : EventFeed.Client) (id : String) (ticks : List Tick) (j : Json)
    (sent : j ∈ writes ⟨[],false⟩ (compile c id ⟨[],false⟩ ticks)) :
    Tick.external j ∈ ticks ∨ ∃ n a, Tick.publish n a false ∈ ticks ∧
      EventFeed.publication c a n = some (EventFeed.wire n) ∧ j = DownlinkWire.item id (some (EventFeed.wire n)) := by
  have encodedFrame := (written_in_order _ _).subset sent
  let P := fun (v : Json) => ∃ n a, Tick.publish n a false ∈ ticks ∧ EventFeed.publication c a n = some v
  have good : ∀ n a cl, Tick.publish n a cl ∈ ticks → ∀ v ∈ added c n a cl, P v := by
    intro n a cl h v hv
    cases cl with
    | true => simp [added] at hv
    | false => exact ⟨n,a,h,by simpa [added] using hv⟩
  have cert := preserves c id ⟨[],false⟩ ticks P (fun x => Tick.external x ∈ ticks)
    (by simp) good (fun _ h => h) j (by simpa using encodedFrame)
  rcases cert with ext | ⟨v,⟨n,a,hi,hp⟩,rfl⟩
  · exact Or.inl ext
  · obtain ⟨rfl,_⟩ := (EventFeed.publication_iff ..).mp hp
    exact Or.inr ⟨n,a,hi,hp,rfl⟩

theorem read_authorized (c : EventFeed.Client) (id : String) (valid : id.isEmpty = false)
    (ticks : List Tick) (r : ClientRead) (socket slot : Nat) (packet : Json) (v : Option Json)
    (member : c.answers = false)
    (stable : ∀ n a, Tick.publish n a false ∈ ticks → a.kindNow ≠ "owner")
    (otherStreams : ∀ j, Tick.external j ∈ ticks → ∀ key value,
      parseItem j = some (key,value) → r.registered key ≠ some slot)
    (sent : packet ∈ writes ⟨[],false⟩ (compile c id ⟨[],false⟩ ticks))
    (observed : clientValueFromAst r socket packet = some (slot,v)) :
    r.current = some socket ∧ r.registered id = some slot ∧ ∃ n a, Tick.publish n a false ∈ ticks ∧
      v = some (EventFeed.wire n) ∧ ∃ rs, Resolution.notificationResources n.readers = some rs ∧
      a.available = true ∧ ∀ i x, rs[i]? = some x → Remote.permittedAt a.permissions ("event:" ++ n.name) i x := by
  have read := (client_projection r socket packet) ▸ observed
  rcases written_origin c id ticks packet sent with ext | ⟨n,a,hi,hp,rfl⟩
  · obtain ⟨key,decoded,points⟩ := client_route r socket slot packet v read
    exact False.elim (otherStreams _ ext _ _ decoded points)
  · obtain ⟨physical,logical,_,_,value⟩ := (routed_item_iff r socket slot id _ v valid).mp read
    obtain ⟨_,auth⟩ := (EventFeed.publication_iff ..).mp hp
    exact ⟨physical,logical,n,a,hi,value,by simpa [member,stable n a hi] using auth⟩

end HarnessSecurity.NotificationTrace
