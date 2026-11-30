import Recovery

namespace DshRecovery

private theorem finish_excludes {s : State} {id : String}
    (absent : ∀ x ∈ s.claims, x.message.id ≠ id) :
    ∀ r ∈ finish s, ∀ m ∈ r.inserted, m.id ≠ id := by
  intro r hr m hm
  obtain ⟨name, _, hr⟩ := List.mem_filterMap.mp hr
  dsimp only at hr
  generalize (if name = "next-step" then Lane.step else Lane.turn) = lane at hr
  split at hr
  · contradiction
  · cases Option.some.inj hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact absent x (List.mem_filter.mp hx).1

/-- For every prefix, a final durable user/message excludes that ID from
    every returned restore in both lanes, including when IDs were reused. -/
theorem admitted_absent (history : List Event) (id : String) (rows : List Restore)
    (ok : recover (history ++ [{tag := "user/message", id}]) = some rows) :
    ∀ r ∈ rows, ∀ m ∈ r.inserted, m.id ≠ id := by
  unfold recover at ok
  rw [List.foldlM_append] at ok
  cases h : List.foldlM step ({} : State) history with
  | none => simp [h] at ok
  | some s =>
    simp [h, step, Pure.eventOps, exec] at ok
    subst rows
    apply finish_excludes
    intro x hx
    exact bne_iff_ne.mp (List.mem_filter.mp hx).2

/-- A valid prefix followed by a step end produces no recovery splice. -/
theorem step_end_clears (history : List Event) (s : State)
    (ok : history.foldlM step {} = some s) :
    recover (history ++ [{tag := "step/end"}]) = some [] := by
  simp [recover, List.foldlM_append, ok, step, Pure.eventOps, exec, finish]

/-- Messages are arbitrary, including their payloads. Recover exactly the
    unadmitted one, with its original metadata, in its original lane. -/
theorem two_claimed_one_admitted (lane : Lane) (a b : Message) (distinct : a.id ≠ b.id) :
    recover [
      {tag := "agent/inbox/spliced", lane, inserted := #[a,b]},
      {tag := "agent/inbox/spliced", lane, count := 2},
      {tag := "user/message", id := a.id}] =
    some [{target := if lane = .step then "next-step" else "next-turn", inserted := [b]}] := by
  cases lane <;>
    simp [recover, step, Pure.eventOps, exec, splice, Pure.recordsClaim, finish,
      Pure.targetOrder, putClaim, eraseClaim, distinct, Ne.symm distinct,
      List.foldl, List.foldlM]

private theorem put_fresh (e : Entry) (xs : List Entry)
    (fresh : e.message.id ∉ xs.map (fun x => x.message.id)) :
    putClaim e xs = xs ++ [e] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    simp [putClaim, Ne.symm fresh.1, ih fresh.2]

private theorem register_batch (lane : Lane) (ms : List Message) (acc : List Entry)
    (unique : ((acc.map (fun x => x.message.id)) ++ ms.map Message.id).Nodup) :
    ms.foldl (fun xs m => putClaim ⟨lane, m⟩ xs) acc =
      acc ++ ms.map (fun m => ⟨lane, m⟩) := by
  induction ms generalizing acc with
  | nil => simp
  | cons m ms ih =>
    have fresh : m.id ∉ acc.map (fun x => x.message.id) := by
      intro h
      exact (List.nodup_append.mp unique).2.2 _ h _ (List.mem_cons_self ..) rfl
    simp only [List.foldl_cons, put_fresh ⟨lane,m⟩ acc fresh]
    rw [ih]
    · simp
    · simpa using unique

private theorem erase_from_empty (ms : List Message) :
    ms.foldl (fun xs m => eraseClaim m.id xs) [] = [] := by
  induction ms with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem project_batch (lane : Lane) (ms : List Message) :
    ((ms.map (fun m => (⟨lane,m⟩ : Entry))).filter (fun x => x.lane == lane)).map Entry.message = ms := by
  induction ms with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- A whole uniquely identified batch may be arbitrarily long. If the journal
    stops immediately after its claim, recovery emits it verbatim in FIFO order. -/
theorem batch_restored_in_order (lane : Lane) (ms : List Message)
    (unique : (ms.map Message.id).Nodup) :
    recover [
      {tag := "agent/inbox/spliced", lane, inserted := ms.toArray},
      {tag := "agent/inbox/spliced", lane, count := ms.length}] =
      some (if ms.isEmpty then [] else
        [{target := if lane = .step then "next-step" else "next-turn", inserted := ms}]) := by
  have batch := register_batch lane ms [] (by simpa using unique)
  cases lane <;>
    simp_all [recover, step, Pure.eventOps, exec, splice, Pure.recordsClaim, finish,
      Pure.targetOrder, erase_from_empty, List.filterMap_cons, project_batch] <;>
    cases ms <;> simp
  all_goals
    rename_i m rest
    have occurs : ¬ (∀ x : Message, ¬ (x ∈ m :: rest)) := fun h => h m (List.mem_cons_self ..)
    rw [ite_eq_right occurs]

#print axioms batch_restored_in_order
#print axioms admitted_absent
#print axioms step_end_clears
#print axioms two_claimed_one_admitted

end DshRecovery
