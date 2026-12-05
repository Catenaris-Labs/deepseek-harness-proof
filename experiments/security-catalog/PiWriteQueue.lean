import PiStockWrite

namespace HarnessSecurity.PiWriteQueue

/-- For one resolved queue key, position i is the i-th successful
registration. A promise chain denotes the release latches it waits for.
Each callback can settle normally or by throwing. -/
structure State where
  tickets : List (List Nat) := []
  tail : List Nat := []
  released : Nat → Bool := fun _ => false

def register (s : State) : State :=
  {s with tickets := s.tickets ++ [s.tail], tail := s.tail ++ [s.tickets.length]}

def ready (s : State) (i : Nat) :=
  (s.tickets[i]?).any (fun deps => deps.all s.released)

def settle (s : State) (i : Nat) : State :=
  match s.tickets[i]? with
  | none => s
  | some deps =>
    if deps.all s.released then
      {s with
        released := fun j => j == i || s.released j
        tail := if s.tail == deps ++ [i] then [] else s.tail}
    else s

inductive Event | enqueue | finish (i : Nat) deriving Repr

def history : List Event → State
  | [] => {}
  | .enqueue :: before => register (history before)
  | .finish i :: before => settle (history before) i

private structure Sound (s : State) : Prop where
  coverage : ∀ i < s.tickets.length, s.released i = false → i ∈ s.tail
  order : ∀ i deps, s.tickets[i]? = some deps → ∀ j < i, s.released j = false → j ∈ deps
  fresh : ∀ i, s.tickets.length ≤ i → s.released i = false

private theorem index_bound {xs : List α} {i : Nat} {x : α} (hit : xs[i]? = some x) : i < xs.length := by
  by_contra outside
  rw [List.getElem?_eq_none (Nat.le_of_not_gt outside)] at hit
  contradiction

private theorem register_sound (s : State) (h : Sound s) : Sound (register s) := by
  constructor
  · intro i bound live
    change i ∈ s.tail ++ [s.tickets.length]
    simp [register] at bound
    by_cases old : i < s.tickets.length
    · exact List.mem_append_left _ (h.coverage i old live)
    · have eq : i = s.tickets.length := by omega
      simp [eq]
  · intro i deps found j earlier live
    have bound := index_bound found
    simp only [register,List.getElem?_append] at found
    split at found
    · exact h.order i deps found j earlier live
    · rename_i after
      simp [register] at bound
      have eq : i = s.tickets.length := by omega
      simp [eq] at found
      exact found ▸ h.coverage j (eq ▸ earlier) live
  · intro i bound
    apply h.fresh
    simp [register] at bound
    omega

private theorem settle_sound (s : State) (id : Nat) (h : Sound s) : Sound (settle s id) := by
  unfold settle
  split
  · exact h
  · rename_i deps found
    split
    · rename_i all
      constructor
      · intro i bound live
        simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at live
        have covered := h.coverage i bound live.2
        split
        · rename_i last
          have eq : s.tail = deps ++ [id] := by simpa using last
          rw [eq,List.mem_append] at covered
          rcases covered with dep | same
          · have := List.all_eq_true.mp all i dep
            simp_all
          · simp_all
        · exact covered
      · intro i d row j earlier live
        exact h.order i d row j earlier (Bool.or_eq_false_iff.mp live).2
      · intro i bound
        have old : id < s.tickets.length := index_bound found
        change s.tickets.length ≤ i at bound
        have different : i ≠ id := by omega
        simp [different,h.fresh i bound]
    · exact h

private theorem history_sound (es : List Event) : Sound (history es) := by
  induction es with
  | nil => constructor <;> simp [history]
  | cons e es ih => cases e with
    | enqueue => exact register_sound _ ih
    | finish i => exact settle_sound _ i ih

theorem all_earlier_released (es : List Event) (i : Nat) (atCallback : ready (history es) i = true) :
    ∀ j < i, (history es).released j = true := by
  intro j earlier
  cases row : (history es).tickets[i]? with
  | none => simp [ready,row] at atCallback
  | some deps =>
    have all : deps.all (history es).released = true := by simpa [ready,row] using atCallback
    cases live : (history es).released j with
    | true => rfl
    | false =>
      have hit := (history_sound es).order i deps row j earlier live
      have := List.all_eq_true.mp all j hit
      exact live.symm.trans this

/-- Instantiate the stock writer's queue-admission observation with the
promise state for each key. Earlier registrations for the writer's own key
have all released when its write becomes reachable. -/
theorem write_after_release (p : PiStockWrite.Paths) (cwd ctx : String) (args : PiStockWrite.Args)
    (key : String → PiStockWrite.Resolution) (runs : String → List Event) (slot : Nat)
    (io : PiStockWrite.IOState) (dest data enc : String)
    (seen : PiStockWrite.Request.write dest data enc ∈
      (PiStockWrite.perform p cwd ctx args key (fun k => ready (history (runs k)) slot) io).requests) :
    ∃ k, PiStockWrite.queueKey (p.resolve [dest]) (key (p.resolve [dest])) = some k ∧
      (∀ j < slot, (history (runs k)).released j = true) ∧
      PiStockWrite.target p cwd ctx args = some dest ∧ data = args.content ∧ enc = "utf-8" := by
  obtain ⟨target,⟨k,held,admitted⟩,_,_,_,body,encoding⟩ := (PiStockWrite.write_iff ..).mp seen
  exact ⟨k,held,all_earlier_released _ _ admitted,target,body,encoding⟩

end HarnessSecurity.PiWriteQueue
