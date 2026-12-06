import PiJSONWire

namespace HarnessSecurity.JsonStringBoundary
open PiJSONWire

/-- None is the closing quote. A literal quote in the input has a different
    code word, namely a backslash followed by a quote. -/
private def word : Option Char → List Char
  | none => ['"']
  | some c => (escapeChar c).toList

private def special : List (Option Char) :=
  [none,some '"',some '\\'] ++ (List.range 32).map (fun n => some (Char.ofNat n))

set_option maxRecDepth 2048 in
private theorem special_codes :
    ∀ a ∈ special, ∀ b ∈ special, (word a <+: word b) → a = b := by decide

private theorem special_heads :
    ∀ a ∈ special, (word a).head? = some '"' ∨ (word a).head? = some '\\' := by decide

private theorem ordinary {a : Option Char} (h : a ∉ special) :
    ∃ c, a = some c ∧ word a = [c] ∧ c ≠ '"' ∧ c ≠ '\\' := by
  cases a with
  | none => simp [special] at h
  | some c =>
    have nq : c ≠ '"' := by rintro rfl; simp [special] at h
    have nb : c ≠ '\\' := by rintro rfl; simp [special] at h
    have large : 32 ≤ c.toNat := by
      by_contra! small
      apply h
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨c.toNat,List.mem_range.mpr small,by simp⟩
    have q : c.toNat ≠ 34 := fun eq => nq (by rw [← Char.ofNat_toNat c,eq])
    have b : c.toNat ≠ 92 := fun eq => nb (by rw [← Char.ofNat_toNat c,eq])
    refine ⟨c,rfl,?_,nq,nb⟩
    simp [word,escapeChar,show c.toNat ≠ 8 by omega,show c.toNat ≠ 9 by omega,
      show c.toNat ≠ 10 by omega,show c.toNat ≠ 12 by omega,show c.toNat ≠ 13 by omega,
      Nat.not_lt.mpr large]

private theorem mixed {a b : Option Char} (ha : a ∈ special) (hb : b ∉ special)
    (xs ys : List Char) : word a ++ xs ≠ word b ++ ys := by
  obtain ⟨c,_,hw,nq,nb⟩ := ordinary hb
  intro eq
  cases words : word a with
  | nil => have := special_heads a ha; simp [words] at this
  | cons ch tail =>
    have head := congrArg List.head? eq
    have hor := special_heads a ha
    simp [words,hw] at head
    simp [words,head,nq,nb] at hor

private theorem split_word {a b : Option Char} {xs ys : List Char}
    (eq : word a ++ xs = word b ++ ys) : a = b ∧ xs = ys := by
  suffices same : a = b by subst b; exact ⟨rfl,List.append_cancel_left eq⟩
  by_cases ha : a ∈ special <;> by_cases hb : b ∈ special
  · have common := List.prefix_append (word a) xs
    rw [eq] at common
    rcases List.prefix_or_prefix_of_prefix common (List.prefix_append (word b) ys) with ab | ba
    · exact special_codes a ha b hb ab
    · exact (special_codes b hb a ha ba).symm
  · exact (mixed ha hb _ _ eq).elim
  · exact (mixed hb ha _ _ eq.symm).elim
  · obtain ⟨x,ax,hx,_,_⟩ := ordinary ha
    obtain ⟨y,by',hy,_,_⟩ := ordinary hb
    have same := congrArg List.head? eq
    simp [hx,hy] at same
    simp [ax,by',same]

private def body (s : List Char) (tail : List Char) : List Char :=
  s.flatMap (fun c => word (some c)) ++ word none ++ tail

private theorem split_body {xs ys tail rest : List Char} (eq : body xs tail = body ys rest) :
    xs = ys ∧ tail = rest := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,(split_word (a:=none) (b:=none) eq).2⟩
    | cons y ys =>
      have h : word none ++ tail = word (some y) ++ body ys rest := by
        simpa [body,List.append_assoc] using eq
      cases (split_word h).1
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h : word (some x) ++ body xs tail = word none ++ rest := by
        simpa [body,List.append_assoc] using eq
      cases (split_word h).1
    | cons y ys =>
      have h : word (some x) ++ body xs tail = word (some y) ++ body ys rest := by
        simpa [body,List.append_assoc] using eq
      obtain ⟨head,tl⟩ := split_word h
      exact ⟨congrArg₂ List.cons (Option.some.inj head) (ih tl).1,(ih tl).2⟩

/-- Self-delimitation of the ECMAScript JSON string encoder on Unicode scalar
    strings, including quotes, backslashes and all 32 ASCII control characters. -/
theorem quote_boundary {a b tail rest : String} (eq : quote a ++ tail = quote b ++ rest) :
    a = b ∧ tail = rest := by
  have raw := congrArg String.toList eq
  have bodies : body a.toList tail.toList = body b.toList rest.toList := by
    simpa [quote,body,word,List.flatMap_map,List.append_assoc] using raw
  obtain ⟨str,suffix⟩ := split_body bodies
  exact ⟨String.toList_inj.mp str,String.toList_inj.mp suffix⟩

end HarnessSecurity.JsonStringBoundary
