import PiFederation
import JsonStringBoundary
import «PiFederationCacheProgram.types»

namespace HarnessSecurity.FederationClient
open PiFederation PiJSONWire

inductive Delim | array | object | comma | colon | endObj | endArr deriving DecidableEq, Repr
private def mark : Delim → Char
  | .array => '[' | .object => '{' | .comma => ',' | .colon => ':' | .endObj => '}' | .endArr => ']'

inductive Part | str (s : String) | punct (d : Delim) deriving DecidableEq, Repr
private def encode : List Part → String
  | [] => ""
  | .str s :: rest => quote s ++ encode rest
  | .punct d :: rest => String.singleton (mark d) ++ encode rest

private theorem encode_injective {a b : List Part} (eq : encode a = encode b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys =>
      cases y <;> have h := congrArg (fun s : String => s.toList.head?) eq <;> simp [encode,quote] at h
  | cons x xs ih =>
    cases b with
    | nil =>
      cases x <;> have h := congrArg (fun s : String => s.toList.head?) eq <;> simp [encode,quote] at h
    | cons y ys =>
      cases x with
      | str x =>
        cases y with
        | str y =>
          obtain ⟨rfl,rest⟩ := JsonStringBoundary.quote_boundary eq
          exact congrArg _ (ih rest)
        | punct d =>
          have h := congrArg (fun s : String => s.toList.head?) eq
          cases d <;> simp [encode,quote,mark] at h
      | punct d =>
        cases y with
        | str y =>
          have h := congrArg (fun s : String => s.toList.head?) eq
          cases d <;> simp [encode,quote,mark] at h
        | punct e =>
          have h := congrArg (fun s : String => s.toList.head?) eq
          have tags : mark d = mark e := by simpa [encode] using h
          have same : d = e := by cases d <;> cases e <;> simp [mark] at tags <;> rfl
          subst e
          exact congrArg _ (ih ((String.append_right_inj _).mp eq))

open Part in
private def parts (base : String) (c : Config) : List Part :=
  [.punct .array,str base,.punct .comma,.punct .object,str "organization_id",.punct .colon,str c.org] ++
  (c.workspace.toList.flatMap (fun v => [.punct .comma,str "workspace_id",.punct .colon,str v])) ++
  [.punct .comma,str "authentication",.punct .colon,.punct .object,str "type",.punct .colon,str "oidc_federation",
   .punct .comma,str "federation_rule_id",.punct .colon,str c.rule] ++
  (c.account.toList.flatMap (fun v => [.punct .comma,str "service_account_id",.punct .colon,str v])) ++
  [.punct .comma,str "identity_token",.punct .colon,.punct .object,str "source",.punct .colon,str "file",
   .punct .comma,str "path",.punct .colon,str c.file,.punct .endObj,.punct .endObj,.punct .endObj,.punct .endArr]

def wireKey (base : String) (c : Config) := encode (parts base c)

/-- All fields of Pi's ordinary federation object are strings or omitted
    optional properties. Equality here uses the exact JSON bytes, including
    escaping and property insertion order, with no hash or parser assumption. -/
theorem key_eq_iff (base other : String) (c d : Config) :
    wireKey base c = wireKey other d ↔ base = other ∧ c = d := by
  constructor
  · intro eq
    have fields := encode_injective eq
    obtain ⟨r,o,f,a,w⟩ := c
    obtain ⟨r',o',f',a',w'⟩ := d
    cases w <;> cases w' <;> cases a <;> cases a' <;>
      simp [parts] at fields ⊢ <;> grind
  · rintro ⟨rfl,rfl⟩; rfl

/-- Fetch is an object-identity label (none denotes no supplied function). -/
structure Request where
  base : String
  config : Config
  fetch : Option Nat
  deriving DecidableEq, Repr

structure Parent where
  owner : Request
  generation : Nat
  deriving DecidableEq, Repr

/-- Non-federated builds do not access this module slot. A withOptions clone
    of the selected parent shares its SDK auth state via __auth. -/
def acquire (old : Option Parent) (q : Request) : Parent :=
  match old with
  | none => ⟨q,1⟩
  | some p =>
    if Pure.fcReplace (wireKey p.owner.base p.owner.config != wireKey q.base q.config)
        (p.owner.fetch != q.fetch) then ⟨q,p.generation+1⟩ else p

private theorem acquire_some (p : Parent) (q : Request) :
    acquire (some p) q = if p.owner = q then p else ⟨q,p.generation+1⟩ := by
  obtain ⟨⟨b,c,f⟩,n⟩ := p
  obtain ⟨z,d,g⟩ := q
  by_cases bc : b = z <;> by_cases cc : c = d <;> by_cases ff : f = g <;>
    simp_all [acquire,Pure.fcReplace,key_eq_iff,bne]

theorem clone_owner (s : Option Parent) (q : Request) : (acquire s q).owner = q := by
  cases s with
  | none => rfl
  | some p => rw [acquire_some]; split <;> simp_all

theorem same_auth_state_iff (p : Parent) (q : Request) :
    (acquire (some p) q).generation = p.generation ↔ p.owner = q := by
  rw [acquire_some]; split <;> simp_all

def history (s : Option Parent) : List (Option Request) → Option Parent
  | [] => s
  | none::rest => history s rest
  | some q::rest => history (some (acquire s q)) rest

/-- A live parent can be reused after any number of intervening builds
    exactly when every intervening federated build kept its full identity. -/
theorem retained_iff (p : Parent) (xs : List (Option Request)) :
    ((history (some p) xs).map Parent.generation = some p.generation) ↔
      ∀ q, some q ∈ xs → q = p.owner := by
  have mono (start : Parent) (acts : List (Option Request)) :
      ∃ last, history (some start) acts = some last ∧ start.generation ≤ last.generation := by
    induction acts generalizing start with
    | nil => exact ⟨start,rfl,Nat.le_refl _⟩
    | cons a rest ih =>
      cases a with
      | none => exact ih start
      | some q =>
        obtain ⟨last,h,bound⟩ := ih (acquire (some start) q)
        refine ⟨last,h,Nat.le_trans ?_ bound⟩
        rw [acquire_some]; split <;> simp
  induction xs generalizing p with
  | nil => simp [history]
  | cons a xs ih =>
    cases a with
    | none => simpa [history] using ih p
    | some q =>
      by_cases same : p.owner = q
      · simpa [history,acquire_some,same] using ih p
      · obtain ⟨last,h,bound⟩ := mono (acquire (some p) q) xs
        simp [acquire_some,same] at bound
        have different : last.generation ≠ p.generation := by omega
        simp [history,h,different,Ne.symm same]

end HarnessSecurity.FederationClient
