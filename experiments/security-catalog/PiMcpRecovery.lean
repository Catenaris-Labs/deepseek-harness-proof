import PiMcpRefresh
import «PiMcpRecoveryProgram.types»

namespace HarnessSecurity.PiMcpRecovery
open PiBody PiMcpOAuthStore

def row (url : String) (k : Keys) (d : Disk) :=
  PiMcpRefresh.base url (plan ⟨k,.load⟩ d).1

/-- The configured client, when present, takes precedence over file state. -/
def client (configured : Option Value) (url : String) (k : Keys) (d : Disk) :=
  configured.getD ((row url k d).get "clientInformation")

def clientId (configured : Option Value) (url : String) (k : Keys) (d : Disk) :=
  (client configured url k d).get "client_id"

def clientSteps := [Pure.mcrKind 0,Pure.mcrKind 1,Pure.mcrKind 2]

/-- On a caught error: none propagates it, some [] enters the retry without
    invalidation. JS scalar equality includes the two absent client IDs. -/
def recovery (oauth : Bool) (code : String) (refreshOnly : Bool) (used current : Value) :
    Option (List String) :=
  if oauth && Pure.mcrClient code then
    if refreshOnly then some (if current.scalarEq used then clientSteps else []) else some ["all"]
  else if oauth && Pure.mcrGrant code then some ["tokens"] else none

theorem changed_client_skips_cleanup (code : String) (used current : Value)
    (rejected : Pure.mcrClient code = true) (changed : current.scalarEq used = false) :
    recovery true code true used current = some [] := by simp [recovery,rejected,changed]

theorem grant_cleanup_ignores_id (used current : Value) (onlyRefresh : Bool) :
    recovery true "invalid_grant" onlyRefresh used current = some ["tokens"] := by
  simp [recovery,Pure.mcrClient,Pure.mcrGrant]

theorem pending_fields_excluded (oauth : Bool) (code : String) (used current : Value)
    (steps : List String) (h : recovery oauth code true used current = some steps)
    (kind : String) (member : kind ∈ steps) :
    Pure.mcrDrop kind "codeVerifier" = false ∧ Pure.mcrDrop kind "oauthState" = false := by
  have allowed : kind ∈ ["client","tokens","discovery"] := by
    cases a : oauth && Pure.mcrClient code <;> cases b : oauth && Pure.mcrGrant code <;>
      cases c : current.scalarEq used <;>
      simp [recovery,a,b,c,clientSteps,Pure.mcrKind] at h <;> subst steps <;> simp_all
  simp only [List.mem_cons,List.not_mem_nil,or_false] at allowed
  rcases allowed with rfl | rfl | rfl <;> decide

def erase (kind : String) (state : Value) : Value :=
  match state with
  | .obj fs => .obj (fs.filter fun p => !(Pure.mcrDrop kind p.1))
  | _ => .obj []

/-- A provider update consists of two separately locked file operations.
    The second snapshot is the disk at save, after any intervening writes. -/
def clear (kind url : String) (k : Keys) (atLoad atSave : Disk) : Disk :=
  next ⟨k,.save (erase kind (row url k atLoad))⟩ atSave

private theorem filter_lookup (kind field : String) (fs : List (String × Value)) :
    ((fs.filter fun p => !(Pure.mcrDrop kind p.1)).find? fun p => p.1 == field) =
      (if Pure.mcrDrop kind field then none else fs.find? fun p => p.1 == field) := by
  induction fs with
  | nil => simp
  | cons p ps ih =>
    by_cases hit : p.1 = field
    · cases h : Pure.mcrDrop kind field <;> simp [List.find?,ih,hit,h]
    · have ne : (p.1 == field) = false := by simpa using hit
      cases a : Pure.mcrDrop kind p.1 <;> cases b : Pure.mcrDrop kind field <;>
        simp [List.find?,ih,ne,a,b]

private theorem row_object (url : String) (k : Keys) (d : Disk) : ∃ fs, row url k d = .obj fs := by
  unfold row PiMcpRefresh.base
  split
  · rename_i keep
    cases h : (plan ⟨k,.load⟩ d).1 <;> simp_all [Value.get,Value.scalarEq]
  · exact ⟨_,rfl⟩

theorem clear_field_exact (kind url : String) (k : Keys) (atLoad atSave : Disk) (field : String) :
    ((clear kind url k atLoad atSave) k.current).get field =
      (if Pure.mcrDrop kind field then .undef else (row url k atLoad).get field) := by
  obtain ⟨fs,h⟩ := row_object url k atLoad
  have eqn : clear kind url k atLoad atSave k.current = erase kind (row url k atLoad) := by
    simp [clear,next,plan,Edit.apply,PiMcpOAuthStore.set]
  rw [eqn,h]
  simp only [erase,Value.get,filter_lookup]
  cases Pure.mcrDrop kind field <;> rfl

theorem clear_other_key (kind url : String) (k : Keys) (atLoad atSave : Disk) (q : String)
    (other : q ≠ k.current) : clear kind url k atLoad atSave q = atSave q := by
  simp [clear,next,plan,Edit.apply,PiMcpOAuthStore.set,other]

theorem clear_pending_fields (oauth code used current steps)
    (h : recovery oauth code true used current = some steps) (kind) (member : kind ∈ steps)
    (url k atLoad atSave) :
    ((clear kind url k atLoad atSave) k.current).get "codeVerifier" = (row url k atLoad).get "codeVerifier" ∧
    ((clear kind url k atLoad atSave) k.current).get "oauthState" = (row url k atLoad).get "oauthState" := by
  obtain ⟨v,s⟩ := pending_fields_excluded _ _ _ _ _ h _ member
  simp [clear_field_exact,v,s]

/-- On refreshOnly with successful discovery, client validation and request
    construction, runFlow obtains the client and then the tokens in distinct
    provider reads. A validated metadata document can supply the client. -/
def retryGrant (url : String) (k : Keys) (configured : Option Value) (document : Bool)
    (clientDisk tokenDisk : Disk) : Option Value :=
  let selected := client configured url k clientDisk
  let refresh := ((row url k tokenDisk).get "tokens").get "refresh_token"
  if (selected.truth || document) && refresh.truth then some refresh else none

theorem retry_grant_origin (url k configured document clientDisk tokenDisk token)
    (sent : retryGrant url k configured document clientDisk tokenDisk = some token) :
    token = ((row url k tokenDisk).get "tokens").get "refresh_token" ∧
      token.truth = true ∧ ((client configured url k clientDisk).truth = true ∨ document = true) := by
  dsimp only [retryGrant] at sent
  split at sent
  · rename_i h
    cases sent
    simpa [Bool.and_eq_true, Bool.or_eq_true, and_comm] using h
  · contradiction

theorem cleared_grant_not_retried (url k atLoad atSave clientDisk tokenDisk configured doc)
    (stable : tokenDisk k.current = clear "tokens" url k atLoad atSave k.current) :
    retryGrant url k configured doc clientDisk tokenDisk = none := by
  have absent := clear_field_exact "tokens" url k atLoad atSave "tokens"
  simp [Pure.mcrDrop] at absent
  have presentRow : (tokenDisk k.current).truth = true := by
    obtain ⟨fs,h⟩ := row_object url k atLoad
    simp [stable,clear,next,plan,Edit.apply,PiMcpOAuthStore.set,h,erase,Value.truth]
  have loadRow : (plan ⟨k,.load⟩ tokenDisk).1 = tokenDisk k.current := by
    simp [plan,Pure.msKeep,presentRow]
  have removed : (row url k tokenDisk).get "tokens" = .undef := by
    unfold row PiMcpRefresh.base
    rw [loadRow]
    split
    · simpa [stable] using absent
    · rfl
  dsimp only [retryGrant]
  rw [removed]
  cases (client configured url k clientDisk).truth <;> cases doc <;> rfl

/-- An awaited invalidation may fail. Only its successful predecessors are
    committed. A throw from the second runFlow escapes this catch block. -/
structure Trace where
  completed : List String
  retry : Bool
  deriving DecidableEq, Repr

def execute (ok : String → Bool) : List String → Trace
  | [] => ⟨[],true⟩
  | kind :: rest =>
    if ok kind then let tail := execute ok rest; ⟨kind :: tail.completed,tail.retry⟩
    else ⟨[],false⟩

def trace (ok : String → Bool) (plan : Option (List String)) : Trace :=
  plan.elim ⟨[],false⟩ (execute ok)

theorem retry_after_all (ok : String → Bool) (steps : List String) :
    (trace ok (some steps)).retry = true ↔ ∀ k ∈ steps, ok k = true := by
  change (execute ok steps).retry = true ↔ _
  induction steps with
  | nil => simp [execute]
  | cons k rest ih => cases h : ok k <;> simp [execute,h,ih]

theorem completed_prefix (ok : String → Bool) (steps : List String) :
    (execute ok steps).completed <+: steps := by
  induction steps with
  | nil => simp [execute]
  | cons k rest ih => cases h : ok k <;> simp [execute,h,ih]

inductive Outcome where
  | authorized | redirect | error (oauth : Bool) (code : String)
  deriving DecidableEq, Repr

/-- runFlow on retry is returned directly, outside the original try/catch.
    Inputs give its observed outcome and the error of any failed invalidation. -/
def finish (first second cleanupFailure : Outcome) (used current : Value)
    (refreshOnly : Bool) (ok : String → Bool) : Nat × Outcome :=
  match first with
  | .error oauth code =>
    match recovery oauth code refreshOnly used current with
    | none => (1,first)
    | some steps => if (execute ok steps).retry then (2,second) else (1,cleanupFailure)
  | _ => (1,first)

theorem second_attempt_terminal (oauth code refreshOnly used current steps ok second err)
    (selected : recovery oauth code refreshOnly used current = some steps)
    (complete : ∀ k ∈ steps, ok k = true) :
    finish (.error oauth code) second err used current refreshOnly ok = (2,second) := by
  have ready := (retry_after_all ok steps).mpr complete
  change (execute ok steps).retry = true at ready
  simp [finish,selected,ready]

/-- From two effective provider reads through the error handler. If a rejected
    client's ID has changed, the handler makes no invalidation call and returns
    precisely the result of one fresh attempt, including a second rejection. -/
theorem replaced_client_retried (url k configured before after_ code second err ok)
    (isClient : Pure.mcrClient code = true)
    (changed : (clientId configured url k after_).scalarEq (clientId configured url k before) = false) :
    let used := clientId configured url k before
    let current := clientId configured url k after_
    trace ok (recovery true code true used current) = ⟨[],true⟩ ∧
      finish (.error true code) second err used current true ok = (2,second) := by
  dsimp only
  have clean := changed_client_skips_cleanup _ _ _ isClient changed
  simp [finish,trace,clean,execute]

end HarnessSecurity.PiMcpRecovery
