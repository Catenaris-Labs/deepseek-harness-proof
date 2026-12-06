import PiMcpOAuthStore
import «PiMcpRefreshProgram.types»

namespace HarnessSecurity.PiMcpRefresh
open PiBody PiMcpOAuthStore

private def isObject : Value → Bool | .obj _ => true | _ => false
private def isString : Value → Bool | .str _ => true | _ => false
private def missing : Value → Bool | .undef => true | _ => false
private def absent (v : Value) :=
  Pure.mrfAbsent (missing v) (v.scalarEq .null) (v.scalarEq (.str ""))

def required (v : Value) : Option String :=
  if Pure.mrfInvalidRequired (isString v) (v.scalarEq (.str "")) then none
  else match v with | .str s => some s | _ => none

def optional (v : Value) : Option (Option String) :=
  if absent v then some none else (required v).map some

structure Tokens where
  access : String
  kind : String
  expiry : Option Lean.JsonNumber
  scope : Option String
  refresh : Option String
  idToken : Option String

/-- The input is Response.text after JSON.parse; failed parsing yields undef.
    number returns the finite result of JS Number, or none on failure. -/
private def expirySeconds (number : Value → Option Lean.JsonNumber) (v : Value) : Option (Option Lean.JsonNumber) :=
  if absent v then some none else
    match v with
    | .num n => if (numeric (fun _ => 0) v).isFinite then some (some n) else none
    | _ => (number v).map some

def admit (number : Value → Option Lean.JsonNumber) (ok : Bool) (v : Value) : Option Tokens := do
  guard (isObject v && !Pure.mrfResponseError (isObject v) (isString (v.get "error")) && ok)
  let seconds ← expirySeconds number (v.get "expires_in")
  return ⟨← required (v.get "access_token"), ← required (v.get "token_type"), seconds,
    ← optional (v.get "scope"), ← optional (v.get "refresh_token"), ← optional (v.get "id_token")⟩

def rotation (issued : Tokens) (oldRefresh : String) (oldScope : Option String) : Tokens :=
  { issued with refresh := some (issued.refresh.getD oldRefresh),
                scope := if Pure.mrfInheritScope issued.scope.isNone ((oldScope.getD "") != "")
                         then oldScope else issued.scope }

def stringField (s : Option String) : Value := (s.map Value.str).getD .undef
def Tokens.fields (t : Tokens) : Value := .obj [
  ("access_token",.str t.access), ("token_type",.str t.kind),
  ("refresh_token",stringField t.refresh), ("scope",stringField t.scope),
  ("expires_in",(t.expiry.map Value.num).getD .undef), ("id_token",stringField t.idToken)]

/-- The provider accepts stored fields only for the same serialized URL. -/
def base (url : String) (row : Value) : Value :=
  if (row.get "serverUrl").scalarEq (.str url) then row else .obj [("serverUrl",.str url)]

/-- JS binary64 timestamp arithmetic followed by JSON file serialization.
    JSON.stringify represents nonfinite numbers as null. -/
def expireAt (now : Float) (seconds : Lean.JsonNumber) : Value :=
  let ms := now + numeric (fun _ => 0) (.num seconds) * 1000
  let magnitude := PiJSONNumber.magnitude ms.abs.toBits.toNat
  let text := if ms < 0 && ms.isFinite then "-" ++ magnitude else magnitude
  match Lean.Json.parse text with | .ok (.num n) => .num n | _ => .null

def record (deadline : Lean.JsonNumber → Value) (url : String) (row : Value) (t : Tokens) : Value :=
  let owned := base url row
  let fields := match owned with | .obj fs => fs | _ => []
  let keep := fields.filter fun p => p.1 != "tokens" && p.1 != "tokensExpireAt"
  .obj (keep ++ [("tokens",t.fields)] ++ (t.expiry.toList.map fun n => ("tokensExpireAt",deadline n)))

/-- Read-modify-save in the queued provider update. The input disk can differ
    from the one that supplied oldRefresh during the earlier grant request. -/
def commit (deadline : Lean.JsonNumber → Value) (url : String) (k : Keys) (d : Disk) (t : Tokens) : Disk :=
  let load : Tx := ⟨k,.load⟩
  next ⟨k,.save (record deadline url (plan load d).1 t)⟩ (next load d)

/-- Only the saveTokens call of one refresh attempt. Discovery writes,
    failure recovery and the next refresh attempt are separate events. -/
def saved (number : Value → Option Lean.JsonNumber) (deadline : Lean.JsonNumber → Value)
    (url : String) (k : Keys) (d : Disk) (oldRefresh : String) (oldScope : Option String)
    (ok : Bool) (v : Value) : Option Disk :=
  (admit number ok v).map fun t => commit deadline url k d (rotation t oldRefresh oldScope)

theorem rejected_no_save (number deadline url k d old scope ok v) :
    saved number deadline url k d old scope ok v = none ↔ admit number ok v = none := by
  cases h : admit number ok v <;> simp [saved,h]

theorem http_failure_no_save (number deadline url k d old scope v) :
    saved number deadline url k d old scope false v = none := by
  simp [saved,admit,guard,Option.bind]

theorem oauth_error_no_save (number deadline url k d old scope fs s)
    (errorField : (Value.obj fs).get "error" = .str s) :
    saved number deadline url k d old scope true (.obj fs) = none := by
  simp [saved,admit,guard,errorField,isObject,isString,Pure.mrfResponseError,Option.bind]

theorem admitted_credentials (number ok v t) (accepted : admit number ok v = some t) :
    required (v.get "access_token") = some t.access ∧
    required (v.get "token_type") = some t.kind ∧
    optional (v.get "refresh_token") = some t.refresh := by
  unfold admit at accepted
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at accepted
  obtain ⟨_,_,_,_,a,ha,k,hk,s,_,r,hr,i,_,result⟩ := accepted
  cases result
  exact ⟨ha,hk,hr⟩

theorem rotation_origin (t : Tokens) (old : String) (s : Option String) :
    (rotation t old s).access = t.access ∧
    (rotation t old s).refresh = some (t.refresh.getD old) ∧
    (rotation t old s).scope = t.scope.orElse (fun _ => s.filter (· != "")) := by
  cases t with | mk a k e scope r i =>
    cases scope <;> cases s <;> simp [rotation,Pure.mrfInheritScope,Option.orElse,Option.filter]

theorem foreign_row_discarded (url : String) (a b : Value)
    (x : (a.get "serverUrl").scalarEq (.str url) = false)
    (y : (b.get "serverUrl").scalarEq (.str url) = false) (deadline t) :
    record deadline url a t = record deadline url b t := by simp [record,base,x,y]

theorem saved_named_record (number deadline url k d old scope ok v t)
    (accepted : admit number ok v = some t) :
    ∃ final, saved number deadline url k d old scope ok v = some final ∧
      final k.current = record deadline url (plan ⟨k,.load⟩ d).1 (rotation t old scope) ∧
      ∀ q, ¬owns k q → final q = d q := by
  refine ⟨commit deadline url k d (rotation t old scope),by simp [saved,accepted],?_,?_⟩
  · simp [commit,next,plan,Edit.apply,PiMcpOAuthStore.set]
  · intro q other
    exact (field_frame _ _ q other).trans (field_frame _ _ q other)

private theorem record_tokens (deadline url row t) :
    (record deadline url row t).get "tokens" = t.fields := by
  simp only [record,Value.get,List.find?_append]
  have skip (fs : List (String × Value)) :
      (fs.filter (fun p => p.1 != "tokens" && p.1 != "tokensExpireAt")).find?
        (fun p => p.1 == "tokens") = none := by
    apply List.find?_eq_none.mpr
    intro p hp
    have h := (List.mem_filter.mp hp).2
    simp_all
  simp [skip,List.find?]

/-- The access token in the file at the end of this save is the required
    access_token of this response. Fields of a previous grant cannot supply it. -/
theorem file_access_origin (number deadline url k d old scope ok v final)
    (success : saved number deadline url k d old scope ok v = some final) :
    ∃ access, required (v.get "access_token") = some access ∧
      ((final k.current).get "tokens").get "access_token" = .str access := by
  cases h : admit number ok v with
  | none => simp [saved,h] at success
  | some t =>
    obtain ⟨result,heq,atKey,_⟩ := saved_named_record number deadline url k d old scope ok v t h
    rw [success] at heq
    cases heq
    refine ⟨t.access,(admitted_credentials _ _ _ _ h).1,?_⟩
    rw [atKey,record_tokens]
    rfl

/-- From the refresh HTTP reply through the named file write and the connection's
    re-read. Other keys may change arbitrarily before the final read. -/
theorem reread_access_origin (number deadline url k d old scope ok v final first last coerce now)
    (success : saved number deadline url k d old scope ok v = some final)
    (refreshPath : direct coerce now (plan ⟨k,.load⟩ first).1 = false)
    (unchanged : last k.current = final k.current) :
    ∃ token, required (v.get "access_token") = some token ∧
      access k coerce now (some first) (some last) = .str token := by
  obtain ⟨token,h,source⟩ := file_access_origin _ _ _ _ _ _ _ _ _ _ success
  refine ⟨token,h,?_⟩
  have truth : (last k.current).truth = true := by
    cases decoded : admit number ok v with
    | none => simp [saved,decoded] at success
    | some t =>
      obtain ⟨result,eqn,atKey,_⟩ := saved_named_record number deadline url k d old scope ok v t decoded
      rw [success] at eqn
      cases eqn
      rw [unchanged,atKey]
      rfl
  unfold access
  rw [read_again _ _ _ _ _ refreshPath]
  change field (plan ⟨k,.load⟩ last).1 "access_token" = .str token
  simpa [plan,Pure.msKeep,truth,field] using (show ((last k.current).get "tokens").get "access_token" = .str token by rw [unchanged]; exact source)

end HarnessSecurity.PiMcpRefresh
