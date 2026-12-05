import CredentialRecordFile
import «RecordMutationProgram.types»

namespace HarnessSecurity.RecordMutation
open CredentialRecordFile CredentialRefresh Pure

abbrev Env := List (String × String)

def entryIssue (key : String) (e : String × String) : Option Diagnostic :=
  if !CredentialRpc.validRef e.1 then some ⟨rfNameClass,rfNameMessage e.1⟩
  else if e.2.isEmpty then some ⟨rwEnvClass,rwEnvMessage key e.1⟩ else none

def validate (heap : Heap n) (key : String) : Stored n → Option Diagnostic
  | .grant payload => checkPayload heap (recWriteLocation key) payload
  | .apiKey secret env =>
    if rwBadKey secret.isSome ((secret.getD "").isEmpty) then some ⟨rwKeyClass,rwKeyMessage key⟩
    else (env.getD []).findSome? (entryIssue key)

def GoodEnv (rows : Env) : Prop :=
  ∀ e ∈ rows, CredentialRpc.validRef e.1 = true ∧ e.2.isEmpty = false

private theorem env_pass (key : String) (rows : Env) :
    rows.findSome? (entryIssue key) = none ↔ GoodEnv rows := by
  induction rows with
  | nil => simp [GoodEnv]
  | cons e rows ih =>
    cases a : CredentialRpc.validRef e.1 <;> cases b : e.2.isEmpty <;>
      simp_all [GoodEnv,entryIssue]

theorem api_pass (heap : Heap n) (key : String) (secret : Option String) (env : Option Env) :
    validate heap key (.apiKey secret env) = none ↔
      (∀ s ∈ secret, s.isEmpty = false) ∧ GoodEnv (env.getD []) := by
  rw [← env_pass key]
  cases secret with
  | none => simp [validate,rwBadKey]
  | some s => by_cases eq : s = "" <;> simp [validate,rwBadKey,eq]

theorem grant_pass (heap : Heap n) (key : String) (v : Val n) :
    validate heap key (.grant v) = none ↔ Admitted heap Finset.univ v := by
  simp [validate,checkPayload,valid_payload_iff]

def encoded (rows : Env) : List (String × Val n) := rows.map (fun (k,s) => (k,.text s))

private theorem read_entries (file key : String) (rows : Env) (ok : GoodEnv rows) :
    (encoded (n := n) rows).mapM (envEntry file key) = .ok rows := by
  induction rows with
  | nil => rfl
  | cons e rows ih =>
    have hd := ok e (by simp)
    have tail := ih (fun v mem => ok v (by simp [mem]))
    rcases e with ⟨k,v⟩
    simp [encoded,envEntry,hd.1,hd.2,Bind.bind,Except.bind,Pure.pure,Except.pure] at tail ⊢
    rw [tail]

private theorem env_secrets_private (key : String) (change : String → String)
    (shape : ∀ s, (change s).isEmpty = s.isEmpty) (rows : Env) :
    (rows.map (fun (k,v) => (k,change v))).findSome? (entryIssue key) = rows.findSome? (entryIssue key) := by
  induction rows with
  | nil => rfl
  | cons e tail ih =>
    rcases e with ⟨k,v⟩
    simp only [List.map_cons,List.findSome?_cons,ih]
    have head : entryIssue key (k,change v) = entryIssue key (k,v) := by simp [entryIssue,shape]
    rw [head]

theorem api_validation_private (heap : Heap n) (key : String) (secret : Option String) (env : Option Env)
    (change : String → String) (shape : ∀ s, (change s).isEmpty = s.isEmpty) :
    validate heap key (.apiKey (secret.map change) (env.map (List.map (fun (k,v) => (k,change v))))) =
      validate heap key (.apiKey secret env) := by
  cases secret <;> cases env <;> simp [validate,shape,env_secrets_private key change shape]

/-- The codec boundary relates only the two optional fields and own-key order.
    The grant and API admission decisions are evaluated by the actual reader model. -/
inductive EnvEncoding (heap : Heap n) : Option Env → Val n → Prop
  | absent : EnvEncoding heap none .undef
  | fields (rows : Env) (v : Val n) (h : mapping heap v = some (encoded rows)) : EnvEncoding heap (some rows) v

def normalized (env : Option Env) := env.map (List.filter (fun e => e.1 != "__proto__"))

theorem environment_readback (heap : Heap n) (file key : String) (env : Option Env) (value : Val n)
    (rep : EnvEncoding heap env value) (valid : GoodEnv (env.getD [])) :
    environment heap file key value = .ok (normalized env) := by
  cases rep with
  | absent => rfl
  | fields rows _ h =>
    have ne : value ≠ .undef := by intro e; subst value; simp [mapping] at h
    have got := read_entries (n := n) file key rows valid
    simp [environment,ne,h,got,normalized,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem api_readback (heap : Heap n) (quote : Val n → String) (file key : String)
    (secret : Option String) (env : Option Env) (record : Val n) (fields : List (String × Val n))
    (mappingOK : mapping heap record = some fields)
    (schema : ∀ f ∈ fields, f.1 ∈ recApiFields)
    (kind : (fields.lookup "kind").getD .undef = .text recApiTag)
    (token : (fields.lookup "key").getD .undef = (secret.map Val.text).getD .undef)
    (vars : EnvEncoding heap env ((fields.lookup "env").getD .undef))
    (ok : validate heap key (.apiKey secret env) = none) :
    parseOne heap quote file key record = .ok (.apiKey secret (normalized env)) := by
  obtain ⟨good,envOK⟩ := (api_pass ..).mp ok
  have readEnv := environment_readback heap file key env _ vars envOK
  have allowed : checkFields file key fields recApiFields = .ok () := by
    have noExtra : fields.find? (fun f => !recApiFields.contains f.1) = none := by
      apply List.find?_eq_none.mpr
      intro f mem
      simp [schema f mem]
    unfold checkFields
    rw [noExtra]
    rfl
  cases secret with
  | none => simp [parseOne,mappingOK,kind,token,readEnv,allowed,Bind.bind,Except.bind,Pure.pure,Except.pure]
  | some s =>
    have h := good s (by simp)
    simp [parseOne,mappingOK,kind,token,h,readEnv,allowed,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem grant_readback (heap : Heap n) (quote : Val n → String) (file key : String) (entry v : Val n)
    (schema : mapping heap entry = some [("kind",.text recGrantTag),("payload",v)]) :
    validate heap key (.grant v) = none ↔ parseOne heap quote file key entry = .ok (.grant v) := by
  rw [grant_pass,grant_record_iff _ _ _ _ _ _ schema]

/-- Reallocation at the codec boundary. Extra nodes in the decoded file are
    allowed. The copy preserves the identities shared inside this payload. -/
def copyVal (f : Fin n → Fin m) : Val n → Val m
  | .undef => .undef | .null => .null | .boolean b => .boolean b | .text s => .text s
  | .number bits => .number bits | .ref i => .ref (f i) | .unsupported => .unsupported

structure Copies (src : Heap n) (dst : Heap m) (f : Fin n → Fin m) : Prop where
  injective : Function.Injective f
  kind : ∀ i, (dst (f i)).kind = (src i).kind
  fields : ∀ i, (dst (f i)).fields = (src i).fields.map (fun (k,v) => (k,copyVal f v))

theorem admission_copies (src : Heap n) (dst : Heap m) (f : Fin n → Fin m) (copy : Copies src dst f)
    (value : Val n) (a : Finset (Fin n)) (b : Finset (Fin m)) (free : ∀ i ∈ a, f i ∈ b)
    (good : Admitted src a value) : Admitted dst b (copyVal f value) := by
  induction good generalizing b with
  | nil => exact .nil _
  | boolean => exact .boolean _ _
  | text => exact .text _ _
  | number _ _ h => exact .number _ _ h
  | container a i fresh kind _ ih =>
    apply Admitted.container b (f i) (free i fresh) (by simpa [copy.kind] using kind)
    intro e mem
    rw [copy.fields,List.mem_map] at mem
    obtain ⟨field,mem,rfl⟩ := mem
    apply ih field mem
    intro j hj
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
    exact Finset.mem_erase.mpr ⟨fun eq => ne (copy.injective eq),free _ mem⟩

theorem grant_cold_read (src : Heap n) (dst : Heap m) (f : Fin n → Fin m) (copy : Copies src dst f)
    (quote : Val m → String) (file key : String) (entry : Val m) (payload : Val n)
    (accepted : validate src key (.grant payload) = none)
    (schema : mapping dst entry = some [("kind",.text recGrantTag),("payload",copyVal f payload)]) :
    parseOne dst quote file key entry = .ok (.grant (copyVal f payload)) := by
  apply (grant_record_iff _ _ _ _ _ _ schema).mpr
  exact admission_copies src dst f copy payload Finset.univ Finset.univ (by simp) ((grant_pass ..).mp accepted)

/-- Snapshot after reconciliation. The callback and its result are typed, with
    no in-place mutation of records already reachable from the cache. -/
inductive Plan (n : Nat) where
  | blocked (err : Diagnostic)
  | refused (current : Option (Stored n)) (err : Diagnostic)
  | keep (current : Option (Stored n))
  | write (current : Option (Stored n)) (next : Stored n)

abbrev Callback (n : Nat) := Option (Stored n) → Except Diagnostic (Option (Stored n))

def prepare (heap : Heap n) (key : String) (current : Option (Stored n)) (callback : Callback n) : Plan n :=
  match callback current with
  | .error e => .refused current e
  | .ok none => .keep current
  | .ok (some next) =>
    match validate heap key next with
    | some e => .refused current e
    | none => .write current next

def locked (heap : Heap n) (file key : String) (old : Cache (Store n)) (a : Attempt (Store n))
    (callback : Callback n) : Plan n :=
  match select file [] old a with
  | .rejected e => .blocked e
  | .idle => prepare heap key (old.data.lookup key) callback
  | .install next _ => prepare heap key (next.data.lookup key) callback

theorem fresh_input (heap : Heap n) (file key text : String) (records : Val n) (quote : Val n → String)
    (old : Cache (Store n)) (callback : Callback n) (fresh : some text ≠ old.text)
    (parsed : CredentialRecordFile.parse heap quote file records = .ok disk) :
    locked heap file key old (attempt heap quote file text records) callback = prepare heap key (disk.lookup key) callback := by
  have h := parsed_installs (doc := ⟨disk,[]⟩) file [] old (attempt heap quote file text records) text
    rfl rfl rfl fresh rfl (by simp [attempt,parsed])
  simp only [locked,h]

theorem bad_document (heap : Heap n) (file key text : String) (records : Val n) (quote : Val n → String)
    (old : Cache (Store n)) (callback : Callback n) (fresh : some text ≠ old.text)
    (bad : CredentialRecordFile.parse heap quote file records = .error err) :
    locked heap file key old (attempt heap quote file text records) callback = .blocked err := by
  have h := parse_failure (err := .other err) file [] old (attempt heap quote file text records) text
    rfl rfl rfl fresh rfl (by simp [attempt,bad])
  simp [locked,h,CredentialRefresh.diagnostic]

def effects (plan : Plan n) (parent target : String) (ctx : SecretFile.Context) (host : SecretFile.Host) :
    SecretFile.Evidence :=
  match plan with
  | .write .. => SecretFile.mutation (.record true true) parent target {ctx with ready := true} host
  | _ => {}

theorem rejected_before_render (heap : Heap n) (key : String) (current : Option (Stored n)) (cb : Callback n)
    (next : Stored n) (candidate : cb current = .ok (some next)) (denied : validate heap key next = some err)
    (parent target : String) (ctx : SecretFile.Context) (host : SecretFile.Host) :
    prepare heap key current cb = .refused current err ∧ effects (prepare heap key current cb) parent target ctx host = {} := by
  simp [prepare,candidate,denied,effects]

theorem notice_iff (heap : Heap n) (key : String) (current : Option (Stored n)) (cb : Callback n)
    (parent target : String) (ctx : SecretFile.Context) (host : SecretFile.Host) :
    (effects (prepare heap key current cb) parent target ctx host).notice = some .record ↔
      (∃ next, cb current = .ok (some next) ∧ validate heap key next = none) ∧
      ∃ text, ctx.rendered = some text ∧ (SecretFile.replace .record parent target text host).finish = .published := by
  cases c : cb current with
  | error => simp [prepare,c,effects]
  | ok result =>
    cases result with
    | none => simp [prepare,c,effects]
    | some next =>
      cases v : validate heap key next <;>
        simp [prepare,c,v,effects,SecretFile.notice_iff,SecretFile.Edit.changes,SecretFile.Edit.site,sfSkipRecord]

/-- The record observable in the live provider after this write attempt. A
    reconciliation refusal leaves the pre-lock value intact. All other plans
    use the value selected by the locked reconciliation. -/
def after (plan : Plan n) (old : Option (Stored n)) (parent target : String)
    (ctx : SecretFile.Context) (host : SecretFile.Host) : Option (Stored n) :=
  match plan with
  | .blocked _ => old
  | .refused current _ | .keep current => current
  | .write current next =>
    match (effects plan parent target ctx host).file with
    | some run => if run.finish = .published then some next else current
    | none => current

theorem after_write (current : Option (Stored n)) (next : Stored n) (old : Option (Stored n))
    (parent target : String) (ctx : SecretFile.Context) (host : SecretFile.Host) :
    after (.write current next) old parent target ctx host =
      match ctx.rendered with
      | none => current
      | some text => if (SecretFile.replace .record parent target text host).finish = .published then some next else current := by
  cases t : ctx.rendered with
  | none => simp [after,effects,SecretFile.mutation,t,SecretFile.Edit.changes,sfSkipRecord]
  | some text =>
    cases p : (SecretFile.replace .record parent target text host).finish <;>
      simp [after,effects,SecretFile.mutation,t,SecretFile.Edit.changes,sfSkipRecord,SecretFile.Edit.site,p]

theorem failed_callback_keeps_fresh_value (heap : Heap n) (key : String) (current old : Option (Stored n))
    (cb : Callback n) (failure : cb current = .error e) (parent target : String)
    (ctx : SecretFile.Context) (host : SecretFile.Host) :
    after (prepare heap key current cb) old parent target ctx host = current ∧
    effects (prepare heap key current cb) parent target ctx host = {} := by simp [prepare,failure,after,effects]

theorem no_change_returns_current (heap : Heap n) (key : String) (current : Option (Stored n))
    (cb : Callback n) (skip : cb current = .ok none) :
    prepare heap key current cb = .keep current := by simp [prepare,skip]

private def decodeRow (heap : Heap n) (quote : Val n → String) (file : String) (row : String × Val n) :
    Except Diagnostic (String × Stored n) := do
  address row.1
  pure (row.1, ← parseOne heap quote file row.1 row.2)

private theorem collect_rows (heap : Heap n) (quote : Val n → String) (file : String)
    (rows : List (String × Val n)) (value : String × Val n → Stored n)
    (checks : ∀ row ∈ rows, address row.1 = .ok () ∧ parseOne heap quote file row.1 row.2 = .ok (value row)) :
    rows.mapM (decodeRow heap quote file) = .ok (rows.map (fun row => (row.1,value row))) := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    have ⟨addr,decoded⟩ := checks row (by simp)
    have tail := ih (fun r mem => checks r (by simp [mem]))
    have head : decodeRow heap quote file row = .ok (row.1,value row) := by
      simp [decodeRow,addr,decoded,Bind.bind,Except.bind,Pure.pure,Except.pure]
    simp [List.mapM_cons,head,tail,Bind.bind,Except.bind,Pure.pure,Except.pure]

/-- Lift per-record readback to installation of the entire newly decoded v1
    snapshot. The caller discharges the readback and address check for each
    record, including siblings carried through by the YAML renderer. -/
theorem cold_install (heap : Heap n) (quote : Val n → String) (file text : String) (recordSection : Val n)
    (rows : List (String × Val n)) (value : String × Val n → Stored n)
    (mappingOK : mapping heap recordSection = some rows)
    (checks : ∀ row ∈ rows, address row.1 = .ok () ∧ parseOne heap quote file row.1 row.2 = .ok (value row)) :
    select file [] ⟨none,[]⟩ (attempt heap quote file text recordSection) =
      .install ⟨some text,rows.map (fun r => (r.1,value r))⟩ [] := by
  apply parsed_installs (doc := ⟨rows.map (fun r => (r.1,value r)),[]⟩) file [] _ _ text rfl rfl rfl (by simp) rfl
  have notEmpty : ¬ (recordSection = .undef ∨ recordSection = .null) := by
    rintro (rfl | rfl) <;> simp [mapping] at mappingOK
  have collection := collect_rows heap quote file rows value checks
  have parsed : CredentialRecordFile.parse heap quote file recordSection = .ok (rows.map (fun r => (r.1,value r))) := by
    simp only [CredentialRecordFile.parse,notEmpty,↓reduceIte,mappingOK]
    exact collection
  simp [attempt,parsed]

theorem notified_grant_reads_back (src : Heap n) (dst : Heap m) (f : Fin n → Fin m) (copy : Copies src dst f)
    (key file parent : String) (cur : Option (Stored n)) (cb : Callback n) (payload : Val n)
    (candidate : cb cur = .ok (some (.grant payload))) (ctx : SecretFile.Context) (host : SecretFile.Host)
    (notified : (effects (prepare src key cur cb) parent file ctx host).notice = some .record)
    (quote : Val m → String) (entry : Val m)
    (schema : mapping dst entry = some [("kind",.text recGrantTag),("payload",copyVal f payload)]) :
    parseOne dst quote file key entry = .ok (.grant (copyVal f payload)) := by
  obtain ⟨⟨v,h,accepted⟩,_⟩ := (notice_iff ..).mp notified
  rw [candidate] at h
  cases h
  exact grant_cold_read src dst f copy quote file key entry payload accepted schema

/-- On a contended update, the second callback uses the first committed
    record once the second lock holder reads its document. Cache installation
    follows rename even if a later notification or unlock rejects the call. -/
theorem next_writer (heap : Heap n) (quote : Val n → String) (parent file key text rendered : String)
    (records : Val n) (old : Cache (Store n)) (cb : Callback n) (first second : Stored n)
    (fresh : some text ≠ old.text) (parsed : CredentialRecordFile.parse heap quote file records = .ok disk)
    (present : disk.lookup key = some first) (update : cb (some first) = .ok (some second))
    (valid : validate heap key second = none) (ctx : SecretFile.Context) (host : SecretFile.Host)
    (render : ctx.rendered = some rendered) (commit : (SecretFile.replace .record parent file rendered host).finish = .published) :
    let plan := locked heap file key old (attempt heap quote file text records) cb
    plan = .write (some first) second ∧ after plan (old.data.lookup key) parent file ctx host = some second := by
  simp only [fresh_input heap file key text records quote old cb fresh parsed,present]
  have ready : prepare heap key (some first) cb = .write (some first) second := by simp [prepare,update,valid]
  simp [ready,after_write,render,commit]

end HarnessSecurity.RecordMutation
