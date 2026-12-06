import «PiChildEnvProgram.types»

namespace HarnessSecurity.PiChildEnv

abbrev Key := Pure.protectedName

/-- POSIX string-valued own properties, with the host's enumeration order.
    Pi observes the first case variant of PATH in this order. -/
structure Env where
  names : List String
  read : String → Option String

def fromEntries (entries : List (String × String)) : Env :=
  ⟨entries.map Prod.fst, (entries.lookup ·)⟩

def entries (e : Env) := e.names.filterMap fun k => (e.read k).map (k, ·)

def strip (e : Env) (discard : String → Bool) : Env :=
  ⟨e.names.filter fun k => !discard k, fun k => if discard k then none else e.read k⟩

def put (e : Env) (key value : String) : Env :=
  ⟨if key ∈ e.names then e.names else e.names ++ [key],
   fun k => if k = key then some value else e.read k⟩

def takeToken (e : Env) : Option String × Env :=
  ((e.read Key).filter (fun s => !s.isEmpty), strip e (· == Key))

theorem taken_once (e : Env) :
    (takeToken e).2.read Key = none ∧ (takeToken (takeToken e).2).1 = none := by
  simp [takeToken, strip]

/-- Public environment entries retain both their values and relative order.
    The protected slot may differ in value, presence, or position. -/
structure SamePublic (a b : Env) : Prop where
  order : a.names.filter (· != Key) = b.names.filter (· != Key)
  value : ∀ k, k ≠ Key → a.read k = b.read k

theorem same_after_take {a b : Env} (h : SamePublic a b) : (takeToken a).2 = (takeToken b).2 := by
  change Env.mk _ _ = Env.mk _ _
  congr 1
  · exact h.order
  · funext k
    by_cases p : k = Key
    · simp [p]
    · simp [p, h.value k p]

def pathName : List String → String
  | [] => "PATH"
  | h :: t => if Pure.childPathName h then h else pathName t

private theorem path_distinct (ks : List String) : pathName ks ≠ Key := by
  induction ks with
  | nil => decide
  | cons h t ih =>
    simp only [pathName]
    split
    next eq => intro hkey; subst h; exact (by decide : Pure.childPathName Key ≠ true) eq
    next => exact ih

def shellEnv (e : Env) (binDir : String) : Env :=
  let key := pathName e.names
  let current := (e.read key).getD ""
  let paths := (current.splitOn ":").filter (fun s => !s.isEmpty)
  let updated := if binDir ∈ paths then current else
    ":".intercalate ([binDir, current].filter fun s => !s.isEmpty)
  put e key updated

structure Session where
  id : String
  file : String
  model : Option (String × String)
  thinking : String
  deriving Repr

def freshFields (c : Option Session) : List (String × String) :=
  match c with
  | none => []
  | some s =>
    [(Pure.childSessionId, s.id)] ++
    (if s.file.isEmpty then [] else [(Pure.childSessionFile, s.file)]) ++
    (match s.model with | none => [] | some (p,m) => [(Pure.childProvider,p),(Pure.childModel,m)]) ++
    (if s.thinking.isEmpty then [] else [(Pure.childThinking, s.thinking)])

/-- resolveSpawnContext deletes the five names before inserting fresh fields.
    The selected names are distinct and absent from the retained object. -/
def toolContext (e : Env) (expose : Bool) (c : Option Session) : Env :=
  let keep := strip e Pure.sessionField
  let fields := freshFields (if expose then c else none)
  ⟨keep.names ++ fields.map Prod.fst, fun k => (fields.lookup k).orElse fun _ => keep.read k⟩

theorem session_field_provenance (e : Env) (expose : Bool) (ctx : Option Session) (k : String)
    (h : Pure.sessionField k = true) :
    (toolContext e expose ctx).read k = (freshFields (if expose then ctx else none)).lookup k := by
  simp only [toolContext, strip, h, ite_true]
  cases (List.lookup k (freshFields (if expose then ctx else none))) <;> rfl

private theorem fields_omit_token (c : Option Session) : (freshFields c).lookup Key = none := by
  cases c with
  | none => rfl
  | some s =>
    cases s with
    | mk i f m t =>
      cases m <;> cases hf : f.isEmpty <;> cases ht : t.isEmpty <;>
        simp only [freshFields, hf, ht, Bool.false_eq_true, ite_false, ite_true] <;> rfl

structure Launch where
  binDir : String
  tool : Bool
  expose : Bool
  session : Option Session
  transport : String
  command : String
  deriving Repr

/-- Local operations either use the tool's explicit env or call getShellEnv
    directly. The env transport additionally sets PI_BASH_COMMAND. -/
def child (e : Env) (s : Launch) : Env :=
  let shell := shellEnv e s.binDir
  let base := if s.tool then toolContext shell s.expose s.session else shell
  if Pure.envTransport s.transport then put base Pure.commandName s.command else base

theorem shell_preserves_token_slot (e : Env) (s : Launch) : (child e s).read Key = e.read Key := by
  have hPath : Key ≠ pathName e.names := Ne.symm (path_distinct _)
  have hCmd : Key ≠ Pure.commandName := by decide
  have hField : Pure.sessionField Key = false := by decide
  have shellRead : (shellEnv e s.binDir).read Key = e.read Key := by simp [shellEnv, put, hPath]
  have contextRead (env : Env) : (toolContext env s.expose s.session).read Key = env.read Key := by
    simp [toolContext, fields_omit_token, strip, hField]
  cases htool : s.tool <;> cases htrans : Pure.envTransport s.transport <;>
    simp [child, htool, htrans, put, hCmd, shellRead, contextRead]

theorem tool_child_session_field (e : Env) (s : Launch) (tool : s.tool = true)
    (k : String) (field : Pure.sessionField k = true) :
    (child e s).read k = (freshFields (if s.expose then s.session else none)).lookup k := by
  have other : k ≠ Pure.commandName := by
    intro h
    subst k
    exact (by decide : Pure.sessionField Pure.commandName ≠ true) field
  cases ht : Pure.envTransport s.transport <;>
    simp [child, ht, tool, put, other, session_field_provenance _ _ _ _ field]

/-- Public mutations represent changes to ordinary non-index POSIX names.
    Child observations and repeated token takes do not mutate other entries. -/
inductive Event where
  | set (key value : String)
  | unset (key : String)
  | take
  | launch (s : Launch)
  | externalEditor

def preserves : Event → Prop
  | .set k _ => k ≠ Key
  | _ => True

def observe (e : Env) : List Event → List Env
  | [] => []
  | .set k v :: tail => observe (put e k v) tail
  | .unset k :: tail => observe (strip e (· == k)) tail
  | .take :: tail => observe (takeToken e).2 tail
  | .launch s :: tail => child e s :: observe e tail
  | .externalEditor :: tail => e :: observe e tail

def offlineWrites (active : Bool) : List Event :=
  if active then [.set Pure.offlineKey0 Pure.offlineValue0, .set Pure.offlineKey1 Pure.offlineValue1] else []

def startupEnv (e : Env) (offline : Bool) : Env :=
  let clean := (takeToken e).2
  if offline then put (put clean Pure.offlineKey0 Pure.offlineValue0) Pure.offlineKey1 Pure.offlineValue1 else clean

theorem startup_to_child_trace (e : Env) (offline : Bool) (es : List Event) :
    observe (startupEnv e offline) es = observe (takeToken e).2 (offlineWrites offline ++ es) := by
  cases offline <;> rfl

theorem all_children_without_token (initial : Env) (events : List Event)
    (safe : ∀ a ∈ events, preserves a) :
    ∀ c ∈ observe (takeToken initial).2 events, c.read Key = none := by
  suffices aux : ∀ (e : Env), e.read Key = none →
      ∀ c ∈ observe e events, c.read Key = none from aux _ (taken_once initial).1
  induction events with
  | nil => simp [observe]
  | cons a es ih =>
    have rest := ih (fun x hx => safe x (List.mem_cons_of_mem _ hx))
    intro e he
    cases a with
    | set k v =>
      have hk : k ≠ Key := safe (.set k v) (by simp)
      exact rest _ (by simp [put, Ne.symm hk, he])
    | unset k => exact rest _ (by simp [strip, he])
    | take => exact rest _ (taken_once e).1
    | externalEditor =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact he
      · exact rest _ he c hc
    | launch s =>
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact (shell_preserves_token_slot e s).trans he
      · exact rest _ he c hc

theorem startup_children_without_token (initial : Env) (offline : Bool) (events : List Event)
    (safe : ∀ a ∈ events, preserves a) :
    ∀ c ∈ observe (startupEnv initial offline) events, c.read Key = none := by
  rw [startup_to_child_trace]
  apply all_children_without_token
  intro a ha
  rcases List.mem_append.mp ha with prior | later
  · cases offline <;> simp [offlineWrites] at prior
    rcases prior with rfl | rfl <;> unfold preserves <;> decide
  · exact safe a later

theorem child_envs_independent {a b : Env} (h : SamePublic a b) (events : List Event) :
    observe (takeToken a).2 events = observe (takeToken b).2 events := by
  rw [same_after_take h]

end HarnessSecurity.PiChildEnv
