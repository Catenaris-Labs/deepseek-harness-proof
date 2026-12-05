import Credentials
import LaunchCredentialData
import «LaunchCredentialProgram.types»

namespace HarnessSecurity.LaunchCredentials
open Credentials LaunchCredentialData Pure

abbrev Rows := List (String × Units)

structure File where
  path : String
  rows : Rows
  deriving DecidableEq, Repr

structure Layer where
  source : String
  path : Option String
  rows : Rows
  deriving DecidableEq, Repr

structure Entry where
  source : String
  path : Option String
  value : Units
  deriving DecidableEq, Repr

/-- Object.entries order and JS name normalization are observations at boot.
    Iterating Map.set retains the last case alias for each normalized name. -/
def valueAt (norm : String → String) (rows : Rows) (name : String) :=
  (rows.reverse.find? (fun p => norm p.1 == norm name)).map Prod.snd

def readLayer (norm : String → String) (layers : List Layer) (name source : String) : Option Entry := do
  let l ← layers.reverse.find? (fun l => l.source == source)
  let v ← valueAt norm l.rows name
  return ⟨source,l.path,v⟩

def getFrom (norm : String → String) (layers : List Layer) (name : String) (allowed : List String) :=
  ((order.filter allowed.contains).filterMap (readLayer norm layers name)).head?

theorem value_origin (norm : String → String) (rows : Rows) (name : String) (value : Units)
    (found : valueAt norm rows name = some value) :
    ∃ k, (k,value) ∈ rows ∧ norm k = norm name := by
  obtain ⟨⟨k,v⟩,hit,rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨k,by simpa using List.mem_of_find?_eq_some hit,by simpa using List.find?_some hit⟩

theorem allowed_origin (norm : String → String) (layers : List Layer) (name : String)
    (allowed : List String) (e : Entry) (found : getFrom norm layers name allowed = some e) :
    e.source ∈ allowed ∧ ∃ l ∈ layers, l.source = e.source ∧ l.path = e.path ∧
      ∃ k, (k,e.value) ∈ l.rows ∧ norm k = norm name := by
  have member {xs : List Entry} (he : xs.head? = some e) : e ∈ xs := by
    cases xs <;> simp_all
  unfold getFrom at found
  obtain ⟨src,mem,raw⟩ := List.mem_filterMap.mp (member found)
  unfold readLayer at raw
  obtain ⟨l,hit,h⟩ := Option.bind_eq_some_iff.mp raw
  obtain ⟨v,got,shape⟩ := Option.bind_eq_some_iff.mp h
  change some (Entry.mk src l.path v) = some e at shape
  cases shape
  exact ⟨by simpa using (List.mem_filter.mp mem).2,l,by simpa using List.mem_of_find?_eq_some hit,
    by simpa using List.find?_some hit,rfl,value_origin norm l.rows name v got⟩

def bootstrapOnly (upper : String → String) (name : String) :=
  lcProtected (blockedNames.contains (upper name)) (blockedPrefixes.any ((upper name).startsWith ·))

def homeRoute (upper : String → String) (name : String) :=
  lcHomeRoute (proxyNames.contains (upper name)) (endpointNames.contains name)

def allowedName (upper : String → String) (home : Bool) (name : String) :=
  !bootstrapOnly upper name || (home && homeRoute upper name)

def valid (upper : String → String) (home : Bool) (f : Option File) :=
  f.all fun x => x.rows.all fun p => allowedName upper home p.1

def files (sameDirectory : Bool) (project user : Option File) : List Layer :=
  (project.map (fun f => Layer.mk "project-env" (some f.path) f.rows)).toList ++
  ((if sameDirectory then none else user).map (fun f => Layer.mk "user-env" (some f.path) f.rows)).toList

/-- One value copied to process.env only when its (platform-specific) name is
    still absent. A present empty value remains present. -/
def applyRows (norm : String → String) (initial : Rows) (rows : Rows) :=
  rows.foldl (fun env p => if (valueAt norm env p.1).isSome then env else env ++ [p]) initial

theorem materialized_preserves (norm : String → String) (initial more : Rows) (name : String) (v : Units)
    (present : valueAt norm initial name = some v) :
    valueAt norm (applyRows norm initial more) name = some v := by
  induction more generalizing initial with
  | nil => exact present
  | cons p ps ih =>
    apply ih
    change valueAt norm (if (valueAt norm initial p.1).isSome then initial else initial ++ [p]) name = some v
    split
    · exact present
    · rename_i missing
      have diff : norm p.1 ≠ norm name := by
        intro same
        have eq : valueAt norm initial p.1 = valueAt norm initial name := by simp [valueAt,same]
        simp [eq,present] at missing
      simpa [valueAt,diff] using present

structure Launch where
  ambient : Rows
  snapshot : Option (List Layer)
  deriving Repr, DecidableEq

def boot (upper norm : String → String) (same : Bool) (inherited : Rows) (project user : Option File) :=
  if valid upper same project && (same || valid upper true user) then
    let fs := files same project user
    Launch.mk (applyRows norm inherited (fs.flatMap Layer.rows))
      (some (⟨"process",none,inherited⟩ :: fs))
  else ⟨inherited,none⟩

theorem boot_rejects_atomically (upper norm : String → String) (same : Bool) (inherited : Rows)
    (p u : Option File) (bad : valid upper same p = false ∨ (same = false ∧ valid upper true u = false)) :
    boot upper norm same inherited p u = ⟨inherited,none⟩ := by
  rcases bad with bad | ⟨rfl,bad⟩ <;> simp [boot,bad]

theorem loaded_iff (upper norm : String → String) (same : Bool) (inherited : Rows) (p u : Option File) :
    (boot upper norm same inherited p u).snapshot.isSome = true ↔
      valid upper same p = true ∧ (same = true ∨ valid upper true u = true) := by
  cases same <;> cases h : valid upper _ p <;> cases h' : valid upper true u <;> simp [boot,h,h']

/-- The CLI labels its first file project-env even when cwd equals the
    resolved Harness home. It then validates that file with home rules and
    never reads a second home layer. -/
theorem launching_in_home (upper norm : String → String) (env : Rows) (home : File) (unused : Option File)
    (ok : valid upper true (some home) = true) :
    (boot upper norm true env (some home) unused).snapshot =
      some [⟨"process",none,env⟩,⟨"project-env",some home.path,home.rows⟩] := by
  simp [boot,ok,files]

theorem project_protected_absent (upper norm : String → String) (inherited : Rows) (p : File)
    (u : Option File) (loaded : (boot upper norm false inherited (some p) u).snapshot.isSome = true)
    (name : String) (protectedName : bootstrapOnly upper name = true) :
    ∀ v, (name,v) ∉ p.rows := by
  have validP := ((loaded_iff ..).1 loaded).1
  intro v mem
  have allowed := (List.all_eq_true.mp (show p.rows.all (fun pair => allowedName upper false pair.1) = true from validP)) _ mem
  simp [allowedName,protectedName] at allowed

/-- A protected destination name cannot be obtained from a distinct project
    directory via the launch snapshot. The alias premise connects the platform
    normalization to the same protected-name check used by the boot loader. -/
theorem project_cannot_supply (upper norm : String → String) (inherited : Rows) (p u : Option File)
    (layers : List Layer) (loaded : (boot upper norm false inherited p u).snapshot = some layers)
    (name : String) (aliases : ∀ k, norm k = norm name → bootstrapOnly upper k = true)
    (allowed : List String) (e : Entry) (got : getFrom norm layers name allowed = some e) :
    e.source ≠ "project-env" := by
  obtain ⟨_,l,mem,source,_,k,entry,sameKey⟩ := allowed_origin _ _ _ _ _ got
  have live : (boot upper norm false inherited p u).snapshot.isSome = true := by rw [loaded]; rfl
  obtain ⟨vp,vu⟩ := (loaded_iff ..).1 live
  simp only [Bool.false_eq_true, false_or] at vu
  simp [boot,vp,vu] at loaded
  subst layers
  intro claimed
  rw [claimed] at source
  have projectRow {p u : Option File}
      (m : l ∈ Layer.mk "process" none inherited :: files false p u) :
      ∃ f, p = some f ∧ l = ⟨"project-env",some f.path,f.rows⟩ := by
    cases p <;> cases u <;> simp [files] at * <;> grind
  obtain ⟨f,rfl,rfl⟩ := projectRow mem
  exact project_protected_absent upper norm inherited f u live k (aliases k sameKey) _ entry

private theorem extracted_snapshot (upper norm : String → String) (inherited : Rows) (p u : Option File)
    (layers : List Layer) (loaded : (boot upper norm false inherited p u).snapshot = some layers) :
    layers = ⟨"process",none,inherited⟩ :: files false p u := by
  unfold boot at loaded
  split at loaded <;> simp_all

private theorem protected_project_read (upper norm : String → String) (inherited : Rows) (p u : Option File)
    (layers : List Layer) (loaded : (boot upper norm false inherited p u).snapshot = some layers)
    (name : String) (aliases : ∀ k, norm k = norm name → bootstrapOnly upper k = true) :
    readLayer norm layers name "project-env" = none := by
  cases hit : readLayer norm layers name "project-env" with
  | none => rfl
  | some e =>
    have selected : getFrom norm layers name ["project-env"] = some e := by
      simp [getFrom,order,hit]
    have tag : e.source = "project-env" := by
      obtain ⟨mem,_⟩ := allowed_origin _ _ _ _ _ selected
      simpa using mem
    exact False.elim (project_cannot_supply _ _ _ _ _ _ loaded name aliases _ _ selected tag)

private theorem bind_some_map (x : Option α) (f : α → β) : (x.bind fun v => some (f v)) = x.map f := by
  cases x <;> rfl

private theorem process_lookup (norm : String → String) (inherited : Rows) (p u : Option File) (name : String) :
    readLayer norm (⟨"process",none,inherited⟩ :: files false p u) name "process" =
    (valueAt norm inherited name).map (fun v => ⟨"process",none,v⟩) := by
  cases p <;> cases u <;> simp [readLayer,files,List.find?,bind_some_map]

private theorem home_lookup (norm : String → String) (inherited : Rows) (p u : Option File) (name : String) :
    readLayer norm (⟨"process",none,inherited⟩ :: files false p u) name "user-env" =
      (u.bind fun f => (valueAt norm f.rows name).map fun v => ⟨"user-env",some f.path,v⟩) := by
  cases p <;> cases u <;> simp [readLayer,files,List.find?,bind_some_map]

/-- If both launches succeed, changes in a distinct project directory
    cannot change a protected lookup, including its value, source or path.
    A prohibited project entry can instead reject startup. -/
theorem protected_lookup_independent (upper norm : String → String) (inherited : Rows)
    (left right home : Option File) (ls rs : List Layer)
    (hl : (boot upper norm false inherited left home).snapshot = some ls)
    (hr : (boot upper norm false inherited right home).snapshot = some rs) (name : String)
    (aliases : ∀ k, norm k = norm name → bootstrapOnly upper k = true) :
    getFrom norm ls name order = getFrom norm rs name order := by
  have lp := protected_project_read _ _ _ _ _ _ hl name aliases
  have rp := protected_project_read _ _ _ _ _ _ hr name aliases
  rw [extracted_snapshot _ _ _ _ _ _ hl] at lp ⊢
  rw [extracted_snapshot _ _ _ _ _ _ hr] at rp ⊢
  simp [getFrom,order,List.findSome?,lp,rp,process_lookup,home_lookup]

theorem endpoint_protected (upper : String → String) (name : String)
    (endpoint : upper name ∈ endpointNames) : bootstrapOnly upper name = true := by
  have all : ∀ k ∈ endpointNames, k ∈ blockedNames := by decide
  simp [bootstrapOnly,lcProtected,all _ endpoint]

def textUnits (s : String) : Units := s.toList.map Char.toNat

def searchBase (norm : String → String) (layers : List Layer) (configured : Option Units) :=
  (configured.orElse fun _ => (getFrom norm layers searchKey order).map Entry.value).getD (textUnits searchDefault)

/-- The unconnected account service validates a nonempty override with the
    host URL parser. A rejected URL is an unresolved deployment. -/
def unconnectedBase (norm : String → String) (layers : List Layer) (apiKey : Bool) (validURL : Units → Bool) :
    Option Units := Id.run do
  if apiKey then return some (textUnits accountDefault)
  match (getFrom norm layers accountKey order).map Entry.value with
  | none | some [] => return some (textUnits accountDefault)
  | some v => return if validURL v then some v else none

/-- Explicit search configuration and URL observations are kept fixed. This
    covers the actual consumers' selection of base URLs; sockets and DNS lie
    beyond this boundary. -/
theorem destinations_independent (upper norm : String → String) (inherited : Rows) (left right home : Option File)
    (ls rs : List Layer) (hl : (boot upper norm false inherited left home).snapshot = some ls)
    (hr : (boot upper norm false inherited right home).snapshot = some rs)
    (fold : ∀ name k, name ∈ endpointNames → norm k = norm name → upper k = name)
    (cfg : Option Units) (apiKey : Bool) (urlOK : Units → Bool) :
    searchBase norm ls cfg = searchBase norm rs cfg ∧ unconnectedBase norm ls apiKey urlOK = unconnectedBase norm rs apiKey urlOK := by
  have protect (name : String) (member : name ∈ endpointNames) :
      getFrom norm ls name order = getFrom norm rs name order := by
    apply protected_lookup_independent _ _ _ _ _ _ _ _ hl hr
    intro k equal
    exact endpoint_protected upper k (by rw [fold name k member equal]; exact member)
  exact ⟨by simp only [searchBase,protect searchKey (by decide)],
    by simp only [unconnectedBase,protect accountKey (by decide)]⟩

theorem platform_destinations (upper : String → String) (windows : Bool)
    (ascii : ∀ n ∈ endpointNames, upper n = n) (inherited : Rows) (left right home : Option File)
    (ls rs : List Layer) (cfg : Option Units) (apiKey : Bool) (urlOK : Units → Bool) :
    let norm := if windows then upper else id
    (boot upper norm false inherited left home).snapshot = some ls →
    (boot upper norm false inherited right home).snapshot = some rs →
    searchBase norm ls cfg = searchBase norm rs cfg ∧ unconnectedBase norm ls apiKey urlOK = unconnectedBase norm rs apiKey urlOK := by
  intro norm hl hr
  apply destinations_independent _ _ _ _ _ _ _ _ hl hr
  intro name k member equal
  cases windows <;> simp_all [norm,ascii name member]

def nonempty (e : Option Entry) :=
  if lcNonempty e.isSome (e.any fun x => !x.value.isEmpty) then e else none

def inputs (norm : String → String) (layers : List Layer) (managed : Rows) (ref : String) : StoreEntry :=
  ⟨valueAt id managed ref, (nonempty (getFrom norm layers ref inheritedSources)).map Entry.value,
   (nonempty (getFrom norm layers ref dotenvSources)).map (fun e => (e.source,e.value))⟩

def resolve (e : StoreEntry) : Option (String × Units) :=
  match e.stored with
  | some v => some ("file",v)
  | none => match e.inherited with
    | some v => some ("env",v)
    | none => e.fallback

private theorem nonempty_some (x : Option Entry) (e : Entry) (found : nonempty x = some e) :
    x = some e ∧ e.value ≠ [] := by
  cases x with
  | none => simp [nonempty,lcNonempty] at found
  | some candidate =>
    by_cases empty : candidate.value = [] <;> simp [nonempty,lcNonempty,empty] at found
    subst e
    exact ⟨rfl,empty⟩

/-- Every resolved secret has a matching name and value in the managed file
    or a source layer eligible for this lookup. Only managed keys use exact
    spelling on both platforms. -/
theorem resolved_origin (norm : String → String) (layers : List Layer) (managed : Rows) (ref src : String)
    (v : Units) (found : resolve (inputs norm layers managed ref) = some (src,v)) :
    (src = "file" ∧ (ref,v) ∈ managed) ∨
      ∃ l ∈ layers, v ≠ [] ∧ ((src = "env" ∧ l.source = "process") ∨
        (src = l.source ∧ l.source ∈ dotenvSources)) ∧ ∃ k, (k,v) ∈ l.rows ∧ norm k = norm ref := by
  cases file : valueAt id managed ref with
  | some val =>
    obtain ⟨k,mem,eq⟩ := value_origin id managed ref val file
    simp [resolve,inputs,file] at found
    obtain ⟨rfl,rfl⟩ := found
    change k = ref at eq
    subst k
    exact Or.inl ⟨rfl,mem⟩
  | none =>
    cases proc : nonempty (getFrom norm layers ref inheritedSources) with
    | some hit =>
      obtain ⟨lookup,nonzero⟩ := nonempty_some _ _ proc
      obtain ⟨tag,l,mem,ls,_,origin⟩ := allowed_origin _ _ _ _ _ lookup
      simp [resolve,inputs,file,proc] at found
      obtain ⟨rfl,rfl⟩ := found
      exact Or.inr ⟨l,mem,nonzero,Or.inl ⟨rfl,by simpa [inheritedSources,← ls] using tag⟩,origin⟩
    | none =>
      cases fallback : nonempty (getFrom norm layers ref dotenvSources) with
      | none => simp [resolve,inputs,file,proc,fallback] at found
      | some hit =>
        obtain ⟨lookup,nonzero⟩ := nonempty_some _ _ fallback
        obtain ⟨tag,l,mem,ls,_,origin⟩ := allowed_origin _ _ _ _ _ lookup
        simp [resolve,inputs,file,proc,fallback] at found
        obtain ⟨rfl,rfl⟩ := found
        exact Or.inr ⟨l,mem,nonzero,Or.inr ⟨ls.symm,ls.symm ▸ tag⟩,origin⟩

theorem file_wins (norm : String → String) (layers : List Layer) (managed : Rows) (ref : String) (v : Units)
    (stored : valueAt id managed ref = some v) :
    resolve (inputs norm layers managed ref) = some ("file",v) ∧
    describe (inputs norm layers managed ref) = ⟨true,some "file",true,some (preview v)⟩ := by
  simp [inputs,resolve,describe,stored]

theorem describe_matches_resolve (e : StoreEntry) :
    (describe e).source = (resolve e).map Prod.fst ∧
      (describe e).configured = (resolve e).isSome ∧ (describe e).preview = e.stored.map preview := by
  rcases e with ⟨(_|s),(_|v),(_|⟨src,w⟩)⟩ <;> simp [describe,resolve]

theorem inherited_view (norm : String → String) (layers : List Layer) (managed : Rows) (ref : String)
    (missing : valueAt id managed ref = none) (proc : Entry)
    (present : getFrom norm layers ref inheritedSources = some proc) (ne : proc.value ≠ []) :
    let e := inputs norm layers managed ref
    resolve e = some ("env",proc.value) ∧ describe e = ⟨true,some "env",true,none⟩ := by
  simp [inputs,resolve,describe,missing,present,nonempty,lcNonempty,ne]

theorem dotenv_order (norm : String → String) (layers : List Layer) (ref : String) :
    getFrom norm layers ref dotenvSources =
      (readLayer norm layers ref "project-env").orElse (fun _ => readLayer norm layers ref "user-env") := by
  cases p : readLayer norm layers ref "project-env" <;> cases u : readLayer norm layers ref "user-env" <;>
    simp [getFrom,order,dotenvSources,p,u]

theorem empty_project_masks_home (norm : String → String) (layers : List Layer) (managed : Rows) (ref : String)
    (noFile : valueAt id managed ref = none) (noProc : nonempty (getFrom norm layers ref inheritedSources) = none)
    (path : Option String) (project : readLayer norm layers ref "project-env" = some ⟨"project-env",path,[]⟩) :
    resolve (inputs norm layers managed ref) = none ∧
      describe (inputs norm layers managed ref) = ⟨false,none,true,none⟩ := by
  simp only [inputs,noFile,noProc,dotenv_order,project]
  exact ⟨rfl,rfl⟩

theorem dotenv_view (norm : String → String) (layers : List Layer) (managed : Rows) (ref : String)
    (noFile : valueAt id managed ref = none) (noProc : nonempty (getFrom norm layers ref inheritedSources) = none)
    (hit : Entry) (present : getFrom norm layers ref dotenvSources = some hit) (usable : hit.value ≠ []) :
    resolve (inputs norm layers managed ref) = some (hit.source,hit.value) ∧
    describe (inputs norm layers managed ref) = ⟨true,some hit.source,true,none⟩ := by
  simp only [inputs,noFile,noProc,present]
  simp [resolve,describe,nonempty,lcNonempty,usable]

theorem fallback_view_private (a b : StoreEntry) (noFileA : a.stored = none) (noFileB : b.stored = none)
    (sameSource : (resolve a).map Prod.fst = (resolve b).map Prod.fst) : describe a = describe b := by
  rcases a with ⟨(_|s),(_|v),(_|⟨src,w⟩)⟩ <;>
    rcases b with ⟨(_|t),(_|v'),(_|⟨src',w'⟩)⟩ <;> simp_all [describe,resolve]

theorem public_description (refs : List String) (norm : String → String) (l r : Nat → List Layer)
    (p q : Nat → Rows) (pub : ∀ ki ∈ refs.zipIdx,
      publicInput (inputs norm (l ki.2) (p ki.2) ki.1) = publicInput (inputs norm (r ki.2) (q ki.2) ki.1)) :
    response refs (fun i => inputs norm (l i) (p i)) = response refs (fun i => inputs norm (r i) (q i)) :=
  describe_noninterference _ _ _ pub

end HarnessSecurity.LaunchCredentials
