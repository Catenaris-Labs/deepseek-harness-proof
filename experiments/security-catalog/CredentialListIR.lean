namespace HarnessSecurity.CredentialListIR

inductive Source where
  | localMap | piLoad | piLatest
  deriving DecidableEq, Repr

inductive Field where
  | key | parsedKey | property (name : String)
  deriving Repr

abbrev Fields := List (String × Field)
abbrev Rows := List (String × String)
abbrev ObjectRow := List (String × String)
abbrev Output := List ObjectRow
abbrev HiddenFields := String → String → String

inductive Stage where
  | entry | records | listed

def Value : Stage → Type
  | .entry => Unit
  | .records => Source × Rows
  | .listed => Output

/-- Each stage carries the one live JS value. A guard preserves that value. -/
inductive Program : Stage → Type where
  | guardSignal (next : Program s) : Program s
  | read (source : Source) (next : Program .records) : Program .entry
  | project (fields : Fields) (next : Program .listed) : Program .records
  | resolve (next : Program .listed) : Program .listed
  | finish : Program .listed

structure Method where
  asyncDecl : Bool
  body : Program .entry

structure Host where
  /-- Native Map iteration order or ordinary Object.entries order, including
      integer-index ordering. A failed Pi load supplies its rejection reason. -/
  read : Source → Except String Rows
  parseKey : String → Except String String
  hasSignal : Bool

inductive Event where
  | guardSignal | read (source : Source) | resolve
  deriving BEq, Repr

inductive Outcome where
  | fulfilled (rows : Output) | rejected (message : String) | threw (message : String)
  deriving BEq, Repr

structure Observation where
  trace : List Event
  outcome : Outcome
  deriving BEq, Repr

def Source.tagField : Source → String
  | .localMap => "kind"
  | .piLoad | .piLatest => "type"

def column (host : Host) (hidden : HiddenFields) (src : Source) (row : String × String) :
    Field → Except String String
  | .key => .ok row.1
  | .parsedKey => host.parseKey row.1
  | .property name => .ok (if name = src.tagField then row.2 else hidden row.1 name)

def projectRows (host : Host) (hidden : HiddenFields) (src : Source) (rows : Rows) (fields : Fields) :
    Except String Output :=
  rows.mapM fun row => fields.mapM fun (label, field) => do
    return (label, ← column host hidden src row field)

def emit (e : Event) (o : Observation) : Observation := {o with trace := e :: o.trace}

def failed (asyncDecl : Bool) (message : String) : Observation :=
  ⟨[], if asyncDecl then .rejected message else .threw message⟩

def run (host : Host) (hidden : HiddenFields) (asyncDecl : Bool) :
    {s : Stage} → Program s → Value s → List (Option String) → Observation
  | _, .guardSignal next, value, guards =>
    if host.hasSignal then emit .guardSignal <| match guards with
      | some err :: _ => failed asyncDecl err
      | _ => run host hidden asyncDecl next value guards.tail
    else run host hidden asyncDecl next value guards
  | _, .read src next, _, guards => emit (.read src) <| match host.read src with
    | .error err => failed asyncDecl err
    | .ok rows => run host hidden asyncDecl next (src, rows) guards
  | _, .project fields next, (src, rows), guards =>
    match projectRows host hidden src rows fields with
    | .error err => failed asyncDecl err
    | .ok result => run host hidden asyncDecl next result guards
  | _, .resolve next, rows, guards => emit .resolve (run host hidden asyncDecl next rows guards)
  | _, .finish, rows, _ => ⟨[], .fulfilled rows⟩

def Method.observe (method : Method) (host : Host) (hidden : HiddenFields)
    (guards : List (Option String)) := run host hidden method.asyncDecl method.body () guards

end HarnessSecurity.CredentialListIR
