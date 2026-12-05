namespace HarnessSecurity.JournalIO

inductive Op
  | encode | openAppend | stat | write | syncAppend | closeAppend
  | openRepair | truncate | syncRepair | closeRepair
  deriving DecidableEq, BEq, Repr

/-- A single writer holds the exclusive lease. The original file is a fixed
prefix. Only bytes appended in this attempt can be removed by rollback. -/
structure State where
  suffix : ByteArray := ByteArray.empty
  closed : Bool := false
  errors : List Op := []
  calls : List Op := []
  deriving BEq

abbrev Program := State → State

def seq (first second : Program) : Program := fun s =>
  let t := first s
  if t.errors.isEmpty then second t else t

def throwing (errors : List Op) : Program := fun s => {s with errors}

def catching (body : Program) (handler : List Op → Program) : Program := fun s =>
  let t := body s
  if t.errors.isEmpty then t else handler t.errors {t with errors := []}

/-- A failing finally replaces the pending JS exception. -/
def finishing (body cleanup : Program) : Program := fun s =>
  let t := body s
  let u := cleanup {t with errors := []}
  if u.errors.isEmpty then {u with errors := t.errors} else u

/-- The write failure can leave any prefix of its input. The truncate failure
can be observed before or after the requested truncation. Closing is attempted
at most once for the append handle, even when close rejects. -/
structure Schedule where
  fails : Op → Bool := fun _ => false
  written : Nat := 0
  truncatedOnError : Bool := false

def invoke (p : Schedule) (data : ByteArray) (op : Op) : Program := fun s =>
  if op == .closeAppend && s.closed then s else
  let failed := p.fails op
  let suffix := match op with
    | .write => if failed then data.extract 0 p.written else data
    | .truncate => if !failed || p.truncatedOnError then ByteArray.empty else s.suffix
    | _ => s.suffix
  {suffix, closed := s.closed || op == .closeAppend,
   errors := if failed then [op] else [], calls := s.calls ++ [op]}

end HarnessSecurity.JournalIO
