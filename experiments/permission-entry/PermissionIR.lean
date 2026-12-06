namespace PermissionEntry.IR

/-- Values in the permission projection. Strings range over Lean Unicode scalar strings. -/
inductive Value where
  | flag (b : Bool)
  | text (s : String)
  deriving DecidableEq, Repr

def Value.asFlag : Value → Option Bool | .flag b => some b | _ => none
def Value.asText : Value → Option String | .text s => some s | _ => none

@[simp] theorem read_flag (x : Option Bool) : (x.map Value.flag).bind Value.asFlag = x := by cases x <;> rfl
@[simp] theorem read_text (x : Option String) : (x.map Value.text).bind Value.asText = x := by cases x <;> rfl

abbrev Env := List (String × Value)

inductive Expr where
  | literal (v : Value)
  | variable (name : String)
  | strictEq (left right : Expr)
  | neg (e : Expr)
  | choose (test yes no : Expr)

def Expr.eval : Expr → Env → Option Value
  | .literal v, _ => some v
  | .variable name, env => env.lookup name
  | .strictEq a b, env => do
    let x ← a.eval env
    let y ← b.eval env
    return .flag (decide (x = y))
  | .neg e, env => do
    let .flag v ← e.eval env | none
    return .flag (!v)
  | .choose test yes no, env => do
    let .flag b ← test.eval env | none
    if b then yes.eval env else no.eval env

inductive Stmt where
  | skip
  | ret (value : Expr)
  | declare (name : String) (rhs : Expr)
  | seq (first next : Stmt)
  | branch (test : Expr) (yes no : Stmt)
  | block (body : Stmt)

inductive Completion where
  | normal (env : Env)
  | returned (value : Value)

/-- Only normal completion proceeds to the next statement. Leaving a block
    restores the outer bindings, while a return propagates its value. -/
def Stmt.eval : Stmt → Env → Option Completion
  | .skip, env => some (.normal env)
  | .ret value, env => Completion.returned <$> value.eval env
  | .declare name rhs, env => do
    let v ← rhs.eval env
    return .normal ((name,v)::env)
  | .seq first next, env => do
    match ← first.eval env with
    | .returned v => return .returned v
    | .normal e => next.eval e
  | .branch test yes no, env => do
    let .flag b ← test.eval env | none
    if b then yes.eval env else no.eval env
  | .block body, env => do
    match ← body.eval env with
    | .returned v => return .returned v
    | .normal _ => return .normal env

def run (body : Stmt) (inputs : Env) : Option Value := do
  let .returned v ← body.eval inputs | none
  return v

end PermissionEntry.IR
