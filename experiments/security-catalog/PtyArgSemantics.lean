import PtyLaunchSource

namespace HarnessSecurity.PtyArgSemantics
open PtyLaunchSource

/-- Control and primitive operations used by the complete body of spawnArgv.
    Arrays are ordinary arrays of strings, and the execution policy is a
    plain record. A host rejection has no returned argv. -/
inductive Stmt where
  | shellVector
  | ifMode (value : String) (yes : Stmt)
  | returnVector
  | lookupSandbox (key : String)
  | ifMissing (yes : Stmt)
  | fail (code : String)
  | awaitConfinement
  deriving DecidableEq, Repr

inductive Event where
  | get (key : String)
  | confine (argv : List String) (policy : Policy) (signal : Nat)
  deriving DecidableEq, Repr

inductive Outcome where
  | returned (argv : List String)
  | threw (code : String)
  | hostFailed
  | unfinished
  deriving DecidableEq, Repr

def Outcome.value : Outcome → Option (List String)
  | .returned argv => some argv
  | _ => none

abbrev Sandbox := List String → Policy → Nat → Option (List String)

structure Env where
  exe : String
  args : List String
  policy : Policy
  signal : Nat
  get : String → Option Sandbox

structure State where
  argv : List String := []
  provider : Option Sandbox := none
  events : List Event := []
  done : Option Outcome := none

def evalStmt (env : Env) (s : State) : Stmt → State
  | .shellVector => {s with argv := env.exe :: env.args}
  | .ifMode value yes => if env.policy.mode = value then evalStmt env s yes else s
  | .returnVector => {s with done := some (.returned s.argv)}
  | .lookupSandbox key => {s with provider := env.get key, events := s.events ++ [.get key]}
  | .ifMissing yes => if s.provider.isNone then evalStmt env s yes else s
  | .fail code => {s with done := some (.threw code)}
  | .awaitConfinement =>
    match s.provider with
    | none => {s with done := some .hostFailed}
    | some sandbox =>
      let result := sandbox s.argv env.policy env.signal
      {s with
        events := s.events ++ [.confine s.argv env.policy env.signal]
        done := some ((result.map Outcome.returned).getD .hostFailed)}

def run (env : Env) (program : List Stmt) : List Event × Outcome :=
  let final := program.foldl (fun s stmt => if s.done.isSome then s else evalStmt env s stmt) {}
  (final.events,final.done.getD .unfinished)
end HarnessSecurity.PtyArgSemantics
