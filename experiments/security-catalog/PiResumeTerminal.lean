import PiResumePrivacy
import ImageRequest

namespace HarnessSecurity.PiResumePrivacy

/-- Node on a POSIX host. Lean strings represent well-formed Unicode scalars. -/
def reportableText (s : String) : Bool :=
  s.toList.all fun c => c.toNat ≥ 32 && (c.toNat < 127 || c.toNat > 159)

def reportable (c : Command) : Bool :=
  match c.argv with
  | [] => false
  | program :: _ =>
    let bare := !program.isEmpty && !program.startsWith "-" &&
      !program.contains '/' && !program.contains '\\'
    c.argv.length ≤ 64 && (bare || program.startsWith "/") &&
      c.cwd.startsWith "/" && reportableText c.cwd && c.argv.all reportableText

structure Sender where
  pid : Nat
  time : Nat
  token : String

/-- The externally supplied digest maps its UTF-8 input to the hex output.
    The proof quantifies over this function, including Node's SHA-256. -/
def frame (digest : String → String) (s : Sender) (pairs : List String) : String :=
  let body := ":".intercalate (["pid=" ++ toString s.pid, "time=" ++ toString s.time] ++ pairs)
  "\x1b]7577;" ++ body ++ ":mac=" ++ digest (body ++ ":" ++ s.token) ++ "\x1b\\"

def encode (s : String) := ImageRequest.base64 s.toUTF8.data.toList

def sequenceFor (digest : String → String) (s : Sender) (cmd : Option Command) : String := Id.run do
  if let some c := cmd then
    if reportable c then
      let seq := frame digest s ["argv=" ++ ",".intercalate (c.argv.map encode), "cwd=" ++ encode c.cwd]
      if seq.utf8ByteSize ≤ 2048 then return seq
  return frame digest s ["clear=1"]

inductive Action where | report | ifNone | again | clear
  deriving DecidableEq, Repr

/-- Commands from getProgramResumeCommand always have the same two own fields
    in the same order. Their JSON cache keys compare by argv and cwd. -/
def step (digest : String → String) (s : Sender) (cached current : Option Command)
    (action : Action) : Option Command × Option String :=
  let send (cmd : Option Command) := (cmd, some (sequenceFor digest s cmd))
  let skip := (cached, none)
  match action with
  | .report => if current = cached then skip else send current
  | .ifNone => if cached.isNone && current.isSome then send current else skip
  | .again => if current.isSome || cached.isSome then send current else skip
  | .clear => if cached.isSome then send none else skip

structure Tick where
  sender : Sender
  base : Option (List String)
  cwd : String
  sameDir : Bool
  action : Action

/-- Values passed to terminal.write on normally returning callbacks. -/
def writes (digest : String → String) (flags : List String) (cached : Option Command) :
    List Tick → List String
  | [] => []
  | t :: ts =>
    let (next, out) := step digest t.sender cached (command t.base t.cwd t.sameDir flags) t.action
    out.toList ++ writes digest flags next ts

theorem terminal_bytes_independent_of_api_keys (f : Nat → String → String) (raw : List String)
    (digest : String → String) (cached : Option Command) (ticks : List Tick) :
    writes digest (resumeFlags (replaceKeys f raw)) cached ticks =
    writes digest (resumeFlags raw) cached ticks := by
  rw [flags_independent_of_api_keys]

end HarnessSecurity.PiResumePrivacy
