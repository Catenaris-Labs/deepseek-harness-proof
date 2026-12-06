import «PiResumeProgram.types»

namespace HarnessSecurity.PiResumePrivacy

/-- Called only when a following token exists. The source distinguishes values
    consumed unconditionally from optional arguments with lookahead. -/
def takes (arg next : String) : Bool :=
  match Pure.resumeKind arg with
  | "pair" => true
  | "nonDash" => !next.startsWith "-"
  | "word" => !next.startsWith "-" && !next.startsWith "@"
  | "message" => !next.startsWith "@" && (!next.startsWith "-" || next.startsWith "---")
  | "other" => arg.startsWith "--" && !arg.contains '=' && !next.startsWith "-" && !next.startsWith "@"
  | _ => false

def capture (arg : String) (values : List String) : List String :=
  if Pure.resumeAllowed arg then arg :: values else []

def flagsFrom (arg : String) : List String → List String
  | [] => capture arg []
  | next :: tail =>
    if arg = "--" then [] else
    if takes arg next then capture arg [next] ++
      (match tail with | [] => [] | h :: t => flagsFrom h t)
    else capture arg [] ++ flagsFrom next tail

def resumeFlags : List String → List String
  | [] => []
  | h :: t => flagsFrom h t

/-- Rewrite only values consumed by the credential branch. A token consumed
    as another flag's argument is data, even when spelled "--api-key". The
    suffix length distinguishes separate occurrences with identical old values. -/
def replaceTail (f : Nat → String → String) (arg : String) : List String → List String
  | [] => []
  | next :: tail =>
    if arg = "--" then next :: tail else
    if takes arg next then
      (if arg = "--api-key" then f tail.length next else next) ::
        (match tail with | [] => [] | h :: t => h :: replaceTail f h t)
    else next :: replaceTail f next tail

def replaceKeys (f : Nat → String → String) : List String → List String
  | [] => []
  | h :: t => h :: replaceTail f h t

private theorem key_takes (s : String) : takes "--api-key" s = true := by rfl
private theorem key_hidden (v : List String) : capture "--api-key" v = [] := by rfl

private theorem flagsFrom_replace (f : Nat → String → String) (arg : String) (xs : List String) :
    flagsFrom arg (replaceTail f arg xs) = flagsFrom arg xs := by
  cases xs with
  | nil => rfl
  | cons b bs =>
    by_cases stop : arg = "--"
    · subst arg
      cases bs <;> rfl
    by_cases take : takes arg b = true
    · by_cases key : arg = "--api-key"
      · subst arg
        cases bs with
        | nil => simp [flagsFrom, replaceTail, key_takes, key_hidden]
        | cons c cs =>
          simp [flagsFrom, replaceTail, key_takes, key_hidden, flagsFrom_replace f c cs]
      · cases bs with
        | nil => simp [flagsFrom, replaceTail, stop, take, key]
        | cons c cs =>
          simp [flagsFrom, replaceTail, stop, take, key, flagsFrom_replace f c cs]
    · cases bs with
      | nil => simp [flagsFrom, replaceTail, stop, take]
      | cons c cs =>
        rw [replaceTail.eq_def]
        simp only [stop, take, Bool.false_eq_true, ite_false]
        rw [flagsFrom.eq_def, flagsFrom.eq_def (arg := arg) (b :: c :: cs)]
        simp only [stop, take, Bool.false_eq_true, ite_false, flagsFrom_replace f b (c :: cs)]
termination_by xs.length

theorem flags_independent_of_api_keys (f : Nat → String → String) (raw : List String) :
    resumeFlags (replaceKeys f raw) = resumeFlags raw := by
  cases raw with
  | nil => rfl
  | cons h t => exact flagsFrom_replace f h t

structure Command where
  argv : List String
  cwd : String
  deriving DecidableEq, Repr, BEq

/-- Host results read by getResumeArgs. agentDir is present when the default
    directory was overridden, and already contains the resolved path. -/
structure Session where
  persisted : Bool
  file : String
  existsOnDisk : Bool
  agentDir : Option String
  customSessionDir : String
  inSessionDir : Bool
  sessionId : String
  deriving Repr

def baseArgs (program : String) (s : Session) : Option (List String) :=
  if !s.persisted || s.file.isEmpty || !s.existsOnDisk then none else
    let agent := s.agentDir.toList.flatMap fun dir => ["--agent-dir", dir]
    let custom := if s.customSessionDir.isEmpty then [] else ["--session-dir", s.customSessionDir]
    some ([program] ++ agent ++ custom ++ ["--session", if s.inSessionDir then s.sessionId else s.file])

/-- base is the result of getResumeArgs, sameDir is the host pathsEqual result. -/
def command (base : Option (List String)) (cwd : String) (sameDir : Bool)
    (flags : List String) : Option Command := do
  let argv ← base
  if !flags.isEmpty && !sameDir then none else some ⟨argv ++ flags, cwd⟩

theorem command_keeps_order (base : List String) (cwd : String) (flags : List String) :
    command (some base) cwd true flags = some ⟨base ++ flags, cwd⟩ := by simp [command]

theorem suppress_on_dir_change (base : Option (List String)) (cwd flag : String) (rest : List String) :
    command base cwd false (flag :: rest) = none := by cases base <;> rfl

end HarnessSecurity.PiResumePrivacy
