import Model.Session
import Model.WireBytes


namespace Model.DescriptorIO

open scoped Model.WireBytes

/-- One already-open regular file and one established TCP stream. Replacement
    installs a fresh inode at the path. Overwriting keeps the path's inode. -/
structure State where
  held : List UInt8 := [65]
  path : List UInt8 := [65]
  sameInode : Bool := true
  captured : Option (List UInt8) := none
  received : List UInt8 := []
  eof : Bool := false
  deriving Lean.ToJson

inductive DescriptorOp | replace (bytes : List UInt8) | overwrite (bytes : List UInt8) | capture | sendHeld | sendPath | shutdown
  deriving Lean.FromJson

def append (s : State) (bytes : List UInt8) : State :=
  if s.eof then s else {s with received := s.received ++ bytes}

def step (s : State) : DescriptorOp → State
  | .replace bytes => {s with path := bytes, sameInode := false}
  | .overwrite bytes => {s with path := bytes, held := if s.sameInode then bytes else s.held}
  | .capture => {s with captured := some s.path}
  | .sendHeld => append s s.held
  | .sendPath => append s s.path
  | .shutdown => {s with eof := true}

def machine : Smh.Machine State DescriptorOp := ⟨{},step⟩

def transferView (s : State) : TransferState :=
  ⟨s.path,s.captured.map (fun v => (none,v))⟩

def frames (ops : List DescriptorOp) := machine.replay step ops

end Model.DescriptorIO
