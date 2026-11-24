import Model.ServiceLaws
import Model.Sha256
import Model.WireBytes
import Lean.Data.Json

namespace Model.ServiceReplay

open scoped Model.WireBytes

structure Scenario where
  selected : Bool
  replaced : Bool
  replaceFirst : Bool
  first : List UInt8
  second : List UInt8
  replacement : List UInt8
  version : String
  cap : Nat
  deriving Lean.FromJson

def frames (i : Scenario) : List Lean.Json := Id.run do
  let sid := fun b => (⟨if b then "A" else "B"⟩ : SessionId)
  let file : FileRef := ⟨.localDisk,"sample.bin"⟩
  let digest := fun bytes => "sha256-" ++ Sha256.hex bytes
  let mut host := hostJournal.init
  for (owner,blob) in [(true,i.first),(false,i.second)] do
    host := hostJournal.step host ⟨sid owner,.service (.store file (some blob))⟩
    host := hostJournal.step host ⟨sid owner,.service (.publish file)⟩
  let replaceOp : RoutedOp := ⟨sid i.replaced,.service (.store file (some i.replacement))⟩
  let start := fun handle => RoutedOp.mk (sid i.selected)
    (.service (.openFile .owner 0 handle i.cap (some i.version) digest))
  let status := fun s => match (s : SessionState).services.lastOpen with
    | some (.redirect v) => Lean.toJson ("redirect",some v)
    | some (.content _) => Lean.toJson ("ready",(none : Option String))
    | some .tooLarge => Lean.toJson ("tooLarge",(none : Option String))
    | _ => Lean.Json.null
  let read := fun (s : SessionState) n => Lean.toJson ((s.services.transfers n).map Download.bytes)
  if i.replaceFirst then host := hostJournal.step host replaceOp
  host := hostJournal.step host (start 0)
  let opening := status (host (sid i.selected))
  if !i.replaceFirst then host := hostJournal.step host replaceOp
  let held := read (host (sid i.selected)) 0
  host := hostJournal.step host (start 1)
  return [opening,held,status (host (sid i.selected)),read (host (sid i.selected)) 1]

end Model.ServiceReplay
