import BatchAdmission
namespace HarnessSecurity.BatchAdmissionFixtures
open BatchAdmission Pure

/-- Independently supplied host inputs for both runtimes. The first mode read
    of wobble returns exclusive, later reads use the configured mode. -/
structure Scenario where
  modes : List String
  kinds : List String
  limit : Nat
  lastFirst : Bool
  alreadyAborted : Bool
  wobble : Option Nat
  abortPrepare : Option Nat
  abortWinner : Option Nat
  fault : String
  target : Nat

def sample (p : Scenario) (s : State) (reads : List Nat) : Tick × Option Nat :=
  let n := p.modes.length
  let mode := fun i => if p.fault = "classify" && i = p.target then none else
    some (if p.wobble = some i && !reads.contains i then "exclusive" else p.modes[i]?.getD "parallel")
  let stopAt := fun (i : Nat) => p.abortPrepare.any (· < i)
  let good := fun stage i => !(p.fault = stage && p.target = i)
  match s with
  | .choose b => (⟨mode b,p.limit,p.alreadyAborted || stopAt b,true,none,0,true⟩, if b < n then some b else none)
  | .fill g =>
    let i := position g
    let recheck := baMayStart g.aborted g.index g.width g.flights.length g.limit && baReclassify g.index g.mode
    (⟨mode i,p.limit,false,good "start" i,none,0,true⟩,if recheck then some i else none)
  | .preparing g =>
    let i := position g
    let ok := good "prepare" i && good "duringPrepare" i
    (⟨none,p.limit,false,true,if ok then p.kinds[i]? else none,0,true⟩,none)
  | .afterStart g =>
    let i := position g - 1
    let immediateResult := p.kinds[i]? != some "dispatch"
    (⟨none,p.limit,stopAt (position g),!immediateResult || good "commit" i,none,0,true⟩,none)
  | .race g =>
    let winner := (if p.lastFirst then g.flights.getLast? else g.flights.head?).getD 0
    let i := g.base+winner
    (⟨none,p.limit,p.abortWinner = some i,good "reject" i && good "commit" i,none,winner,true⟩,none)
  | .skipping _ i => (⟨none,p.limit,false,good "skip" i,none,0,true⟩,none)
  | _ => ({},none)

def render : Event → String
  | .prepare i => "prepare:" ++ toString i
  | .dispatch i => "dispatch:" ++ toString i
  | .skip i => "skip:" ++ toString i

private def report (s : State) (events : List Event) (reads : List Nat) :=
  let status := match s with | .done _ => "done" | .failed _ | .skipFailed _ _ => "failed" | _ => "unfinished"
  #[status,toString (frontier s)] ++ (reads.map (fun i => "mode:" ++ toString i)).toArray ++ (events.map render).toArray

private def drive (p : Scenario) : Nat → State → List Nat → List Tick × List Nat
  | 0,_,reads => ([],reads)
  | fuel+1,s,reads => match s with
    | .done _ | .failed _ | .skipFailed _ _ => ([],reads)
    | _ =>
      let (input,q) := sample p s reads
      let (later,allReads) := drive p fuel (step p.modes.length s input).1 (reads ++ q.toList)
      (input::later,allReads)

def tape (p : Scenario) := drive p (20*(p.modes.length+1)) (.choose 0) []

def observe (p : Scenario) :=
  let (inputs,reads) := tape p
  let (s,events) := run p.modes.length (.choose 0) inputs
  report s events reads

end HarnessSecurity.BatchAdmissionFixtures
