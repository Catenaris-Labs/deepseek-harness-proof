import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command

/-- Audit compiled declarations, including lemmas and private dependencies.
    External libraries enter the trusted base only through axioms reachable
    from a checked declaration. -/
elab "#audit_modules " modules:ident+ : command => do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  for mod in modules do
    let moduleName := mod.getId
    let some index := env.getModuleIdx? moduleName
      | throwErrorAt mod "missing compiled module {moduleName}"
    -- LemmaScript emits flat module names such as «PermissionProgram.def».
    -- A translated module can contain executable definitions and no theorem.
    let generated := match moduleName with
      | .str _ s => s.endsWith ".types" || s.endsWith ".def"
      | _ => false
    let mut count := 0
    let mut definitions := 0
    for name in env.header.moduleData[index.toNat]!.constNames do
      let some info := env.find? name
        | throwErrorAt mod "missing declaration {name} in {moduleName}"
      let checkBody := generated && (info matches .defnInfo _ | .opaqueInfo _)
      if info.isTheorem || (info matches .axiomInfo _) || checkBody then
        let axioms ← liftCoreM (collectAxioms name)
        let unsupported := axioms.filter fun ax => !allowed.contains ax
        unless unsupported.isEmpty do
          throwErrorAt mod "{name} in {moduleName} depends on unapproved axioms {unsupported}"
        if checkBody then definitions := definitions + 1 else count := count + 1
    logInfo m!"{moduleName}: audited {count} compiled theorem and axiom declarations"
    if generated then logInfo m!"{moduleName}: audited {definitions} generated definitions"
    total := total + count + definitions
  if total == 0 then throwError "no compiled declarations to audit"
  logInfo m!"Audited {total} declarations in {modules.size} modules"
