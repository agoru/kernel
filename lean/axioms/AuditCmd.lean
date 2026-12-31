module

public meta import Lean
open Lean Meta Elab Command

/-! The audit of check.sh, after the build: for every constant of the article's modules, the axioms it depends on
(`collectAxioms`), and for every theorem the recursors it names. It fails on an axiom or on a theorem that names a
recursor (`rec`, `recOn`, `casesOn`, `brecOn`); the recursor test reads theorems only, not definitions. It fails too
when a module it is asked to read is not imported. This file and the files that
use it import Lean; the modules they read do not. -/

/-- The constants that the data of the modules lists, from the first of `mods` in import order on, each once, with their
declarations. Lean files a constant under the first module whose data lists it, so a constant filed under one of `mods`
is among these. The loop below keeps a constant only when Lean files it under one of `mods`. -/
meta def modConsts (env : Environment) (mods : Array Name) : Array (Name × ConstantInfo) := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array (Name × ConstantInfo) := #[]
  let mut reading := false
  for i in [0:env.header.moduleData.size] do
    if mods.contains env.header.moduleNames[i]! then reading := true
    if reading then
      for n in env.header.moduleData[i]!.constNames do
        unless seen.contains n do
          seen := seen.insert n
          if let some ci := env.constants.find? n then out := out.push (n, ci)
  return out

elab "#audit " mods:ident* : command => do
  let env ← getEnv
  let modNames := mods.map (·.getId)
  for m in modNames do
    unless env.header.moduleNames.contains m do
      throwError m!"audit: the module {m} is not imported, so none of its constants would be read"
  let mut nAx := 0
  let mut nRec := 0
  let mut nDecl := 0
  for (n, ci) in modConsts env modNames do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless modNames.contains m do continue
    nDecl := nDecl + 1
    if ci matches .axiomInfo _ then
      logInfo m!"AXIOM DECLARED: {n} in {m}"; nAx := nAx + 1
    let axs ← liftCoreM (collectAxioms n)
    if axs.size > 0 then
      logInfo m!"AXIOM USED: {n} depends on {axs}"; nAx := nAx + 1
    if let .thmInfo t := ci then
      for c in t.value.getUsedConstants ++ t.type.getUsedConstants do
        let s := c.toString
        if s.endsWith ".rec" || s.endsWith ".recOn" || s.endsWith ".casesOn" || s.endsWith ".brecOn" then
          logInfo m!"RECURSOR: theorem {n} names {c}"; nRec := nRec + 1
  if nAx + nRec > 0 then
    throwError m!"audit of {modNames} failed: {nAx} axioms, {nRec} recursors named by theorems"
  logInfo m!"audit {modNames}: {nDecl} constants, no axiom, no recursor named by a theorem"
