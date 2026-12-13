module

public meta import Lean
open Lean Meta Elab Command

/-! The audit of check.sh, after the build: for every constant of the article's modules, the axioms it depends on
(`collectAxioms`), and for every theorem the recursors it names. It fails on an axiom or on a theorem that names a
recursor (`rec`, `recOn`, `casesOn`, `brecOn`); the recursor test reads theorems only, not definitions. It fails too
when a module it is asked to read is not imported. This file and
the two that use it import Lean; the modules they read do not. -/

elab "#audit " mods:ident* : command => do
  let env ← getEnv
  let modNames := mods.map (·.getId)
  for m in modNames do
    unless env.header.moduleNames.contains m do
      throwError m!"audit: the module {m} is not imported, so none of its constants would be read"
  let mut nAx := 0
  let mut nRec := 0
  let mut nDecl := 0
  for (n, ci) in env.constants.toList do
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

/-- the audit of the bridge: every constant depends on no axiom; the bridge may name recursors -/
elab "#auditBridge " mods:ident* : command => do
  let env ← getEnv
  let modNames := mods.map (·.getId)
  for m in modNames do
    unless env.header.moduleNames.contains m do
      throwError m!"audit: the module {m} is not imported, so none of its constants would be read"
  let mut nAx := 0
  let mut nDecl := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless modNames.contains m do continue
    nDecl := nDecl + 1
    if ci matches .axiomInfo _ then
      logInfo m!"AXIOM DECLARED: {n} in {m}"; nAx := nAx + 1
    let axs ← liftCoreM (collectAxioms n)
    if axs.size > 0 then
      logInfo m!"AXIOM USED: {n} depends on {axs}"; nAx := nAx + 1
  if nAx > 0 then
    throwError m!"audit of {modNames} failed: {nAx} axioms"
  logInfo m!"audit {modNames}: {nDecl} constants, no axiom"

/-- the shape of the kernel and of `steps/`, read from Lean's environment and not from the text: each module's direct
imports (`IMPORTS|module|imports`), each theorem (`THM|module|name`), and each constant that is not a theorem or a safe
definition of a term that is not a proof (`SHAPE|module|name|what it is`): an inductive type, a constructor, a
recursor, an axiom, an opaque constant, a quotient, an unsafe or partial definition, a definition whose type is a
proposition (a proof stated as a definition), or a constant with an `extern` or `implemented_by` attribute -/
elab "#shape " mods:ident* : command => do
  let env ← getEnv
  let modNames := mods.map (·.getId)
  let mut lines : Array String := #[]
  for m in modNames do
    match env.header.moduleNames.idxOf? m with
    | some i =>
      let imps := (env.header.moduleData[i]!.imports.map (·.module.toString)).toList
      lines := lines.push s!"IMPORTS|{m}|{",".intercalate imps}"
    | none => throwError m!"shape: the module {m} is not imported, so none of its constants would be read"
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless modNames.contains m do continue
    let ext := isExtern env n || (Compiler.getImplementedBy? env n).isSome
    let what? : Option String ← match ci with
      | .thmInfo _ => pure none
      | .defnInfo d =>
        if d.safety != .safe then pure (some "a definition that is not safe")
        else if ← liftTermElabM (Meta.isProp d.type) then pure (some "a definition whose type is a proposition")
        else pure none
      | .inductInfo _ => pure (some "an inductive type")
      | .ctorInfo _ => pure (some "a constructor")
      | .recInfo _ => pure (some "a recursor")
      | .axiomInfo _ => pure (some "an axiom")
      | .opaqueInfo _ => pure (some "an opaque constant")
      | .quotInfo _ => pure (some "a quotient")
    let what? := if ext then some "a constant with an extern or implemented_by attribute" else what?
    match what? with
    | some w => lines := lines.push s!"SHAPE|{m}|{n}|{w}"
    | none => if ci matches .thmInfo _ then lines := lines.push s!"THM|{m}|{n}"
  logInfo m!"{"\n".intercalate lines.toList}"
