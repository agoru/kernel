module

public meta import Lean
open Lean Meta Elab Command

/-! The audit of check.sh, after the build: for every constant of the article's modules, the axioms it depends on
(`collectAxioms`), and for every theorem the recursors it names. It fails on an axiom or on a theorem that names a
recursor (`rec`, `recOn`, `casesOn`, `brecOn`); the recursor test reads theorems only, not definitions. It fails too
when a module it is asked to read is not imported. This file and
the two that use it import Lean; the modules they read do not. -/

/-- The constants that the data of the modules lists, from the first of `mods` in import order on, each once, with their
declarations. On import Lean files each constant under the first module whose data lists it or whose compiled code names
it (`finalizeImport`, `extraConstNames`), and a constant is listed by the data of some module; so a constant filed under
one of `mods` is listed by that module or by a later one, and is among these. The loops below keep a constant only when
Lean files it under one of `mods`: the constants a pass over every constant of the environment keeps, read without
walking the constants of the modules before, Lean's own, which the interpreter does slowly. -/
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

/-- the sort a type ends in, read through every definition (`whnf` at every transparency, so a name given to a type,
`optParam`, `outParam` and `autoParam` are read through), with the number of arguments before it: `Word → Word → Prop`
ends in `Prop` after two; a type that ends in no sort (`Word`, `Nat → Nat`, a proposition) gives none -/
meta partial def endSort (d : Expr) (k : Nat := 0) : MetaM (Option (Level × Nat)) := do
  match ← withTransparency .all (whnf d) with
  | .sort l => return some (l, k)
  | .forallE n a b bi => withLocalDecl n bi a fun x => endSort (b.instantiate1 x) (k + 1)
  | _ => return none

/-- a type of a family: it ends in a sort after one argument or more (`Word → Prop`, `Word → Word → Prop`,
`Word → Word → Unit → Prop`, `Word → Type`), or it is a sort that can be `Prop` (`Prop`, `Sort u`). A variable of
such a type is a proposition or a family of propositions or of types; `α : Type` is a type, not a family -/
meta def family (d : Expr) : MetaM Bool := do
  match ← endSort d with
  | some (l, k) => return k > 0 || !l.isNeverZero
  | none => return false

/-- a type that holds a family: a type of a family (`family`); a type whose values are of a type that holds one
(`Word → Word → PLift Prop`); or an inductive type, its parameters given, a field of one of whose constructors is of a
type that holds one (`LE Word`, whose field `le` is a relation on words; `Setoid Word`; `PLift Prop`; a product or a
pair with a relation in one place). Read through every definition, to a depth of six inductive types, each read once
on a path. A variable of such a type holds a proposition, a predicate or a relation, however it is wrapped -/
meta partial def holds (d : Expr) (depth : Nat := 6) (seen : NameSet := {}) : MetaM Bool := do
  if ← family d then return true
  if depth == 0 then return false
  let d ← withTransparency .all (whnf d)
  if let .forallE n a b bi := d then
    return ← withLocalDecl n bi a fun x => holds (b.instantiate1 x) depth seen
  let .const c us := d.getAppFn | return false
  let some (.inductInfo iv) := (← getEnv).find? c | return false
  if seen.contains c then return false
  let args := d.getAppArgs
  if args.size < iv.numParams then return false
  for ctor in iv.ctors do
    let some ci := (← getEnv).find? ctor | continue
    let ty ← instantiateForall (ci.instantiateTypeLevelParams us) (args.extract 0 iv.numParams)
    let hit ← forallTelescopeReducing ty fun fs _ => do
      for f in fs do
        if ← holds (← inferType f) (depth - 1) (seen.insert c) then return true
      return false
    if hit then return true
  return false

/-- the first variable that an expression binds (in a `∀`, a `fun` or a `let`, at any depth) whose type holds a family,
if any -/
meta partial def bindsFamily (e : Expr) : MetaM (Option Name) := do
  match e with
  | .forallE n d b bi | .lam n d b bi =>
    if ← holds d then return some n
    if let some r ← bindsFamily d then return some r
    withLocalDecl n bi d fun x => bindsFamily (b.instantiate1 x)
  | .letE n t v b _ =>
    if ← holds t then return some n
    if let some r ← bindsFamily t then return some r
    if let some r ← bindsFamily v then return some r
    withLetDecl n t v fun x => bindsFamily (b.instantiate1 x)
  | .app f a => match ← bindsFamily f with
    | some r => return some r
    | none => bindsFamily a
  | .mdata _ e => bindsFamily e
  | .proj _ _ e => bindsFamily e
  | _ => return none

/-- the audit of the bridge: every constant depends on no axiom, and no constant that the bridge's text declares binds a
variable whose type holds a family in its type (a proposition, a predicate or a relation of any arity, or a family of
types, or one held inside an inductive type: `holds`). The kernel's form is "for every relation `R` on words that holds
these rules, `R u v`"; no statement of the bridge binds such an `R`, whatever name its type is given, at any arity, as a
premise, in its conclusion, in a structure's field or inside a value of an inductive type. It reads the types alone: a
definition's value is not read (`Least`, `Q6CTie`, ... bind every relation in theirs), nor is a relation valued in
`Bool`, which is no family; a result is the bridge's by where it is written, whatever its form. A type variable (`α :
Type`) is not a family. A constant that the bridge's text declares is one whose place in its file Lean records
(`findDeclarationRanges?`), but a recursor, `casesOn`, `recOn`, `brecOn` and `noConfusion` (`isAuxRecursor`,
`isNoConfusion`), which Lean builds at the place of every inductive type; the other constants Lean builds beside an
inductive type, a structure or a `match` have no place. The bridge imports no file but those of the kernel's folders and
of the bridge (check.sh), so no program in its text declares a constant. The bridge may name recursors. -/
elab "#auditBridge " mods:ident* : command => do
  let env ← getEnv
  let modNames := mods.map (·.getId)
  for m in modNames do
    unless env.header.moduleNames.contains m do
      throwError m!"audit: the module {m} is not imported, so none of its constants would be read"
  let mut nAx := 0
  let mut nForm := 0
  let mut nDecl := 0
  let mut nRead := 0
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
    if ci matches .recInfo _ then continue
    if isAuxRecursor env n || isNoConfusion env n then continue
    if (← findDeclarationRanges? n).isNone then continue
    nRead := nRead + 1
    if let some v ← liftTermElabM (bindsFamily ci.type) then
      logInfo m!"BOUND FAMILY: {n} binds {v}, a variable whose type holds a family, in its type"; nForm := nForm + 1
  if nAx + nForm > 0 then
    throwError m!"audit of {modNames} failed: {nAx} axioms, {nForm} variables whose type holds a family"
  logInfo m!"audit {modNames}: {nDecl} constants, no axiom; {nRead} declared by the text, none binds a variable whose type holds a family"
