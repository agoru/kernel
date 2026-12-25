module

public meta import Lean
import all MetaLines
import all MetaAffine
import all MetaTower
import all MetaJoin
import all MetaPulls
import all MetaPerm
import all Meta882
import all MetaLengths
import all MetaTheta
import all MetaMate
import all MetaThetaP
import all MetaSecond
import all MetaCox
import all MetaEngine
import all MetaNoFree
import all MetaChi
import all MetaSheets
import all MetaRoles
import all MetaFour
import all MetaEuler
open Lean Meta Elab Command

/-! The metatheorems (`meta/`): every constant of their modules depends on no axiom, and every theorem that their text
declares whose type, read through every definition, binds a variable whose type holds a family (a relation, a predicate
or a proposition, as `holds` reads it, here as in `AuditCmd`) concludes `False`. The kernel's form is "for every relation `K` on words that
holds these lines, `K u v`"; a theorem of `meta/` may bind such a `K` only to deny something (a chain, a collapse rule),
so no positive statement in the kernel's form is proved there by Lean's means. A structure's projections and the
constants Lean builds beside an inductive type are not read. -/

/-- as in `AuditCmd` -/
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

/-- the audit of `meta/` -/
elab "#auditMeta " mods:ident* : command => do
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
    let .thmInfo t := ci | continue
    if env.isProjectionFn n || isAuxRecursor env n || isNoConfusion env n then continue
    if (← findDeclarationRanges? n).isNone then continue
    nRead := nRead + 1
    let bad ← liftTermElabM <| withTransparency .all <| forallTelescopeReducing t.type fun xs concl => do
      let mut fam := none
      for x in xs do
        if fam.isNone then
          if ← holds (← inferType x) then fam := some (← x.fvarId!.getUserName)
      match fam with
      | some v => return if (← whnf concl).isConstOf ``False then none else some v
      | none => return none
    if let some v := bad then
      logInfo m!"POSITIVE FORM: theorem {n} binds {v}, a variable whose type holds a family, and does not conclude False"
      nForm := nForm + 1
  if nAx + nForm > 0 then
    throwError m!"audit of {modNames} failed: {nAx} axioms, {nForm} theorems in the kernel's form that conclude no denial"
  logInfo m!"audit {modNames}: {nDecl} constants, no axiom; {nRead} theorems declared by the text, each that binds a family concludes False"

#auditMeta MetaLines MetaAffine MetaTower MetaJoin MetaPulls MetaPerm Meta882 MetaLengths MetaTheta MetaMate MetaThetaP MetaSecond MetaCox MetaEngine MetaNoFree MetaChi MetaSheets MetaRoles MetaFour MetaEuler
