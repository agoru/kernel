module

public meta import Lean
import all Move3
import all Move3Steps
import all NF3
import all NF3Steps
import all Pairs3
import all Pairs3Steps
import all Prelude3
import all Q6
import all Tri3
import all Twelve
import all Amalgam
import all Count3
import all Endo
import all Free3
import all Group0
import all Insert3
import all Invariant
import all Least11
import all Least12
import all Least3
import all MergeInj
import all OStr
import all Path3
import all Perms
import all Premise
import all Q6Cancel
import all Q6Count
import all Q6Free
import all Q6Model
import all Q6Number
import all Quandle
import all Scales
import all Solvable
import all String3
import all Three
import all Meta882
import all MetaAffine
import all MetaBonds
import all MetaChi
import all MetaCox
import all MetaDynkin
import all MetaEngine
import all MetaEuler
import all MetaForm
import all MetaFour
import all MetaHold
import all MetaInt
import all MetaLengths
import all MetaLines
import all MetaMate
import all MetaNoFree
import all MetaPerm
import all MetaPulls
import all MetaQuat
import all MetaRank
import all MetaRoles
import all MetaSecond
import all MetaSheets
import all MetaTheta
import all MetaThetaP
import all MetaTower
import all MetaTwelve
import all MetaVars
open Lean Meta Elab Command

/-! Every constant of base/, monoid/ and models/ depends on no axiom, `sorry` among them; and one line `ROW` for each
theorem, definition, inductive type and constructor of these files: its module, its name and its statement as Lean
prints it, and for a definition its value too. `check.py` reads the output and compares the lines with
`statements.tsv`. -/

/-- an expression in full on one line, as Lean prints it: no part of it is left out -/
meta def line (e : Expr) : MetaM String :=
  withOptions (fun o => ((((o.set `format.width (100000000 : Nat)).set `pp.proofs true).set `pp.deepTerms true).set
      `pp.maxSteps (100000000 : Nat)).set `pp.fullNames true) do
    return " ".intercalate (((← ppExpr e).pretty 100000000).splitOn "\n")

run_cmd do
  let env ← getEnv
  let mods := #[`Move3, `Move3Steps, `NF3, `NF3Steps, `Pairs3, `Pairs3Steps, `Prelude3, `Q6, `Tri3, `Twelve, `Amalgam,
    `Count3, `Endo, `Free3, `Group0, `Insert3, `Invariant, `Least11, `Least12, `Least3, `MergeInj, `OStr,
    `Path3, `Perms, `Premise, `Q6Cancel, `Q6Count, `Q6Free, `Q6Model, `Q6Number, `Quandle, `Scales,
    `Solvable, `String3, `Three, `Meta882, `MetaAffine, `MetaBonds, `MetaChi, `MetaCox, `MetaDynkin,
    `MetaEngine, `MetaEuler, `MetaForm, `MetaFour, `MetaHold, `MetaInt, `MetaLengths, `MetaLines,
    `MetaMate, `MetaNoFree, `MetaPerm, `MetaPulls, `MetaQuat, `MetaRank, `MetaRoles, `MetaSecond,
    `MetaSheets, `MetaTheta, `MetaThetaP, `MetaTower, `MetaTwelve, `MetaVars]
  let mut n : Nat := 0
  let mut t : Nat := 0
  let mut seen : Nat := 0
  let mut rows : Array String := #[]
  for i in [0:env.header.moduleNames.size] do
    unless mods.contains env.header.moduleNames[i]! do continue
    seen := seen + 1
    for c in env.header.moduleData[i]!.constNames do
      n := n + 1
      if let some (.thmInfo _) := env.find? c then t := t + 1
      let ax ← liftCoreM (collectAxioms c)
      unless ax.isEmpty do logError m!"AXIOM {c}: {ax}"
      if c.isInternal then continue
      let some k := env.find? c | continue
      if k matches .recInfo _ then continue
      let mut row := s!"ROW {env.header.moduleNames[i]!}\t{c}\t{← liftTermElabM (line k.type)}"
      if let .defnInfo d := k then row := row ++ "\t" ++ (← liftTermElabM (line d.value))
      rows := rows.push row
  unless seen = mods.size do logError m!"READ {seen} FILES OF {mods.size}"
  logInfo m!"{"\n".intercalate rows.toList}"
  logInfo m!"audit: {n} constants, {t} theorems, read for axioms"
