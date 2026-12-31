module

public meta import Lean
open Lean Meta Elab Command

/-! The scan that `restated/check.sh` runs to read the statements of the folders: for every theorem
and every definition of the modules named, in their order and in each in the order its data lists its constants, one line
`ROW module|name`, then a tab and, for each binder in order, `name|k|type` (`k` being `e` explicit or `i` implicit, the
type as Lean prints it), each followed by a tab, and last `=>` and the statement. `restated/same_restated.py` and
`statements.py` read the lines. This file and the one that uses it import Lean; the modules they read do not. -/

/-- the line of a constant: its binders, each `name|k|type`, and its statement, as Lean prints them -/
meta def rowOf (m n : Name) (ty : Expr) : MetaM String :=
  withOptions (fun o => (o.set `format.width (1000000 : Nat)).set `pp.proofs true) do
    forallTelescope ty fun xs body => do
      let mut out : Array String := #[s!"ROW {m}|{n}"]
      for x in xs do
        let d ← x.fvarId!.getDecl
        out := out.push s!"{d.userName}|{if d.binderInfo.isExplicit then "e" else "i"}|{(← ppExpr d.type).pretty 1000000}"
      out := out.push s!"=>{(← ppExpr body).pretty 1000000}"
      return "\t".intercalate out.toList

elab "#scanRows " mods:ident* : command => do
  let env ← getEnv
  let mut out : Array String := #[]
  for m in mods.map (·.getId) do
    let some idx := env.getModuleIdx? m
      | throwError m!"scan: the module {m} is not imported, so none of its constants would be read"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if n.isInternal then continue
      if env.getModuleIdxFor? n != some idx then continue
      match env.find? n with
      | some (.thmInfo t) => out := out.push (← liftTermElabM (rowOf m n t.type))
      | some (.defnInfo d) => out := out.push (← liftTermElabM (rowOf m n d.type))
      | _ => pure ()
  logInfo m!"{"\n".intercalate out.toList}"
