module

public meta import Lean
open Lean Meta Elab Command

/-! The scan that `prelude/check.sh` runs before it writes the readings over the prelude: for every theorem of the
modules named, in their order and in each in the order its data lists its constants, one line
`ROW module|name|binder:k ...`, its binders in order, each `k` being `e` (explicit) or `i` (implicit).
`prelude/gen_six.py` reads the lines. This file and the one that uses it import Lean; the modules they read do not. -/

/-- the binders of a type, in order, each with `e` or `i` -/
meta partial def binderRow : Expr → List String
  | .forallE n _ b bi => s!"{n}:{if bi.isExplicit then "e" else "i"}" :: binderRow b
  | _ => []

elab "#scanBinders " mods:ident* : command => do
  let env ← getEnv
  let mut out : Array String := #[]
  for m in mods.map (·.getId) do
    let some idx := env.getModuleIdx? m
      | throwError m!"scan: the module {m} is not imported, so none of its theorems would be read"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if let some (.thmInfo t) := env.find? n then
        if env.getModuleIdxFor? n == some idx then
          out := out.push s!"ROW {m}|{n}|{" ".intercalate (binderRow t.type)}"
  logInfo m!"{"\n".intercalate out.toList}"
