module

public meta import Lean
import all SixRead
import all SixSpine
open Lean Meta Elab Command

/-!
# The statements of the corollaries against their sources

Run by `lemmas/check.sh`. The kernel's theorems as corollaries of the general lemmas (`Tristar3.Spine.Kernel`, from
`lemmas/SixSpine.lean`) against the kernel's theorems read over the lines (`Tristar3.RG.Six`, from
`prelude/SixRead.lean`), those of either that its file holds. Each constant's type, the letters and the lines it
takes included, must be its source's, binder names and binder kinds included (`Expr.equal`), and the two namespaces must
hold the same names. Prints `SAME:<corollaries>:<same>:<differences>`.
-/

/-- The constants under `a`, each with the constant of the same name under `b`: how many there are, how many have the
same type, and a line for each name that differs or has no partner on either side. -/
meta def sameNs (env : Environment) (a b : Name) : Nat × Nat × Array String := Id.run do
  let mut n := 0
  let mut same := 0
  let mut out : Array String := #[]
  for (c, ci) in env.constants.toList do
    if c.isInternal then continue
    if a.isPrefixOf c then
      n := n + 1
      let o := c.replacePrefix a b
      match env.find? o with
      | none => out := out.push s!"{c}|no {o}"
      | some oi =>
        if ci.type.equal oi.type then
          same := same + 1
        else out := out.push s!"{c}|statement differs from {o}"
    else if b.isPrefixOf c then
      if (env.find? (c.replacePrefix b a)).isNone then out := out.push s!"{c}|not in {a}"
  return (n, same, out)

/-- `#same a b`: the constants under `a` against those under `b`. -/
elab "#same " a:ident b:ident : command => do
  let (n, same, out) := sameNs (← getEnv) a.getId b.getId
  for l in out.qsort (· < ·) do IO.println l
  IO.println s!"SAME:{n}:{same}:{out.size}"

#same Tristar3.Spine.Kernel Tristar3.RG.Six
