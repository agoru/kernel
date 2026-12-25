module

public meta import Lean
open Lean Meta Elab Command

/-! The scan that `native/check.sh` runs before it writes the readings of `native/` over the prelude's lines: for every
theorem of the modules named, in their order and in each in the order its data lists its constants, one line
`ROW<TAB>module<TAB>name<TAB>binder<TAB>...<TAB>=>end`, its binders in order, each `name#i|k|form` (`i` its place, `k`
`e` explicit or `i` implicit), then the end of its type. A form is an S-expression: `(∀ k name D B)` a binder of `D`,
`(→ D B)` an implication, `(f a ...)` an application, a name otherwise; a name bound inside a form is `name%d`, `d` its
depth. `native/gen_read.py` reads the lines. This file and the one that uses it import Lean; the modules they read do
not. -/

/-- the form of an expression; `nm` names a free variable, `d` is the depth of the binders crossed -/
meta partial def formOf (nm : FVarId → MetaM String) (d : Nat) (e : Expr) : MetaM String := do
  match e with
  | .mdata _ b => formOf nm d b
  | .fvar id => nm id
  | .const n _ => pure s!"{n}"
  | .sort _ => pure "Sort"
  | .app .. =>
    let args ← e.getAppArgs.toList.mapM (formOf nm d)
    pure s!"({← formOf nm d e.getAppFn} {" ".intercalate args})"
  | .forallE n t b bi =>
    let ts ← formOf nm d t
    if b.hasLooseBVars then
      withLocalDecl n bi t fun x => do
        let nm' : FVarId → MetaM String := fun id =>
          if id == x.fvarId! then pure s!"{n.eraseMacroScopes}%{d}" else nm id
        pure s!"(∀ {if bi.isExplicit then "e" else "i"} {n.eraseMacroScopes}%{d} {ts} {← formOf nm' (d + 1) (b.instantiate1 x)})"
    else
      pure s!"(→ {ts} {← formOf nm d b})"
  | _ => throwError m!"scan: a form neither a variable, a constant, a sort, an application nor a binder: {e}"

/-- the row of a theorem: its binders, each with its place, its kind and its form, then the end -/
meta def rowOf (m n : Name) (ty : Expr) : MetaM String :=
  forallTelescope ty fun xs body => do
    let top := xs.map (·.fvarId!)
    let nm : FVarId → MetaM String := fun id => do
      match top.idxOf? id with
      | some i => pure s!"{(← id.getDecl).userName.eraseMacroScopes}#{i}"
      | none => throwError m!"scan: a free variable outside the binders"
    let mut parts := #[]
    for x in xs do
      let dcl ← x.fvarId!.getDecl
      parts := parts.push s!"{← nm x.fvarId!}|{if dcl.binderInfo.isExplicit then "e" else "i"}|{← formOf nm 0 dcl.type}"
    pure (s!"{m}\t{n}\t" ++ "\t".intercalate parts.toList ++ s!"\t=>{← formOf nm 0 body}")

elab "#scanForms " mods:ident* : command => do
  let env ← getEnv
  let mut out : Array String := #[]
  for m in mods.map (·.getId) do
    let some idx := env.getModuleIdx? m
      | throwError m!"scan: the module {m} is not imported, so none of its theorems would be read"
    for n in env.header.moduleData[idx.toNat]!.constNames do
      if let some (.thmInfo t) := env.find? n then
        if env.getModuleIdxFor? n == some idx then
          out := out.push ("ROW\t" ++ (← liftTermElabM (rowOf m n t.type)))
  logInfo m!"{"\n".intercalate out.toList}"
