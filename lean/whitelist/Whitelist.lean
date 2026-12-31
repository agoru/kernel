module

public meta import Lean
open Lean Meta Elab Command

/-! # The whitelist

A check on Lean's elaborated terms, not on the text. For every constant of the modules it is given, it reads the type
and the value (a theorem's proof, a definition's body), and every constant they name, through every constant those name
in turn, and gives each constant a verdict.

**What a gated declaration may mention.** Its leading binders, in the type and in the value, may bind the signature, at
most one of each: a sort of words `Word : Type`, an act `tri : Word → Word → Word → Word` and a tie
`K : Word → Word → Prop`; any number of words (the letters `F`, `B`, `T` and every word variable); and any number of
hypotheses, each a formula. A formula is a tie `K s t` of two words, the application of a gated named formula,
`∀ x : Word, φ` or `φ → ψ`. A word is a variable of the sort, the act applied to three words, or the application of a
gated named word to words; a named word or formula has no hypothesis among its parameters. Inside, a term may only
apply a variable or a gated constant, abstract a word or a hypothesis (`fun`, a `fun` over a word with a proof as its
body; a function of words is a context and fails, and so does a `fun` over a hypothesis with a word as its body, a word
written as a function of a proof, in the hypotheses, the end and the value alike, `contexts`), state a formula, or bind
a word or a hypothesis by `let`. In a type, a `let` of a word written from the
variables, the letters, the act and gated named words is notation, read unfolded (`unletWords`); any other `let` in a
type fails. A gated constant is one whose own verdict is no
failure, so a gated declaration rests on earlier gated declarations and on nothing else. A sort of words that is a
constant (an inductive word) is read as the sort and named, so a statement over it fails by that constant alone.

Nothing else can pass: an inductive type, a constructor, a recursor, a quotient, an axiom, an opaque, unsafe or partial
constant, a universe variable, `Type 1` or any higher sort, a binder over a proposition (`∀ Q : Prop`), a binder over a
type, a predicate or a relation inside a formula or a term (an impredicative quantifier, the form of a Church encoding),
a word as a function of the act (a Church word), a second act or a second relation among the leading binders (a
signature beyond the prelude's), a literal or a projection. So no `Nat`, `List`, `Empty`, `False`, `Not`, `Or`, `And`,
`Exists`, `Eq` or `Classical` constant can occur in a gated declaration, at any depth.

**The verdicts.** `CHAIN`: a statement whose every leading hypothesis is one of the twelve lines of the prelude
(`prelude/Prelude.lean`) at the signature bound: the six letter-free lines and the exchanges, the letters of its
exchanges being at most three words (the prelude writes the six exchanges, so every order of the letters reads them as
the same six), and that ends in a
tie (a conclusion that is a gated named formula is read unfolded, its premises leading hypotheses): a tie
derived from the lines alone, at word variables. `RULE`: a statement that passes and keeps a premise beyond the lines (a derived rule or a lemma: a premise in
its conclusion, `P → Q`, counts as one), or binds one of the three earlier lines (`pullF` and `pullB`
of the eleven and the nine, and the meet of the eleven), which are no lines of the prelude. `FORMULA`, `WORD`: a named formula, a named word. `FAIL`, with its categories
(`church`, `induction`, `choice`, `emptiness`, `negation`, `other`) and its reasons: its own, and the failing constants
it names (`via`). The marks of a statement that passes: `collapse`, its conclusion ties two distinct letters of its exchanges
(a denial written in collapse form); `nested`, a premise beyond the lines is no tie but a quantified formula or an
implication (a named formula unfolded first), and no law derives it; `derived-premise`, such a premise that one law
derives in one application (`derives`: a line, or a law named to the command); `letter-premise`, a premise beyond the lines ties two distinct letters;
`fourth-letter`, a collapse rule whose exchanges are at more than three letters (premises beyond the lines);
`letter-context`, a collapse rule at three letters, neither nested nor with a letter premise, one of whose premises ties
two distinct letters put in a context with one hole that the pulls take off, given its other premises and the lines read
at its words (`inContext`); `letter-names`, a collapse rule at three letters not bound as `F`, `B` and `T`, the letters
at which a target's statement reads the exchanges it leaves out; `eleven`, a statement whose premises are lines, the
three earlier lines and exchanges at three letters, concluding a tie, that binds one of the three (a chain over the
eleven lines or the nine, a rule over the twelve, which `restated/` writes again as a chain). The three are laws,
theorems over the letter-free lines (`pullF_of`, `pullB_of` of `prelude/Parts.lean`, `meet_of` of
`prelude/Exchanges.lean`) that take no exchange: none is a premise beyond the lines, and a rule's printed statement
leaves them out.
A collapse rule whose premises beyond the lines are ties, none of two letters, has its
statement printed (those premises and the conclusion), so that the driver can match it against a target.

**The command.** `#whitelist M₁ M₂ ... | L₁ L₂ ...` (the laws after `|`, if any) reads every constant that Lean files under one of the modules (each must be
imported, by a file that is not a module of Lean's module system, or with `import all`, so that the proofs are read),
and prints one line per module: `IMPORT`, the module and the modules its file imports; and one line per constant: `DECL` and the module, the name, the verdict, the categories, the marks, the
reasons and the statement (`-` but for a collapse rule as above), separated by tabs; for a failure, its root causes (`ROOT`: its own reasons, and those of each failing constant
it names from a module not read here, at every depth) and each failing constant it names from a module read here
(`VIA`, whose own row gives its causes); then one line `SUMMARY`. It writes no file and fails on nothing: the
driver `whitelist.py` reads its lines. This file imports Lean; the modules it reads need not.

`#whitelist M₁ M₂ ... | L₁ L₂ ... only N₁ N₂ ...` reads the same modules and laws and prints the lines of the constants
of `N₁ N₂ ...` alone, each of them one of the `Mᵢ`, as the command without `only` prints them: a verdict is given once
for each constant, from the constants it names, whatever else is read, and whether a failing constant is named by `VIA`
or by its root causes depends on the `Mᵢ` alone. It gives verdicts only to the constants of those modules and to those
they rest on, and prints before `SUMMARY` the line `ORDER` and the `Mᵢ` in the order Lean imported them (the order of
the lines of the command without `only`), and for each law a line `LAW`, the law and its module, so that the driver can
keep each module's lines apart and put them together again (`whitelist.py`). -/

namespace Whitelist

/-- the verdict of one constant -/
meta structure Verdict where
  /-- `CHAIN`, `RULE`, `FORMULA`, `WORD` or `FAIL` -/
  verdict : String
  /-- `collapse`: a statement whose conclusion ties two distinct letters of its exchanges; `nested`: one with a premise
  beyond the lines that is not a tie (a quantified formula or an implication) and that no law derives;
  `derived-premise`: one with such a premise that a law derives; `letter-premise`: one with a premise
  beyond the lines that ties two distinct letters; `fourth-letter`: a collapse statement whose exchanges are at more
  than three letters; `letter-context`: a collapse statement at three letters, with no nested or letter premise, one
  of whose premises ties two distinct letters put in a context that the pulls take off, given its other premises
  (`inContext`); `letter-names`: a collapse statement at three letters not bound as `F`, `B` and `T`;
  `eleven`: a statement whose premises are lines, the three earlier lines (`pullF`, `pullB`, the meet) and exchanges at
  three letters, concluding a tie, that binds one of the three (a chain over the eleven lines or the nine, a rule over
  the twelve) -/
  marks : Array String := #[]
  /-- for a collapse rule whose every premise beyond the lines is a tie of no two letters: those premises and the
  conclusion, as Lean prints them (`P₁, P₂ ⊢ C`); otherwise empty -/
  stmt : String := ""
  /-- the categories: its own and those of every failing constant it names, through every depth -/
  cats : Array String := #[]
  /-- its own reasons: category and what -/
  own : Array (String × String) := #[]
  /-- the failing constants it names -/
  via : Array Name := #[]
  /-- the root causes as a constant that names it sees them: each own reason of a failing constant it rests on, at every
  depth, itself included, with that constant's name -/
  deep : Array String := #[]
deriving Inhabited

/-- the state of a run: the verdicts already given, and while one constant is read, its signature (the variables bound
for the sort of words, the act and the tie), its reasons, the failing constants it names, and the terms read clean -/
meta structure St where
  done : Std.HashMap Name Verdict := {}
  word : Option Expr := none
  act : Option Expr := none
  tie : Option Expr := none
  own : Array (String × String) := #[]
  via : Array Name := #[]
  clean : Std.HashSet Expr := {}
  /-- the laws named to the command: gated constants, each a law derived from the lines -/
  laws : Array Name := #[]
  /-- the words read written, and the types read with their `let`s unfolded (a word named by a `let` is one term
  shared at each of its places, so each is read once) -/
  written : Std.HashSet Expr := {}
  unlet : Std.HashMap Expr Expr := {}
  /-- the terms read for a function of words (`contexts`), each once -/
  ctx : Std.HashSet Expr := {}

abbrev GM := StateRefT St MetaM

meta def pushUniq [BEq α] (xs : Array α) (x : α) : Array α := if xs.contains x then xs else xs.push x

meta def note (cat what : String) : GM Unit :=
  modify fun s => { s with own := pushUniq s.own (cat, what) }

/-- the category of a constant by its name, for the constants of Lean's library that the bans name (the reason names no
constant, so that a ledger can list it for a whole module) -/
meta def catOfName (n : Name) : Option (String × String) :=
  let s := n.toString
  let is (p : String) := s == p || s.startsWith (p ++ ".")
  if s.startsWith "Classical." || s == "Exists.choose" || s == "Exists.choose_spec" || is "Nonempty"
      || is "Inhabited" then
    some ("choice", "is a constant of choice (Classical, Exists.choose, Nonempty, Inhabited)")
  else if is "Not" || is "Ne" then some ("negation", "is a negation (Not, Ne)")
  else if is "False" || is "Empty" || is "PEmpty" || s == "absurd" then
    some ("emptiness", "is an empty type or its eliminator (False, Empty, PEmpty, absurd)")
  else if is "Or" then some ("other", "is a disjunction (Or)")
  else if is "Exists" then some ("other", "is an existential (Exists)")
  else if ["Nat", "List", "Int", "Fin", "Array", "WellFounded", "Acc", "String", "Char", "Option", "Decidable",
      "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Subtype", "PSigma", "Sigma"].any is then
    some ("induction", "is a constant of Lean's data (Nat, List, Int, WellFounded, Acc, Decidable, ...)")
  else if [".rec", ".recOn", ".casesOn", ".brecOn", ".below", ".binductionOn", ".ibelow", ".noConfusion",
      ".noConfusionType"].any (s.endsWith ·) || (s.splitOn ".match_").length > 1 then
    some ("induction", "is an eliminator (a recursor, a case analysis, a match)")
  else if ["Eq", "HEq", "Iff", "And", "True", "PUnit", "Unit", "PProd", "Prod", "PLift", "ULift"].any is then
    some ("other", "is a constant of Lean's logic (Eq, Iff, And, True, a product)")
  else none

/-- `as → r` read as non-dependent arrows: the argument types and the end -/
meta partial def arrows (e : Expr) : List Expr × Expr :=
  match e.consumeMData with
  | .forallE _ a b _ =>
    if b.hasLooseBVars then ([], e.consumeMData) else
      let (as, r) := arrows b
      (a.consumeMData :: as, r)
  | e => ([], e)

/-- the end of a type, under every binder (its loose variables left) -/
meta partial def endOf (e : Expr) : Expr :=
  match e.consumeMData with
  | .forallE _ _ b _ => endOf b
  | e => e

meta def isW (e : Expr) : GM Bool := do
  match (← get).word with
  | some w => return e.consumeMData == w
  | none => return false

meta def isActType (e : Expr) : GM Bool := do
  let (as, r) := arrows e
  return as.length == 3 && (← as.allM isW) && (← isW r)

meta def isTieType (e : Expr) : GM Bool := do
  let (as, r) := arrows e
  return as.length == 2 && (← as.allM isW) && r == .sort .zero

/-- why a binder's type is not admitted: inside a formula or a term (`inner`), or among the leading binders -/
meta def binderCat (a : Expr) (inner : Bool) : GM (String × String) := do
  let a := a.consumeMData
  match a with
  | .sort .zero => return ("church", "binds a proposition (a quantifier over Prop)")
  | .sort (.succ .zero) =>
    return ("church", if inner then "binds a type inside a formula or a term (a quantifier over Type)"
      else "binds a second type (a quantifier over Type)")
  | .sort _ => return ("other", "binds a sort of a universe above Type (Type 1 or a universe variable)")
  | _ =>
    let (as, r) := arrows a
    let tieT ← isTieType a
    if let .sort _ := r then
      if inner then
        return ("church", "binds a predicate or a relation inside a formula or a term (an impredicative quantifier)")
      return ("other", if tieT then "binds a second tie (a relation beside K: a signature beyond the prelude's)"
        else "binds a predicate, a relation or a family of types beside K (a signature beyond the prelude's)")
    if ← as.anyM fun x => do return (← isActType x) || (← isTieType x) then
      return ("church", "binds a word as a function of the act or of a relation (a Church word)")
    if (← isActType a) then
      return (if inner then ("other", "binds an act inside a formula or a term (a quantifier over every act)")
        else ("other", "binds a second act"))
    if !as.isEmpty && (← as.allM isW) && (← isW r) then
      return ("other", s!"binds a function on words of {as.length} arguments")
    if (endOf a).getAppFn.isFVar || (endOf a).getAppFn.isBVar then
      return ("other", "binds a hypothesis over a relation or a proposition other than the tie")
    if (endOf a).getAppFn.isConst then
      return ("other", "binds a hypothesis whose type is no formula of the fragment (its constant fails)")
    return ("other", "binds a variable of a type that is not the sort of words")

meta def bind (role : String) (x : Expr) : GM Unit :=
  match role with
  | "word-sort" => modify fun s => { s with word := some x }
  | "act" => modify fun s => { s with act := some x }
  | "tie" => modify fun s => { s with tie := some x }
  | _ => pure ()

/-- formulas written over the words `W`: `∀` over the words named, of a body given them -/
meta def overWords (W : Expr) (names : List Name) (body : Array Expr → Expr) : MetaM Expr := do
  let rec go (ns : List Name) (xs : Array Expr) : MetaM Expr := do
    match ns with
    | [] => return body xs
    | n :: ns => withLocalDeclD n W fun x => do mkForallFVars #[x] (← go ns (xs.push x))
  go names #[]

/-- the lines of the prelude at the signature bound, but the exchanges: the six letter-free lines -/
meta def letterFreeLines (W tri K : Expr) : MetaM (Array Expr) := do
  let t (a b c : Expr) := mkApp3 tri a b c
  let k (a b : Expr) := mkApp2 K a b
  let fa := overWords W
  let imp (a b : Expr) := Expr.forallE `h a b .default
  return #[
    -- pushM: ∀ u v a c, K u v → K [a u c] [a v c]
    ← fa [`u, `v, `a, `c] fun x => imp (k x[0]! x[1]!) (k (t x[2]! x[0]! x[3]!) (t x[2]! x[1]! x[3]!)),
    -- pullM: ∀ a b u v, K [a u b] [a v b] → K u v
    ← fa [`a, `b, `u, `v] fun x => imp (k (t x[0]! x[2]! x[1]!) (t x[0]! x[3]! x[1]!)) (k x[2]! x[3]!),
    -- sym: ∀ a b, K a b → K b a
    ← fa [`a, `b] fun x => imp (k x[0]! x[1]!) (k x[1]! x[0]!),
    -- nest: ∀ a b l d e, K [[a b l] d e] [a [b l d] e]
    ← fa [`a, `b, `l, `d, `e] fun x => k (t (t x[0]! x[1]! x[2]!) x[3]! x[4]!) (t x[0]! (t x[1]! x[2]! x[3]!) x[4]!),
    -- tsen: ∀ a b l d e, K [a [b l d] e] [a b [l d e]]
    ← fa [`a, `b, `l, `d, `e] fun x => k (t x[0]! (t x[1]! x[2]! x[3]!) x[4]!) (t x[0]! x[1]! (t x[2]! x[3]! x[4]!)),
    -- trans: ∀ a b c, K a b → K b c → K a c
    ← fa [`a, `b, `c] fun x => imp (k x[0]! x[1]!) (imp (k x[1]! x[2]!) (k x[0]! x[2]!))]

/-- the earlier letter-free lines, at the signature bound: those of the eleven and of the nine that are no lines of the
prelude, `pullF`, `pullB` and the meet of the eleven, each a theorem over it (`pullF_of`, `pullB_of` of
`prelude/Parts.lean`, `meet_of` of `prelude/Exchanges.lean`); `carry` is its line `pushM`, and `nest`, `sym` and `trans`
are its lines under their names -/
meta def earlierLines (W tri K : Expr) : MetaM (Array Expr) := do
  let t (a b c : Expr) := mkApp3 tri a b c
  let k (a b : Expr) := mkApp2 K a b
  let fa := overWords W
  let imp (a b : Expr) := Expr.forallE `h a b .default
  return #[
    -- pullF: ∀ a b u v, K [a b u] [a b v] → K u v
    ← fa [`a, `b, `u, `v] fun x => imp (k (t x[0]! x[1]! x[2]!) (t x[0]! x[1]! x[3]!)) (k x[2]! x[3]!),
    -- pullB: ∀ a b u v, K [u a b] [v a b] → K u v
    ← fa [`a, `b, `u, `v] fun x => imp (k (t x[2]! x[0]! x[1]!) (t x[3]! x[0]! x[1]!)) (k x[2]! x[3]!),
    -- meet: ∀ a b c, K a c → K b c → K a b
    ← fa [`a, `b, `c] fun x => imp (k x[0]! x[2]!) (imp (k x[1]! x[2]!) (k x[0]! x[1]!))]

/-- an exchange (one of the prelude's legs, in its comments): `K [p q [q q q]] [q q [q r q]]` at three distinct word
variables; its letters -/
meta def leg (tri K h : Expr) : Option (Array Expr) := Id.run do
  let h := h.consumeMData
  unless h.getAppFn == K && h.getAppNumArgs == 2 do return none
  let lhs := h.getArg! 0; let rhs := h.getArg! 1
  unless lhs.getAppFn == tri && lhs.getAppNumArgs == 3 && rhs.getAppFn == tri && rhs.getAppNumArgs == 3 do return none
  let p := lhs.getArg! 0; let q := lhs.getArg! 1; let x := lhs.getArg! 2
  let y := rhs.getArg! 2
  unless y.getAppFn == tri && y.getAppNumArgs == 3 do return none
  let r := y.getArg! 1
  unless p.isFVar && q.isFVar && r.isFVar && p != q && q != r && p != r do return none
  unless x == mkApp3 tri q q q && rhs.getArg! 0 == q && rhs.getArg! 1 == q && y == mkApp3 tri q r q do return none
  return some #[p, q, r]

/-- the type of a law read at the signature `W`, `tri`, `K`: its leading binders of a sort, an act and a tie taken as
these three, in the order it binds them, a word it binds among them (a letter) as a fresh variable to be fixed, up to
the third of them or its first premise; the variables made, and the rest of the type -/
meta partial def atSignature (W tri K lt : Expr) (made : Array Expr := #[]) (seen : Nat := 0) :
    MetaM (Array Expr × Expr) := do
  if seen == 3 then return (made, lt)
  match lt.consumeMData with
  | .forallE _ a b _ =>
    if a.isSort && a != .sort .zero then atSignature W tri K (b.instantiate1 W) made (seen + 1)
    else if ← isProp a then return (made, lt)
    else if ← isDefEq a (← inferType tri) then atSignature W tri K (b.instantiate1 tri) made (seen + 1)
    else if ← isDefEq a (← inferType K) then atSignature W tri K (b.instantiate1 K) made (seen + 1)
    else
      let m ← mkFreshExprMVar a
      atSignature W tri K (b.instantiate1 m) (made.push m) seen
  | _ => return (made, lt)

/-- whether the formula `p`, no tie, follows from the lines by one application of the law of type `lt` (read at the
signature): the conclusion of the law is that of `p`, and each premise of the law is a line at the signature (`free`),
an exchange at three word variables (one of the six, each a line of the prelude), one of the hypotheses of `p` read
either way (the symmetry of the tie), or a tie of a word with itself (its reflexivity); every variable of the law that is no premise is fixed by these. The letters of the
exchanges it takes. -/
meta def derives (W tri K : Expr) (free : Array Expr) (lt : Expr) (named : Bool) (p : Expr) :
    MetaM (Option (Array Expr)) :=
  withNewMCtxDepth do
    forallTelescopeReducing p fun xs body => do
      let mut hs : Array Expr := #[]
      for x in xs do
        let ty ← inferType x
        if ← isProp ty then hs := hs.push (← whnfD ty)
      let (made, lt) ← if named then atSignature W tri K lt else pure (#[], lt)
      let (ms, _, cl) ← forallMetaTelescopeReducing lt
      let ms := made ++ ms
      unless ← isDefEq cl body do return none
      let mut letters : Array Expr := #[]
      for m in ms do
        let ty ← inferType m
        unless ← isProp ty do continue
        let ty ← instantiateMVars ty
        let mut ok := false
        -- a line at the signature
        for i in [0:free.size] do
          if ← isDefEq ty free[i]! then
            ok := true
            break
        if ok then continue
        -- an exchange at three word variables
        if !ty.hasMVar then
          if let some ls := leg tri K ty then
            if ls.all (!xs.contains ·) then
              for l in ls do letters := pushUniq letters l
              continue
        -- a hypothesis of `p`, read either way
        for h in hs do
          if ← isDefEq ty h then
            ok := true
            break
          if h.getAppFn == K && h.getAppNumArgs == 2 then
            if ← isDefEq ty (mkApp2 K (h.getArg! 1) (h.getArg! 0)) then
              ok := true
              break
        if ok then continue
        -- a tie of a word with itself
        let ty ← whnfD (← instantiateMVars ty)
        if ty.getAppFn == K && ty.getAppNumArgs == 2 then
          if ← isDefEq (ty.getArg! 0) (ty.getArg! 1) then continue
        return none
      for m in ms do
        unless ← isProp (← inferType m) do
          if (← instantiateMVars m).hasMVar then return none
      return some letters

/-- the words of a closure, each once: for each, the act's three places when it is the act applied, and its parent in
the classes (a union-find) -/
meta structure Cl where
  idx : Std.HashMap Expr Nat := {}
  terms : Array Expr := #[]
  kids : Array (Option (Nat × Nat × Nat)) := #[]
  par : Array Nat := #[]

/-- a word put in the closure with its parts: its index -/
meta partial def Cl.add (tri : Expr) (e : Expr) (c : Cl) : Nat × Cl :=
  let e := e.consumeMData
  match c.idx[e]? with
  | some i => (i, c)
  | none =>
    let (kid, c) : Option (Nat × Nat × Nat) × Cl :=
      if e.getAppFn == tri && e.getAppNumArgs == 3 then
        let (a, c) := c.add tri (e.getArg! 0)
        let (b, c) := c.add tri (e.getArg! 1)
        let (d, c) := c.add tri (e.getArg! 2)
        (some (a, b, d), c)
      else (none, c)
    let i := c.terms.size
    (i, { idx := c.idx.insert e i, terms := c.terms.push e, kids := c.kids.push kid, par := c.par.push i })

/-- the class of a word -/
meta partial def Cl.find (c : Cl) (i : Nat) : Nat :=
  let p := c.par[i]!
  if p == i then i else c.find p

/-- two classes made one; whether they were two -/
meta def Cl.union (c : Cl) (i j : Nat) : Cl × Bool :=
  let a := c.find i; let b := c.find j
  if a == b then (c, false) else ({ c with par := c.par.set! a b }, true)

/-- the classes closed under the congruence of the tie: the carry at each of the three places (the act at three
classes is one class) and the meet (a class is closed under the tie read either way and in chains) -/
meta partial def Cl.close (c : Cl) : Cl := Id.run do
  let mut c := c
  let mut changed := true
  while changed do
    changed := false
    let mut sig : Std.HashMap (Nat × Nat × Nat) Nat := {}
    for i in [0:c.terms.size] do
      if let some (a, b, d) := c.kids[i]! then
        let key := (c.find a, c.find b, c.find d)
        match sig[key]? with
        | some j => let (c', ch) := c.union i j; c := c'; changed := changed || ch
        | none => sig := sig.insert key i
  return c

/-- whether the words `i` and `j` of the closed classes `c` are, class by class, one word with two distinct letters at
one place that the pulls take off (a context with one hole, the two letters in it): the classes of `i` and `j` hold two
distinct letters (`letter`), or two words of the act whose places are of one class at two of the three, and at the
other are again read so (the pull behind takes the last two places off, the pull in front the first two, the pull from
between, a line, the first and the third). Each pair of classes is read once (a pair met again while it is read is read
as no such word) -/
meta partial def Cl.oneHole (c : Cl) (members : Std.HashMap Nat (Array Nat)) (letter : Array Nat) (i j : Nat) :
    StateM (Std.HashMap (Nat × Nat) Bool) Bool := do
  let (ci, cj) := (c.find i, c.find j)
  if let some r := (← get)[(ci, cj)]? then return r
  modify (·.insert (ci, cj) false)
  let mi := members.getD ci #[]
  let mj := members.getD cj #[]
  let mut r := false
  for a in letter do
    for b in letter do
      if a != b && c.find a == ci && c.find b == cj then r := true
  if !r then
    for n in mi do
      if r then break
      let some (x1, y1, z1) := c.kids[n]! | continue
      for m in mj do
        if r then break
        let some (x2, y2, z2) := c.kids[m]! | continue
        let (sx, sy, sz) := (c.find x1 == c.find x2, c.find y1 == c.find y2, c.find z1 == c.find z2)
        if sy && sz then r ← c.oneHole members letter x1 x2
        if !r && sx && sz then r ← c.oneHole members letter y1 y2
        if !r && sx && sy then r ← c.oneHole members letter z1 z2
  modify (·.insert (ci, cj) r)
  return r

/-- whether the tie `p` (its two words) is a tie of two distinct letters put in a context, given the ties `eqs`: the
closure of `eqs` with, at each word `x` of the statement (each part of the words `words`), the six exchanges at the
three letters `letters` read at `x`, `[p q [q q x]] ~ [q q [q r x]]` (the exchange at every word), and the same read
behind, `[[x q q] q p] ~ [[x r q] q q]`, and at each word of the shape of the nest or of its mirror image the nest and
the mirror image, either way, closed under the congruence of the tie (`Cl.close`); then the two words of `p` are read in
it as one word with two distinct letters at one place that the pulls take off (`Cl.oneHole`). So a statement and its
mirror, every word read backwards, are read alike. Every tie of the closure follows from `eqs` by the lines, so a
context found there is one; one not found may still be, by a longer derivation. -/
meta def inContext (tri : Expr) (letters words : Array Expr) (eqs : Array (Expr × Expr)) (p : Expr × Expr) : Bool :=
  Id.run do
  let mut c : Cl := {}
  for w in words ++ letters do c := (c.add tri w).2
  let t3 (a b d : Expr) := mkApp3 tri a b d
  let perms : Array (Nat × Nat × Nat) :=
    if letters.size == 3 then #[(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)] else #[]
  let mut ties := eqs
  for i in [0:c.terms.size] do
    let x := c.terms[i]!
    for (pi, qi, ri) in perms do
      let (p, q, r) := (letters[pi]!, letters[qi]!, letters[ri]!)
      ties := ties.push (t3 p q (t3 q q x), t3 q q (t3 q r x))
      ties := ties.push (t3 (t3 x q q) q p, t3 (t3 x r q) q q)
    if let some (a, b, d) := c.kids[i]! then
      -- `[[a1 a2 a3] b d] ~ [a1 [a2 a3 b] d]`, and `[a [b1 b2 b3] d]` with `[[a b1 b2] b3 d]` and `[a b1 [b2 b3 d]]`,
      -- and `[a b [d1 d2 d3]] ~ [a [b d1 d2] d3]`
      if let some (a1, a2, a3) := c.kids[a]! then
        ties := ties.push (x, t3 c.terms[a1]! (t3 c.terms[a2]! c.terms[a3]! c.terms[b]!) c.terms[d]!)
      if let some (b1, b2, b3) := c.kids[b]! then
        ties := ties.push (t3 (t3 c.terms[a]! c.terms[b1]! c.terms[b2]!) c.terms[b3]! c.terms[d]!, x)
        ties := ties.push (x, t3 c.terms[a]! c.terms[b1]! (t3 c.terms[b2]! c.terms[b3]! c.terms[d]!))
      if let some (d1, d2, d3) := c.kids[d]! then
        ties := ties.push (t3 c.terms[a]! (t3 c.terms[b]! c.terms[d1]! c.terms[d2]!) c.terms[d3]!, x)
  for (l, r) in ties do
    let (i, c1) := c.add tri l
    let (j, c2) := c1.add tri r
    c := (c2.union i j).1
  let (i, c1) := c.add tri p.1
  let (j, c2) := c1.add tri p.2
  let cl := c2.close
  let mut members : Std.HashMap Nat (Array Nat) := {}
  for n in [0:cl.terms.size] do
    let k := cl.find n
    members := members.insert k ((members.getD k #[]).push n)
  let letter := letters.filterMap (cl.idx[·]?)
  return ((cl.oneHole members letter i j).run' {})

/-- a statement read at its signature `W`, `tri`, `K`, its leading hypotheses `hyps` and its end `t`: whether it is a
chain, its marks, and its statement when it is a collapse rule that may prove a target -/
meta def readStatement (W tri K : Expr) (hyps : Array Expr) (t : Expr) : GM (Bool × Array String × String) := do
  -- the leading hypotheses and the end read in normal form: an abstraction applied or a gated named word inside a word
  -- is read as the word it writes, so that the exchanges, the letters a premise ties and the conclusion are seen as they
  -- are (`K ((fun x => x) T) F` ties `T` and `F`), and the statement is printed so; at every transparency, so that a
  -- named word made irreducible is read as the word it writes too
  let nf (e : Expr) : GM Expr :=
    withTransparency .all <| Lean.Meta.reduce e (explicitOnly := false) (skipTypes := false)
  let hyps ← hyps.mapM nf
  let t ← nf t
  let free ← letterFreeLines W tri K
  let old ← earlierLines W tri K
  let mut letters : Array Expr := #[]
  -- every premise a line, an exchange, or one of the three earlier lines (`oldBound`: no line, so no chain binds one; as
  -- each is a law, a theorem over the letter-free lines, and takes no exchange, it is not a premise beyond the lines
  -- either, and a rule's printed statement leaves it out)
  let mut allEleven := true
  let mut oldBound := false
  let mut beyond : Array Expr := #[]
  for h in hyps do
    if free.contains h then continue
    if old.contains h then
      oldBound := true; continue
    match leg tri K h with
    | some ls => for l in ls do letters := pushUniq letters l
    | none => allEleven := false; beyond := beyond.push h
  let allLines := allEleven && !oldBound
  let isTie (e : Expr) : Bool := e.getAppFn == K && e.getAppNumArgs == 2
  -- a chain ends in a tie: a conclusion that is a named formula is unfolded by `typeTele`, its premises read. Its
  -- exchanges are at three letters at most, and the prelude writes the six at three letters, so each is a line
  let isChain := allLines && letters.size ≤ 3 && isTie t
  -- a chain over the eleven lines, or the nine, that is none over the prelude: every premise a line, one of the three
  -- earlier lines or an exchange, at three letters, a tie concluded, one of the three bound (its mark `eleven`)
  let elevenOnly := allEleven && oldBound && letters.size ≤ 3 && isTie t
  -- the exchanges a rule reads as lines, for its marks and its printed statement: every one, where the letters are three
  -- at most. At a fourth letter each is a premise beyond the lines, a tie, which the printed statement shows
  let readAsLines := letters.size ≤ 3
  for h in hyps do
    if free.contains h || old.contains h then continue
    if (leg tri K h).isSome then
      unless readAsLines do beyond := beyond.push h
  -- each premise beyond the lines, a named formula unfolded: a tie, or not (a quantified formula, an implication),
  -- and then derived from the lines by one law (a line, or a law named to the command), or not
  let mut ties : Array Expr := #[]
  let mut nested := false
  let mut derived := false
  let laws ← (← get).laws.mapM fun n => do return (← getConstInfo n).type
  for h in beyond do
    let h' ← whnfD h
    if isTie h' then
      ties := ties.push h'
    else
      let mut found := false
      for (lt, named) in free.map (·, false) ++ laws.map (·, true) do
        if let some ls ← derives W tri K free lt named h' then
          for l in ls do letters := pushUniq letters l
          found := true
          break
      if found then derived := true else nested := true
  -- the exchanges the laws take, with the exchanges of the statement, are at three letters at most
  if derived && letters.size > 3 then nested := true
  -- the letters: those of the exchanges of the statement and of the exchanges the laws take
  let tiesLetters (e : Expr) : Bool := isTie e && e.getArg! 0 != e.getArg! 1
    && letters.contains (e.getArg! 0) && letters.contains (e.getArg! 1)
  let letterPremise := ties.any tiesLetters
  let t' ← whnfD t
  -- collapse: the conclusion ties two distinct letters of the exchanges
  let collapse := tiesLetters t'
  -- a fourth letter: a collapse rule whose exchanges are at more than three words. They are premises beyond the lines and
  -- its printed statement shows them; at a fourth letter they may give the conclusion alone
  let fourth := collapse && letters.size > 3
  -- the names of the letters: a target's statement is read with the lines of the prelude at `F`, `B` and `T`, which it
  -- leaves out; a collapse rule at three letters bound under other names leaves them out at its letters, and its printed
  -- statement reads its letters as words
  let lctx ← getLCtx
  let names := letters.filterMap fun l => if l.isFVar then (lctx.find? l.fvarId!).map (·.userName) else none
  let fbt := names.size == 3 && names.contains `F && names.contains `B && names.contains `T
  let otherNames := collapse && !fourth && !fbt
  -- a letter context: a collapse rule, read at three letters, one of whose premises ties two distinct letters put in a
  -- context with one hole that the pulls take off, given its other premises and the lines read at its words
  -- (`inContext`). Such a premise gives a tie of two letters by the pulls, which gives the third, so the rule is a rule
  -- with a letter premise read through that context
  let context := Id.run do
    unless collapse && !nested && !letterPremise && !fourth do return false
    let pair (e : Expr) : Expr × Expr := (e.getArg! 0, e.getArg! 1)
    let words := (ties.push t').foldl (fun ws e => ws.push (e.getArg! 0) |>.push (e.getArg! 1)) #[]
    for i in [0:ties.size] do
      let mut eqs : Array (Expr × Expr) := #[]
      for j in [0:ties.size] do
        if j != i then eqs := eqs.push (pair ties[j]!)
      if inContext tri letters words eqs (pair ties[i]!) then return true
    return false
  let line (e : Expr) : GM String := do
    return ((← ppExpr e).pretty 100000).replace "\n" " " |>.replace "\t" " "
  let stmt ← if collapse && !nested && !letterPremise then do
      let ps ← ties.mapM line
      pure (", ".intercalate ps.toList ++ (if ps.isEmpty then "" else " ") ++ "⊢ " ++ (← line t'))
    else pure ""
  let marks := (if collapse then #["collapse"] else #[]) ++ (if nested then #["nested"] else #[])
    ++ (if derived then #["derived-premise"] else #[])
    ++ (if letterPremise then #["letter-premise"] else #[])
    ++ (if fourth then #["fourth-letter"] else #[]) ++ (if context then #["letter-context"] else #[])
    ++ (if otherNames then #["letter-names"] else #[])
    ++ (if elevenOnly then #["eleven"] else #[])
  return (isChain, marks, stmt)

mutual

/-- the verdict of a constant, given once and kept -/
meta partial def verdictOf (c : Name) : GM Verdict := do
  if let some v := (← get).done[c]? then return v
  -- a constant that names itself (an unsafe recursive definition) meets this verdict, not a loop
  let why := "names itself (a recursive definition)"
  let cyc : Verdict :=
    { verdict := "FAIL", cats := #["other"], own := #[("other", why)], deep := #[s!"{c}: other: {why}"] }
  let saved ← modifyGet fun s => ({ s with done := {} }, ({ done := s.done.insert c cyc, laws := s.laws } : St))
  let v ← compute c
  modify fun s => { saved with done := s.done.insert c v }
  return v

/-- a constant named inside a term: clean when its verdict is no failure -/
meta partial def constOK (c : Name) : GM Bool := do
  let v ← verdictOf c
  if v.verdict == "FAIL" then
    modify fun s => { s with via := pushUniq s.via c }
    return false
  return true

/-- every constant an expression names, read for its verdict (an expression that is not admitted is still read so) -/
meta partial def constsOK (e : Expr) : GM Unit := do
  for c in e.getUsedConstants do discard <| constOK c

/-- a formula: a tie of two words, the application of a named formula, `∀ x : Word` or `→` (its parts read by `term`) -/
meta partial def propShaped (e : Expr) : GM Bool := do
  match e.consumeMData with
  | .forallE _ a b _ =>
    unless (← isW a) || (← propShaped a) do return false
    propShaped b
  | e =>
    let e := e.headBeta
    match e.getAppFn.consumeMData with
    | .fvar f => return (← get).tie == some (.fvar f) && e.getAppNumArgs == 2
    | .const c _ => return (← verdictOf c).verdict == "FORMULA"
    | _ => return false

/-- a binder inside a formula or a term: a word or a hypothesis -/
meta partial def binderOK (a : Expr) : GM Bool := do
  if ← isW a then return true
  if ← propShaped a then return ← term a
  let (cat, what) ← binderCat a true
  note cat what
  constsOK a
  return false

/-- a term of the fragment: variables, gated constants, applications, abstractions of a word or a hypothesis,
formulas and `let`s of the same; every part is read, so every reason is found -/
meta partial def term (e : Expr) : GM Bool := do
  if (← get).clean.contains e then return true
  let r ← match e with
    | .bvar _ | .fvar _ => pure true
    | .mdata _ b => term b
    | .const c us => do
      let ok ← constOK c
      unless us.isEmpty do note "other" "names a constant at a universe"; return false
      pure ok
    | .app f a => do
      let x ← term f
      let y ← term a
      pure (x && y)
    | .lam _ a b _ => do
      let x ← binderOK a
      let y ← term b
      pure (x && y)
    | .forallE _ a b _ => do
      let x ← binderOK a
      let y ← term b
      let p ← propShaped e
      if x && !p then note "other" "forms a type that is not a formula (a function type or a type of types)"
      pure (p && x && y)
    | .letE _ t v b _ => do
      let x ← binderOK t
      let y ← term v
      let z ← term b
      pure (x && y && z)
    | .sort _ => do note "church" "writes a sort (Prop or a type) as a term"; pure false
    | .lit _ => do note "other" "writes a literal"; pure false
    | .proj s _ b => do note "other" s!"writes a projection of {s}"; discard <| term b; pure false
    | .mvar _ => do note "other" "holds a metavariable"; pure false
  if r then modify fun s => { s with clean := s.clean.insert e }
  return r

/-- a word written from the variables, the letters, the act and gated words: a variable, or the act or a constant whose
verdict is `WORD` applied to such words. A variable is a word by its place: the value of a `let` of the sort of words,
or an argument of the act -/
meta partial def writtenWord (e : Expr) : GM Bool := do
  if (← get).written.contains e then return true
  let ok ← match e.consumeMData with
    | .fvar _ | .bvar _ => pure true
    | e => do
      let f := e.getAppFn.consumeMData
      let args := e.getAppArgs
      let head ← match f with
        | .fvar _ => pure ((← get).act == some f && args.size == 3)
        | .const c [] => do pure ((← verdictOf c).verdict == "WORD")
        | _ => pure false
      if head then args.allM writtenWord else pure false
  if ok then modify fun s => { s with written := s.written.insert e }
  return ok

/-- a type with each `let` of a written word unfolded, at every depth: such a `let` is notation, the word it names
written in its place. Lean keeps a `let` of a statement's type as a `have` (a `let` the body does not unfold): the two
read alike. Any other `let` is kept, and noted: a type holds no other -/
meta partial def unletWords (e : Expr) : GM Expr := do
  match e with
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const .. | .lit _ => return e
  | _ =>
  if let some r := (← get).unlet[e]? then return r
  let r ← match e with
    | .letE _ a v b _ => do
      let v ← unletWords v
      if (← isW a) && (← writtenWord v) then unletWords (b.instantiate1 v)
      else do
        note "other" "writes a let in its type that names no written word (variables, letters, the act, gated words)"
        pure (e.updateLetE! a v (← unletWords b))
    | .app f x => do pure (e.updateApp! (← unletWords f) (← unletWords x))
    | .forallE _ a b _ => do pure (e.updateForallE! (← unletWords a) (← unletWords b))
    | .lam _ a b _ => do pure (e.updateLambdaE! (← unletWords a) (← unletWords b))
    | .mdata _ b => do pure (e.updateMData! (← unletWords b))
    | _ => pure e
  modify fun s => { s with unlet := s.unlet.insert e r }
  return r

/-- one leading binder: the signature, a word, or a hypothesis; anything else is noted. Returns the role -/
meta partial def leading (a : Expr) : GM String := do
  let a' := a.consumeMData
  -- a sort of words that is a constant (an inductive word): read as the sort, and named, so it fails by its verdict
  if (← get).word.isNone then
    let (as, r) := arrows a'
    let cands := (r :: as).filter (·.isConst)
    if let some x := cands.head? then
      if ((← getEnv).find? x.constName!).any (·.type.isType) then
        modify fun s => { s with word := some x }
        discard <| constOK x.constName!
  if a' == .sort (.succ .zero) && (← get).word.isNone then return "word-sort"
  if (← isActType a') && (← get).act.isNone then return "act"
  if (← isTieType a') && (← get).tie.isNone then return "tie"
  if ← isW a' then return "word"
  if ← propShaped a' then
    discard <| term a'
    return "hyp"
  -- a formula with a part that is not admitted (an inner quantifier over a relation, say): its parts say which
  if a'.isForall && !(endOf a').isSort && !(← isW (endOf a')) then
    let before := (← get).own.size
    discard <| term a'
    if (← get).own.size > before then return "bad"
  let (cat, what) ← binderCat a' false
  note cat what
  constsOK a'
  return "bad"

/-- the leading binders of a type, then its end: the hypotheses handed to `k` with the end -/
meta partial def typeTele (e : Expr) (hyps : Array Expr) (k : Array Expr → Expr → GM α) : GM α := do
  match e.consumeMData with
  | .forallE n a b bi =>
    let a ← unletWords a
    let role ← leading a
    -- a hypothesis is read for functions of words as the end is (`contexts`)
    if role == "hyp" then contexts a
    withLocalDecl n bi a fun x => do
      bind role x
      typeTele (b.instantiate1 x) (if role == "hyp" then hyps.push a.consumeMData else hyps) k
  | .letE _ a v b _ => do
    -- a `let` of a written word among the leading binders or before the end is notation: read unfolded
    let v ← unletWords v
    unless (← isW a) && (← writtenWord v) do
      note "other" "writes a let in its type that names no written word (variables, letters, the act, gated words)"
      constsOK a
      constsOK v
    typeTele (b.instantiate1 v) hyps k
  | t => do
    let t ← unletWords t
    -- a conclusion that is a gated named formula is read unfolded, so that a premise it hides is a leading binder
    if let .const n _ := t.getAppFn then
      if (← verdictOf n).verdict == "FORMULA" then
        if let some t' ← withTransparency .all (unfoldDefinition? t) then
          return ← typeTele (← whnfCore t') hyps k
    k hyps t

/-- no function of words: an abstraction of a word whose body is no proof (a word, a formula, a relation or an act
written as a `fun`) is a context, a Church term, and fails; a `fun` over a word with a proof as its body is the proof
at a word variable and passes. An abstraction of anything else whose body is a word (a `fun` over a hypothesis) writes
a word as a function of a proof, which no word is, and fails. The term is read with its binders instantiated, so the
body's type is inferred -/
meta partial def contexts (e : Expr) : GM Unit := do
  if (← get).ctx.contains e then return
  modify fun s => { s with ctx := s.ctx.insert e }
  match e with
  | .mdata _ b => contexts b
  | .app f a => do contexts f; contexts a
  | .lam n a b bi => do
    contexts a
    -- an abstraction that is a variable eta-expanded (`fun {u} => tri u`, which Lean writes where a binder's
    -- annotation differs) is that variable; any other abstraction that eta-reduces to no abstraction is read as what it
    -- reduces to (`fun v => f (A := fun a b c => tri c b a) h v` is read at its function): its body, read under its
    -- binder with no test of its own, so no context hides in it, nor in the type of a binder the reduction removes
    if !e.eta.isLambda then
      withLocalDecl n bi a fun x => contexts (b.instantiate1 x)
      return
    withLocalDecl n bi a fun x => do
      let body := b.instantiate1 x
      if ← isW a then
        unless ← isProp (← inferType body) do
          note "church" "abstracts a word in a term that is no proof: a function of words (a context)"
      else if ← isW (← inferType body) then
        note "other" "abstracts a hypothesis in a word: a word written as a function of a proof"
      contexts body
  | .forallE n a b bi => do
    contexts a
    withLocalDecl n bi a fun x => contexts (b.instantiate1 x)
  | .letE n t v b _ => do
    contexts t; contexts v
    withLetDecl n t v fun x => contexts (b.instantiate1 x)
  | _ => pure ()

/-- the leading abstractions of a value, then its body, read by `term` -/
meta partial def valueTele (e : Expr) : GM Unit := do
  match e.consumeMData with
  | .lam n a b bi =>
    let a ← unletWords a
    let role ← leading a
    withLocalDecl n bi a fun x => do
      bind role x
      valueTele (b.instantiate1 x)
  | t => do discard <| term t; contexts t

/-- the verdict of a constant -/
meta partial def compute (c : Name) : GM Verdict := do
  let some ci := (← getEnv).find? c | return { verdict := "FAIL", cats := #["other"], own := #[("other", "is no constant")] }
  let fail (cat what : String) : Verdict :=
    { verdict := "FAIL", cats := #[cat], own := #[(cat, what)], deep := #[s!"{c}: {cat}: {what}"] }
  if let some (cat, what) := catOfName c then return fail cat what
  match ci with
  | .axiomInfo _ => return fail "other" "is an axiom"
  | .inductInfo _ => return fail "induction" "is an inductive type"
  | .ctorInfo v => return fail "induction" s!"is a constructor of the inductive type {v.induct}"
  | .recInfo _ => return fail "induction" "is a recursor"
  | .quotInfo _ => return fail "other" "is a quotient"
  | .opaqueInfo _ => return fail "other" "is an opaque constant"
  | .defnInfo v => if v.safety != .safe then return fail "other" "is an unsafe or partial definition"
  | _ => pure ()
  unless ci.levelParams.isEmpty do note "other" "has universe variables"
  -- the type: its leading binders, then its end
  let (kind, isChain, marks, stmt) ← typeTele ci.type #[] fun hyps t => do
    let t := t.consumeMData
    let kind ← if t == .sort .zero then pure "FORMULA"
      else if ← isW t then pure "WORD"
      else if ← propShaped t then do discard <| term t; contexts t; pure "STATEMENT"
      else do note "other" "its type ends in neither a formula, Prop nor the sort of words"; constsOK t; pure "BAD"
    -- a named word or formula is written from words alone: a hypothesis among its parameters writes it as a function
    -- of a proof
    if (kind == "WORD" || kind == "FORMULA") && !hyps.isEmpty then
      note "other" "is a named word or formula with a hypothesis among its parameters: a function of a proof"
    if kind != "STATEMENT" then return (kind, false, #[], "")
    let s ← get
    let (some W, some K) := (s.word, s.tie) | return (kind, hyps.isEmpty, #[], "")
    -- a statement that binds no act is read at an act of its own, which none of its premises names
    let (isChain, marks, stmt) ← match s.act with
      | some tri => readStatement W tri K hyps t
      | none => withLocalDeclD `tri (← mkArrow W (← mkArrow W (← mkArrow W W))) fun tri => readStatement W tri K hyps t
    return (kind, isChain, marks, stmt)
  -- the value
  set ({ (← get) with word := none, act := none, tie := none, clean := {}, written := {}, unlet := {}, ctx := {} } : St)
  if let some v := ci.value? (allowOpaque := true) then valueTele v
  let s ← get
  let mut cats : Array String := #[]
  let mut deep : Array String := #[]
  for (cat, what) in s.own do
    cats := pushUniq cats cat
    deep := pushUniq deep s!"{c}: {cat}: {what}"
  for d in s.via do
    let v ← verdictOf d
    for x in v.cats do cats := pushUniq cats x
    for x in v.deep do deep := pushUniq deep x
  if !s.own.isEmpty || !s.via.isEmpty || kind == "BAD" then
    return { verdict := "FAIL", cats, own := s.own, via := s.via, deep }
  let verdict := if kind == "STATEMENT" then (if isChain then "CHAIN" else "RULE") else kind
  return { verdict, marks, stmt }

end

/-- the constants of the modules, from the first of them in import order on, each once (as `modConsts` of the audit) -/
meta def modConsts (env : Environment) (mods : Array Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out : Array Name := #[]
  let mut reading := false
  for i in [0:env.header.moduleData.size] do
    if mods.contains env.header.moduleNames[i]! then reading := true
    if reading then
      for n in env.header.moduleData[i]!.constNames do
        unless seen.contains n do
          seen := seen.insert n
          out := out.push n
  return out

/-- every constant the given ones rest on, through their types and values, in an order where each comes after every
constant it names: a walk with a stack of its own, so a long chain of theorems is no deep recursion -/
meta def depOrder (env : Environment) (roots : Array Name) : Array Name := Id.run do
  let mut out : Array Name := #[]
  let mut done : NameSet := {}
  let mut opened : NameSet := {}
  let mut stack : Array (Name × Bool) := roots.reverse.map (·, false)
  while !stack.isEmpty do
    let (c, expanded) := stack.back!
    stack := stack.pop
    if done.contains c then continue
    if expanded then
      done := done.insert c
      out := out.push c
      continue
    if opened.contains c then continue
    opened := opened.insert c
    stack := stack.push (c, true)
    if let some ci := env.find? c then
      let deps := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants) |>.getD #[])
      for d in deps do
        unless done.contains d || opened.contains d do stack := stack.push (d, false)
  return out

/-- the reasons of a verdict on one line, with no tab -/
meta def reasons (v : Verdict) : String :=
  let own := v.own.toList.map fun (c, w) => s!"{c}: {w}"
  let via := if v.via.isEmpty then [] else [s!"via {", ".intercalate (v.via.toList.take 4 |>.map toString)}"
    ++ (if v.via.size > 4 then s!" and {v.via.size - 4} more" else "")]
  "; ".intercalate (own ++ via) |>.replace "\t" " " |>.replace "\n" " "

/-- the command's run: the modules read, the laws, and the modules whose lines are printed (all, without `only`) -/
meta def runWhitelist (modNames lawNames : Array Name) (only : Option (Array Name) := none) : CommandElabM Unit := do
  let env ← getEnv
  for l in lawNames do
    unless env.contains l do throwError m!"whitelist: the law {l} is no constant here"
  for m in modNames do
    unless env.header.moduleNames.contains m do
      throwError m!"whitelist: the module {m} is not imported, so none of its constants would be read"
  let shown := only.getD modNames
  for m in shown do
    unless modNames.contains m do throwError m!"whitelist: the module {m} is not one of the modules read"
  let rows ← liftTermElabM do
    let go : GM (Array String) := do
      let mut rows : Array String := #[]
      let consts := if only.isNone then modConsts env modNames else
        (modConsts env modNames).filter fun n =>
          (env.getModuleIdxFor? n).any fun idx => shown.contains env.header.moduleNames[idx.toNat]!
      -- a law is a gated statement with no nested premise: a CHAIN, or a RULE whose premises beyond the lines are ties
      for l in lawNames do
        let v ← verdictOf l
        unless (v.verdict == "CHAIN" || v.verdict == "RULE") && !v.marks.contains "nested" do
          throwError m!"whitelist: the law {l} is {v.verdict} {v.marks}, no CHAIN or RULE with ties for premises"
      -- every verdict given in the order of the dependencies first, so each reads the verdicts it needs as given
      for n in depOrder env consts do discard <| verdictOf n
      -- the modules that the file of each module shown imports, for the fence of `whitelist.py`
      for i in [0:env.header.moduleData.size] do
        let m := env.header.moduleNames[i]!
        if shown.contains m then
          rows := rows.push s!"IMPORT\t{m}\t{" ".intercalate
            (env.header.moduleData[i]!.imports.toList.map (toString ·.module)).eraseDups}"
      for n in consts do
        let some idx := env.getModuleIdxFor? n | continue
        let m := env.header.moduleNames[idx.toNat]!
        unless shown.contains m do continue
        let v ← verdictOf n
        let cats := if v.cats.isEmpty then "-" else ",".intercalate v.cats.toList
        let marks := if v.marks.isEmpty then "-" else ",".intercalate v.marks.toList
        rows := rows.push s!"DECL\t{m}\t{n}\t{v.verdict}\t{cats}\t{marks}\t{reasons v}\t{if v.stmt.isEmpty then "-" else v.stmt}"
        -- the root causes: its own reasons; each failing constant it names of a module read here (`VIA`, read on its
        -- own row); and the root causes of each failing constant it names of a module not read here
        if v.verdict == "FAIL" then
          for (cat, what) in v.own do rows := rows.push s!"ROOT\t{m}\t{n}\tself: {cat}: {what}"
          let mut seen : Array String := #[]
          for d in v.via do
            let dm := (env.getModuleIdxFor? d).map (env.header.moduleNames[·.toNat]!)
            if let some dm := dm then
              if modNames.contains dm then
                rows := rows.push s!"VIA\t{m}\t{n}\t{dm}\t{d}"
                continue
            for r in (← verdictOf d).deep do
              unless seen.contains r do
                seen := seen.push r
                rows := rows.push s!"ROOT\t{m}\t{n}\t{r.replace "\t" " "}"
      return rows
    go.run' { laws := lawNames }
  let mut counts : Std.HashMap String Nat := {}
  for r in rows do
    if r.startsWith "DECL\t" then
      let v := (r.splitOn "\t")[3]!
      counts := counts.insert v (counts.getD v 0 + 1)
  let mut rows := rows
  if only.isSome then
    rows := rows.push ("ORDER\t" ++ " ".intercalate
      (env.header.moduleNames.filter modNames.contains |>.toList.map toString))
    for l in lawNames do
      let lm := (env.getModuleIdxFor? l).map (env.header.moduleNames[·.toNat]!)
      rows := rows.push s!"LAW\t{l}\t{lm.getD Name.anonymous}"
  logInfo m!"{"\n".intercalate rows.toList}\nSUMMARY\t{modNames}\t{["CHAIN", "RULE", "FORMULA", "WORD", "FAIL"].map fun k => s!"{k} {counts.getD k 0}"}"

elab "#whitelist " mods:ident* " | " laws:ident* " only " shown:ident* : command =>
  runWhitelist (mods.map (·.getId)) (laws.map (·.getId)) (some (shown.map (·.getId)))
elab "#whitelist " mods:ident* " | " laws:ident* : command => runWhitelist (mods.map (·.getId)) (laws.map (·.getId))
elab "#whitelist " mods:ident* : command => runWhitelist (mods.map (·.getId)) #[]

end Whitelist
