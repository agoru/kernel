module

public meta import Lean
open Lean Elab Command

/-! The deep audit: for every theorem of the modules it is asked to read, what the theorem rests on, through every
constant it uses, transitively. `deep.py` reports it for every folder; `check.sh` gates on it for `ternary/` and
`letters/` (`Core.lean`), refusing the marks `REC` to `EMPTY`. The marks:

- `REC`: a recursor or its kin (`rec`, `recOn`, `casesOn`, `brecOn`, `below`, `noConfusion`, ...);
- `NAT`: a constant of `Nat` or `List`;
- `STEP`: an inductive type with a constructor of exactly one recursive argument (a word built one letter at a time,
  `Nat`, `List`), or one of its constructors;
- `MAPS`: a statement over unary maps `W → W` of a carrier `W`, the act read one letter at a time;
- `PAIR`: a statement over a binary operation `W → W → W` of a carrier `W`, a pair join;
- `CARRIER`: a statement over an abstract carrier, a binder of type `Type`;
- `ONESTEP`: a least predicate that `leastKind` below classes `LO`: on one argument, one of its clauses has exactly
  one premise whose conclusion is the predicate (a right comb, a chain: a word built one step at a time); on two or more
  arguments, one clause has exactly one such premise and none has two or more. The count is of premises as written:
  a step premise written twice gives a clause of two, and the predicate is then classed `LT` or `LP`, not `LO`, so a
  one-step induction written that way is not marked;
- `EMPTY`: a quantifier over a sort, or over predicates or relations into a sort, whose body, through binders whose
  types do not name it, is that bound variable itself, applied or not: `∀ (P : Prop), P` (the empty proposition),
  `∀ (P : Prop), A → P` (a denial of `A`), `∀ (X : Type), X` (an empty type), `∀ (R : W → Prop), R w` (a least
  predicate with no clause). Read off the type and the value of every constant, not off the text.
- `LT`, `LP`, `LO`, `LC`: the leastness of a least predicate is used, that is, a hypothesis of the predicate is
  applied to a motive that is not one of the proof's own bound variables: a tie (a relation, `LT`), a predicate on one
  argument whose clauses are not one-step (word induction, `LP`), a one-step predicate (`LO`), or a predicate whose
  clauses have no recursive premise (a case analysis over finitely many clauses, `LC`).

A least predicate is a definition whose body, under its parameters, is `∀ (R : ... → Prop), clauses → R args`. One
whose `R` is a proposition (an existential or a conjunction in Church form) is not counted.
Each theorem is printed as one line `DEEP|module|name|direct marks|all marks`. -/

namespace Deep

meta section

def mREC := 1
def mNAT := 2
def mSTEP := 4
def mMAPS := 8
def mONESTEP := 16
def mLT := 32
def mLP := 64
def mLO := 128
def mLC := 256
def mPAIR := 512
def mCARRIER := 1024
def mEMPTY := 2048

def names : List (Nat × String) :=
  [(mREC, "REC"), (mNAT, "NAT"), (mSTEP, "STEP"), (mMAPS, "MAPS"), (mPAIR, "PAIR"), (mCARRIER, "CARRIER"), (mONESTEP, "ONESTEP"), (mEMPTY, "EMPTY"), (mLT, "LT"), (mLP, "LP"),
   (mLO, "LO"), (mLC, "LC")]

def render (m : Nat) : String :=
  let s := names.filterMap fun (b, n) => if m &&& b != 0 then some n else none
  if s.isEmpty then "-" else ",".intercalate s

partial def stripLam : Expr → Expr
  | .lam _ _ b _ => stripLam b
  | .mdata _ e => stripLam e
  | e => e

/-- the number of leading binders and the conclusion -/
partial def stripPi : Expr → Nat × Expr
  | .forallE _ _ b _ => let (n, c) := stripPi b; (n + 1, c)
  | .mdata _ e => stripPi e
  | e => (0, e)

/-- the recursive premises of a clause, `R` being `bvar k` at the top of the clause -/
partial def recPremises (k : Nat) : Expr → Nat
  | .forallE _ t b _ =>
    let (s, c) := stripPi t
    let here := match c.getAppFn with
      | .bvar i => if i == k + s then 1 else 0
      | _ => 0
    here + recPremises (k + 1) b
  | .mdata _ e => recPremises k e
  | _ => 0

/-- the kind of a least predicate, as its mark of leastness, or 0 -/
def leastKind (ci : ConstantInfo) : Nat :=
  match ci with
  | .defnInfo d =>
    match stripLam d.value with
    | .forallE _ rTy rest _ =>
      let (nR, rc) := stripPi rTy
      if rc != .sort .zero || nR == 0 then 0 else
      -- the clauses, and the conclusion `R args`
      let rec go (e : Expr) (j : Nat) (acc : List Nat) : Option (List Nat) :=
        match e with
        | .forallE _ t b _ => go b (j + 1) (recPremises j t :: acc)
        | .mdata _ e => go e j acc
        | c => match c.getAppFn with
          | .bvar i => if i == j then some acc else none
          | _ => none
      match go rest 0 [] with
      | none => 0
      | some cl =>
        if nR ≥ 2 then
          (if cl.any (· ≥ 2) then mLT else if cl.any (· == 1) then mLO else mLC)
        else if cl.all (· == 0) then mLC
        else if cl.any (· == 1) then mLO
        else mLP
    | _ => 0
  | _ => 0

def isRecName (n : Name) : Bool :=
  match n with
  | .str _ s => s == "rec" || s == "recOn" || s == "casesOn" || s == "brecOn" || s == "below" || s == "ibelow"
      || s == "binductionOn" || s == "noConfusion" || s == "noConfusionType" || s == "ctorIdx" || s == "toCtorIdx"
  | _ => false

/-- an inductive type with a constructor of exactly one recursive argument -/
def oneStep (env : Environment) (i : Name) : Bool :=
  match env.find? i with
  | some (.inductInfo iv) => iv.ctors.any fun c =>
    match env.find? c with
    | some (.ctorInfo cv) =>
      let rec cnt (e : Expr) (skip : Nat) : Nat :=
        match e with
        | .forallE _ t b _ =>
          let here := if skip > 0 then 0 else
            match (stripPi t).2.getAppFn with
            | .const j _ => if j == i then 1 else 0
            | _ => 0
          here + cnt b (skip - 1)
        | _ => 0
      cnt cv.type cv.numParams == 1
    | _ => false
  | _ => false

/-- the binders of a statement: a carrier `W : Type`, a map `W → W`, an operation `W → W → W` over a bound `W` -/
partial def carrierMarks : Expr → Nat
  | .forallE _ t b _ =>
    let here := match t with
      | .sort (.succ .zero) => mCARRIER
      | .forallE _ (.bvar i) (.bvar j) _ => if j == i + 1 then mMAPS else 0
      | .forallE _ (.bvar i) (.forallE _ (.bvar j) (.bvar k) _) _ =>
        if j == i + 1 && k == i + 2 then mPAIR else 0
      | _ => 0
    here ||| carrierMarks t ||| carrierMarks b
  | .lam _ t b _ => carrierMarks t ||| carrierMarks b
  | .app f a => carrierMarks f ||| carrierMarks a
  | .mdata _ e => carrierMarks e
  | _ => 0

/-- the body of a quantifier at the bound variable `k`: through binders whose types do not name `k`, the variable `k`
itself, applied or not -/
partial def emptyBody (k : Nat) : Expr → Bool
  | .forallE _ t b _ => !(t.hasLooseBVar k) && emptyBody (k + 1) b
  | .mdata _ e => emptyBody k e
  | e => match e.getAppFn with
    | .bvar i => i == k && !(e.getAppArgs.any (·.hasLooseBVar k))
    | _ => false

/-- an empty quantifier anywhere in an expression: over a sort, or over maps into a sort, a body that is the bound
variable through binders that do not name it -/
partial def emptyMarks : Expr → Nat
  | .forallE _ t b _ =>
    let here := match (stripPi t).2 with
      | .sort _ => if emptyBody 0 b then mEMPTY else 0
      | _ => 0
    here ||| emptyMarks t ||| emptyMarks b
  | .lam _ t b _ => emptyMarks t ||| emptyMarks b
  | .app f a => emptyMarks f ||| emptyMarks a
  | .letE _ t v b _ => emptyMarks t ||| emptyMarks v ||| emptyMarks b
  | .mdata _ e => emptyMarks e
  | .proj _ _ e => emptyMarks e
  | _ => 0

/-- the leastness used: a hypothesis of a least predicate applied to a motive that is not a bound variable -/
partial def uses (env : Environment) (kinds : Name → Nat) (st : Array Expr) : Expr → Nat
  | .lam _ t b _ => uses env kinds st t ||| uses env kinds (st.push t) b
  | .forallE _ t b _ => uses env kinds st t ||| uses env kinds (st.push t) b
  | .letE _ t v b _ => uses env kinds st t ||| uses env kinds st v ||| uses env kinds (st.push t) b
  | .mdata _ e => uses env kinds st e
  | .proj _ _ e => uses env kinds st e
  | e@(.app ..) =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let fty? : Option Expr := match f with
      | .bvar i => if i < st.size then some st[st.size - 1 - i]! else none
      | .const c _ => (env.find? c).map (·.type)
      | _ => none
    let here := match fty? with
      | some ty =>
        let (n, concl) := stripPi ty
        if args.size > n then
          match concl.getAppFn with
          | .const d _ =>
            let k := kinds d
            if k == 0 then 0 else match args[n]! with
              | .bvar _ => 0
              | _ => k
          | _ => 0
        else 0
      | none => 0
    args.foldl (fun m a => m ||| uses env kinds st a) (here ||| uses env kinds st f)
  | _ => 0

def directMarks (env : Environment) (kinds : Name → Nat) (n : Name) (ci : ConstantInfo) : Nat :=
  let r := if isRecName n || ci matches .recInfo _ then mREC else 0
  let nt := if n.getRoot == `Nat || n.getRoot == `List then mNAT else 0
  let s := match ci with
    | .inductInfo _ => if oneStep env n then mSTEP else 0
    | .ctorInfo cv => if oneStep env cv.induct then mSTEP else 0
    | _ => 0
  let mp := carrierMarks ci.type
  let em := emptyMarks ci.type ||| (match ci with
    | .thmInfo th => emptyMarks th.value
    | .defnInfo d => emptyMarks d.value
    | _ => 0)
  let os := if kinds n == mLO then mONESTEP else 0
  let l := match ci with
    | .thmInfo t => uses env kinds #[] t.value
    | .defnInfo d => uses env kinds #[] d.value
    | _ => 0
  r ||| nt ||| s ||| mp ||| os ||| em ||| l

partial def allMarks (env : Environment) (kinds : Name → Nat) (n : Name) : StateM (NameMap Nat) Nat := do
  if let some m := (← get).find? n then return m
  modify (·.insert n 0)
  let some ci := env.find? n | return 0
  let mut m := directMarks env kinds n ci
  let used := ci.type.getUsedConstants ++ (match ci with
    | .thmInfo t => t.value.getUsedConstants
    | .defnInfo d => d.value.getUsedConstants
    | _ => #[])
  for c in used do
    if c != n then m := m ||| (← allMarks env kinds c)
  modify (·.insert n m)
  return m

end

end Deep

open Deep in
elab "#deep " mods:ident* : command => do
  let env ← getEnv
  let modNames := mods.map (·.getId)
  for m in modNames do
    unless env.header.moduleNames.contains m do
      throwError m!"deep: the module {m} is not imported"
  let kinds : Name → Nat := fun d => match env.find? d with
    | some ci => leastKind ci
    | none => 0
  let mut memo : NameMap Nat := {}
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless modNames.contains m do continue
    let k := kinds n
    if k != 0 then lines := lines.push s!"LEAST|{m}|{n}|{Deep.render k}"
    unless ci matches .thmInfo _ do continue
    let d := directMarks env kinds n ci
    let (a, memo') := (allMarks env kinds n).run memo
    memo := memo'
    lines := lines.push s!"DEEP|{m}|{n}|{Deep.render d}|{Deep.render a}"
  logInfo m!"{"\n".intercalate lines.toList}"
