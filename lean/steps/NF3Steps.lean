module

prelude
public import NF3

/-!
# The right combs, the chains and the normal forms: the one-step part of NF3 that the bridge reads

Not kernel. `lean/steps/` holds exactly the one-step theorems that `lean/bridge/` imports or that the article
cites, with the one-step theorems and definitions they use; here those of the part of `NF3` that the kernel leaves out.
Each rests on a least predicate classed `ONESTEP` by `lean/axioms/AuditDeep.lean`: the right comb, built one act at a
time.

- `Comb`: a right comb of legs, `[a b [c d [... l]]]`; `Chain`: a chain, a right comb at which no clause reads; `NF`: a
  normal form, `k` steps of the centre and then a chain; `CombReach`: a word tied to a right comb, in continuation form.
- `comb_leg`, `comb_step`, `comb_mid`, `comb_tri`, `comb_of_spelled`: every written word is tied to a right comb of
  legs, by the nesting tie along `Comb`.

Under `prelude`, no inductive type, no recursor, no axiom. Imported by `lean/bridge/` alone, outside
`lean/steps/`, and never by `lean/ternary/` or `lean/letters/`, whose files import only files of their own folder
(`lean/check.sh` checks both).
-/

@[expose] public section

namespace Tristar3

/-- a right comb of legs: `[a b [c d [... l]]]` -/
def Comb (x y z w : Word) : Prop :=
  ∀ (Q : Word → Prop), (∀ (l : Word), Leg x y z l → Q l) →
    (∀ (a b v : Word), Leg x y z a → Leg x y z b → Q v → Q (Word.tri a b v)) → Q w

/-- a chain `C` with first leg `c`: a right comb at which no clause reads -/
def Chain (x y z C c : Word) : Prop :=
  ∀ (Q : Word → Word → Prop), (∀ (l : Word), Leg x y z l → Q l l) →
    (∀ (W e c d : Word), Q W e → Ok x y z c d → Ok x y z d e → Q (Word.tri c d W) c) → Q C c

/-- a normal form: `k` steps of the centre, then a chain -/
def NF (x y z v : Word) : Prop :=
  ∀ (Q : Word → Prop), (∀ (C c : Word), Chain x y z C c → Q C) → (∀ (u : Word), Q u → Q (Word.tri y x u)) → Q v

/-- `w` is tied to a right comb (the positive tie is inside the centre tie, `etie`) -/
def CombReach (x y z w : Word) : Prop := ∀ (R : Prop), (∀ (v : Word), Comb x y z v → TTie x y z w v → R) → R

section

variable {x y z : Word}

theorem comb_leg {l : Word} (h : Leg x y z l) : Comb x y z l := fun _ hl _ => hl l h

theorem comb_step {a b v : Word} (ha : Leg x y z a) (hb : Leg x y z b) (hv : Comb x y z v) :
    Comb x y z (Word.tri a b v) := fun Q hl hs => hs a b v ha hb (hv Q hl hs)

end

section

variable {x y z : Word}

/-- a leg, then a comb in the middle, then a comb: tied to a comb (the nesting tie `N2 ~ N3`, along `Comb`) -/
theorem comb_mid {c : Word} (hc : Comb x y z c) :
    ∀ (l V : Word), Leg x y z l → Comb x y z V → CombReach x y z (Word.tri l c V) :=
  hc (fun c => ∀ (l V : Word), Leg x y z l → Comb x y z V → CombReach x y z (Word.tri l c V))
    (fun m hm l V hl hV _ k => k (Word.tri l m V) (comb_step hl hm hV) (trefl (Word.tri l m V)))
    (fun d e f hd he hf l V hl hV R k => hf e V he hV R
      (fun v hv t => k (Word.tri l d v) (comb_step hl hd hv) (ttrans (tN23 l d e f V) (tpush t))))

/-- three combs in the act: tied to a comb (the lift, `N1 ~ N3`, along `Comb`) -/
theorem comb_tri {U : Word} (hU : Comb x y z U) :
    ∀ (c V : Word), Comb x y z c → Comb x y z V → CombReach x y z (Word.tri U c V) :=
  hU (fun U => ∀ (c V : Word), Comb x y z c → Comb x y z V → CombReach x y z (Word.tri U c V))
    (fun l hl _ V hc hV => comb_mid hc l V hl hV)
    (fun a b U' ha hb hU' c V hc hV R k => hU' c V hc hV R
      (fun v hv t => k (Word.tri a b v) (comb_step ha hb hv) (ttrans (tlift a b U' c V) (tpush t))))

/-- every written word is tied to a right comb of legs -/
theorem comb_of_spelled {w : Word} (h : Spelled x y z w) : CombReach x y z w :=
  h (CombReach x y z)
    (fun l hl _ k => k l (comb_leg hl) (trefl l))
    (fun _ _ _ hu hc hv R k => hu R (fun _ hU tu => hc R (fun C hC tc => hv R (fun V hV tv =>
      comb_tri hU C V hC hV R (fun w' hw t => k w' hw (ttrans (tcong tu tc tv) t))))))

end

end Tristar3

#print axioms Tristar3.comb_leg

#print axioms Tristar3.comb_step

#print axioms Tristar3.comb_mid

#print axioms Tristar3.comb_tri

#print axioms Tristar3.comb_of_spelled
