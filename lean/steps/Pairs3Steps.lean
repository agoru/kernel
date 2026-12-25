module

prelude
public import Pairs3
public import NF3Steps

/-!
# Every written word is tied to a right comb by the positive tie: the one-step part of Pairs3

Not kernel. `lean/steps/` holds exactly the one-step theorems that `lean/bridge/` imports,
with the one-step theorems and definitions they use; here those of the part of `Pairs3` that the kernel leaves out.
Each rests on a least predicate whose induction goes one step at a time: the right comb, built one act
at a time.

- `ECombReach`: a word tied by the positive tie to a right comb of loads, in continuation form.
- `ecomb_mid`, `ecomb_tri`, `ecomb_of_spelled`: every word written from the loads is tied by the positive tie to a right
  comb of loads, by its nesting tie alone; `ocomb_of_spelled`: so by every tie with one centre.

Under `prelude`, no inductive type declared, no recursor named, no axiom. Imported by no file of `lean/ternary/`,
whose files import only files of their own folder (`lean/check.sh` checks it).
-/

@[expose] public section

namespace Tristar3

section

variable {x y z px py pz qx qy qz : Word}

/-- a word tied by the positive tie to a right comb of loads -/
def ECombReach (x y z w : Word) : Prop := ∀ (R : Prop), (∀ (v : Word), Comb x y z v → ETie w v → R) → R

/-- a load, then a comb in the middle, then a comb: tied to a comb (the nesting tie `N2 ~ N3`, along `Comb`) -/
theorem ecomb_mid {c : Word} (hc : Comb x y z c) :
    ∀ (l V : Word), Load x y z l → Comb x y z V → ECombReach x y z (Word.tri l c V) :=
  hc (fun c => ∀ (l V : Word), Load x y z l → Comb x y z V → ECombReach x y z (Word.tri l c V))
    (fun m hm l V hl hV _ k => k (Word.tri l m V) (comb_step hl hm hV) (erefl (Word.tri l m V)))
    (fun d e f hd he hf l V hl hV R k => hf e V he hV R
      (fun v hv t => k (Word.tri l d v) (comb_step hl hd hv)
        (etrans (eN23 l d e f V) (econg (erefl l) (erefl d) t))))

/-- three combs in the act: tied to a comb (the lift, `N1 ~ N3`, along `Comb`) -/
theorem ecomb_tri {U : Word} (hU : Comb x y z U) :
    ∀ (c V : Word), Comb x y z c → Comb x y z V → ECombReach x y z (Word.tri U c V) :=
  hU (fun U => ∀ (c V : Word), Comb x y z c → Comb x y z V → ECombReach x y z (Word.tri U c V))
    (fun l hl _ V hc hV => ecomb_mid hc l V hl hV)
    (fun a b U' ha hb hU' c V hc hV R k => hU' c V hc hV R
      (fun v hv t => k (Word.tri a b v) (comb_step ha hb hv)
        (etrans (elift a b U' c V) (econg (erefl a) (erefl b) t))))

/-- **every written word is tied to a right comb of loads by the positive tie** -/
theorem ecomb_of_spelled {w : Word} (h : Spelled x y z w) : ECombReach x y z w :=
  h (ECombReach x y z)
    (fun l hl _ k => k l (comb_load hl) (erefl l))
    (fun _ _ _ hu hc hv R k => hu R (fun _ hU tu => hc R (fun Ch hC tc => hv R (fun V hV tv =>
      ecomb_tri hU Ch V hC hV R (fun w' hw t => k w' hw (etrans (econg tu tc tv) t))))))

/-- every written word is tied to a right comb of loads by every tie with one centre -/
theorem ocomb_of_spelled {w : Word} (h : Spelled x y z w) :
    ∀ (R : Prop), (∀ (v : Word), Comb x y z v → OTie x y z px py pz qx qy qz w v → R) → R :=
  fun R k => ecomb_of_spelled h R (fun v hv t => k v hv (otie_e t))

end

#print axioms ecomb_mid

#print axioms ecomb_tri

#print axioms ecomb_of_spelled

#print axioms ocomb_of_spelled

end Tristar3
