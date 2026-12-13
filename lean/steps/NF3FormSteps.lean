module

prelude
public import NF3Steps

/-!
# The normal form of the centre tie, at every count: the one-step part of NF3 that the article cites

Not kernel. `lean/steps/` holds exactly the one-step theorems that `lean/bridge/` imports or that the article cites,
with the one-step theorems and definitions they use; here `nf_spelled` (Theorem `thm:nf`) and what it uses of the part
of `NF3` that the kernel leaves out. Each rests on a least predicate classed `ONESTEP` by
`lean/axioms/AuditDeep.lean`: the right comb and the chain, built one act at a time.

**The statement.** `nf_spelled`: every word written from the three legs (`Spelled`) is tied by the centre tie to a
word in normal form (`NF`): `k` steps of the centre `[y x [y x [... C]]]` followed by a chain `C`, a right comb of
legs at which no clause reads (`Ok` of `NF3`).

**The proof.** Every induction is the application of a generated relation, with no recursor and no case split on words:
- `comb_of_spelled` (`NF3Steps`): every written word is tied to a right comb of legs;
- `nf_all`: every right comb is tied to a normal form, by putting its pairs in front one at a time (`prepend`);
- `prepend`: a pair in front of `delta^k C` passes through the `k` steps of the centre (`pass_ex` of `NF3`), then
  meets the chain `C` (`base_all`, from `base4_all` and `base3_all` over the cases `base4_*`, `base3_*` of `NF3`);
- `chain_leg`, `chain_step`, `nf_chain`, `nf_delta`: the clauses of `Chain` and `NF` as theorems; `Reach`: a word tied
  to a normal form, in continuation form.

That two normal forms are never tied is a fact of the free model; as a theorem it would deny, so it is not stated.

Under `prelude`, no inductive type, no recursor, no axiom. Imported by nothing in `lean/ternary/` or
`lean/letters/`, whose files import only files of their own folder (`lean/check.sh` checks it).
-/

@[expose] public section

namespace Tristar3

/-- `w` reaches a normal form under the centre tie -/
def Reach (x y z w : Word) : Prop := ∀ (R : Prop), (∀ (v : Word), NF x y z v → TTie x y z w v → R) → R

section

variable {x y z : Word}

theorem chain_leg {l : Word} (h : Leg x y z l) : Chain x y z l l := fun _ hl _ => hl l h

theorem chain_step {W e c d : Word} (h : Chain x y z W e) (f : Ok x y z c d) (g : Ok x y z d e) :
    Chain x y z (Word.tri c d W) c := fun Q hl hs => hs W e c d (h Q hl hs) f g

theorem nf_chain {C c : Word} (h : Chain x y z C c) : NF x y z C := fun _ hc _ => hc C c h

theorem nf_delta {u : Word} (h : NF x y z u) : NF x y z (Word.tri y x u) := fun Q hc hd => hd u (h Q hc hd)

end

section

variable {x y z : Word}

/-- a pair in front of a chain of three or more legs reaches a normal form -/
theorem base4_all {W e c d : Word} (hW : Chain x y z W e) (f : Ok x y z c d) (g : Ok x y z d e) :
    ∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b (Word.tri c d W)) :=
  f (fun c d => Ok x y z d e → ∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b (Word.tri c d W)))
    (fun g _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b (Word.tri x x W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri x b (Word.tri x x W)))
          (fun _ k => k (Word.tri x x (Word.tri x x W)) (nf_chain (chain_step (chain_step hW ok_xx g) ok_xx ok_xx)) (trefl (Word.tri x x (Word.tri x x W))))
          (fun _ k => k (Word.tri y x (Word.tri y x W)) (nf_delta (nf_delta (nf_chain hW))) (base4_xyxx W))
          (fun _ k => k (Word.tri y x (Word.tri x x W)) (nf_delta (nf_chain (chain_step hW ok_xx g))) (base4_xzxx W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri y b (Word.tri x x W)))
          (fun _ k => k (Word.tri y x (Word.tri x x W)) (nf_delta (nf_chain (chain_step hW ok_xx g))) (base4_yxxx W))
          (fun _ k => k (Word.tri y x (Word.tri z x W)) (nf_delta (nf_chain (chain_step hW ok_zx g))) (base4_yyxx W))
          (fun _ k => k (Word.tri y z (Word.tri x x W)) (nf_chain (chain_step (chain_step hW ok_xx g) ok_yz ok_zx)) (trefl (Word.tri y z (Word.tri x x W)))))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri z b (Word.tri x x W)))
          (fun _ k => k (Word.tri z x (Word.tri x x W)) (nf_chain (chain_step (chain_step hW ok_xx g) ok_zx ok_xx)) (trefl (Word.tri z x (Word.tri x x W))))
          (fun _ k => k (Word.tri y x (Word.tri x x W)) (nf_delta (nf_chain (chain_step hW ok_xx g))) (base4_zyxx W))
          (fun _ k => k (Word.tri z z (Word.tri x x W)) (nf_chain (chain_step (chain_step hW ok_xx g) ok_zz ok_zx)) (trefl (Word.tri z z (Word.tri x x W)))))
      b hb)
    (fun g _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b (Word.tri x y W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri x b (Word.tri x y W)))
          (fun _ k => k (Word.tri x x (Word.tri x y W)) (nf_chain (chain_step (chain_step hW ok_xy g) ok_xx ok_xx)) (trefl (Word.tri x x (Word.tri x y W))))
          (fun _ k => k (Word.tri y x (Word.tri y y W)) (nf_delta (nf_chain (chain_step hW ok_yy g))) (base4_xyxy W))
          (fun _ k => k (Word.tri y x (Word.tri x y W)) (nf_delta (nf_chain (chain_step hW ok_xy g))) (base4_xzxy W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri y b (Word.tri x y W)))
          (fun _ k => k (Word.tri y x (Word.tri x y W)) (nf_delta (nf_chain (chain_step hW ok_xy g))) (base4_yxxy W))
          (fun _ k => k (Word.tri y x (Word.tri y x W)) (nf_delta (nf_delta (nf_chain hW))) (base4_yyxy W))
          (fun _ k => k (Word.tri y z (Word.tri x y W)) (nf_chain (chain_step (chain_step hW ok_xy g) ok_yz ok_zx)) (trefl (Word.tri y z (Word.tri x y W)))))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri z b (Word.tri x y W)))
          (fun _ k => k (Word.tri z x (Word.tri x y W)) (nf_chain (chain_step (chain_step hW ok_xy g) ok_zx ok_xx)) (trefl (Word.tri z x (Word.tri x y W))))
          (fun _ k => k (Word.tri y x (Word.tri x y W)) (nf_delta (nf_chain (chain_step hW ok_xy g))) (base4_zyxy W))
          (fun _ k => k (Word.tri z z (Word.tri x y W)) (nf_chain (chain_step (chain_step hW ok_xy g) ok_zz ok_zx)) (trefl (Word.tri z z (Word.tri x y W)))))
      b hb)
    (fun g _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b (Word.tri y y W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri x b (Word.tri y y W)))
          (fun _ k => k (Word.tri x x (Word.tri y y W)) (nf_chain (chain_step (chain_step hW ok_yy g) ok_xx ok_xy)) (trefl (Word.tri x x (Word.tri y y W))))
          (fun _ k => k (Word.tri x y (Word.tri y y W)) (nf_chain (chain_step (chain_step hW ok_yy g) ok_xy ok_yy)) (trefl (Word.tri x y (Word.tri y y W))))
          (fun _ k => k (Word.tri y x (Word.tri y y W)) (nf_delta (nf_chain (chain_step hW ok_yy g))) (base4_xzyy W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri y b (Word.tri y y W)))
          (fun _ k => k (Word.tri y x (Word.tri y y W)) (nf_delta (nf_chain (chain_step hW ok_yy g))) (base4_yxyy W))
          (fun _ k => k (Word.tri y y (Word.tri y y W)) (nf_chain (chain_step (chain_step hW ok_yy g) ok_yy ok_yy)) (trefl (Word.tri y y (Word.tri y y W))))
          (fun _ k => k (Word.tri y x (Word.tri y x W)) (nf_delta (nf_delta (nf_chain hW))) (base4_yzyy W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri z b (Word.tri y y W)))
          (fun _ k => k (Word.tri z x (Word.tri y y W)) (nf_chain (chain_step (chain_step hW ok_yy g) ok_zx ok_xy)) (trefl (Word.tri z x (Word.tri y y W))))
          (fun _ k => k (Word.tri y x (Word.tri y y W)) (nf_delta (nf_chain (chain_step hW ok_yy g))) (base4_zyyy W))
          (fun _ k => k (Word.tri y x (Word.tri x y W)) (nf_delta (nf_chain (chain_step hW ok_xy g))) (base4_zzyy W)))
      b hb)
    (fun g _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b (Word.tri y z W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri x b (Word.tri y z W)))
          (fun _ k => k (Word.tri x x (Word.tri y z W)) (nf_chain (chain_step (chain_step hW ok_yz g) ok_xx ok_xy)) (trefl (Word.tri x x (Word.tri y z W))))
          (fun _ k => k (Word.tri x y (Word.tri y z W)) (nf_chain (chain_step (chain_step hW ok_yz g) ok_xy ok_yy)) (trefl (Word.tri x y (Word.tri y z W))))
          (fun _ k => k (Word.tri y x (Word.tri y z W)) (nf_delta (nf_chain (chain_step hW ok_yz g))) (base4_xzyz W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri y b (Word.tri y z W)))
          (fun _ k => k (Word.tri y x (Word.tri y z W)) (nf_delta (nf_chain (chain_step hW ok_yz g))) (base4_yxyz W))
          (fun _ k => k (Word.tri y y (Word.tri y z W)) (nf_chain (chain_step (chain_step hW ok_yz g) ok_yy ok_yy)) (trefl (Word.tri y y (Word.tri y z W))))
          (fun _ k => k (Word.tri y x (Word.tri z z W)) (nf_delta (nf_chain (chain_step hW ok_zz g))) (base4_yzyz W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri z b (Word.tri y z W)))
          (fun _ k => k (Word.tri z x (Word.tri y z W)) (nf_chain (chain_step (chain_step hW ok_yz g) ok_zx ok_xy)) (trefl (Word.tri z x (Word.tri y z W))))
          (fun _ k => k (Word.tri y x (Word.tri y z W)) (nf_delta (nf_chain (chain_step hW ok_yz g))) (base4_zyyz W))
          (fun _ k => k (Word.tri y x (Word.tri y x W)) (nf_delta (nf_delta (nf_chain hW))) (base4_zzyz W)))
      b hb)
    (fun g _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b (Word.tri z z W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri x b (Word.tri z z W)))
          (fun _ k => k (Word.tri y x (Word.tri y z W)) (nf_delta (nf_chain (chain_step hW ok_yz g))) (base4_xxzz W))
          (fun _ k => k (Word.tri x y (Word.tri z z W)) (nf_chain (chain_step (chain_step hW ok_zz g) ok_xy ok_yz)) (trefl (Word.tri x y (Word.tri z z W))))
          (fun _ k => k (Word.tri y x (Word.tri z z W)) (nf_delta (nf_chain (chain_step hW ok_zz g))) (base4_xzzz W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri y b (Word.tri z z W)))
          (fun _ k => k (Word.tri y x (Word.tri z z W)) (nf_delta (nf_chain (chain_step hW ok_zz g))) (base4_yxzz W))
          (fun _ k => k (Word.tri y y (Word.tri z z W)) (nf_chain (chain_step (chain_step hW ok_zz g) ok_yy ok_yz)) (trefl (Word.tri y y (Word.tri z z W))))
          (fun _ k => k (Word.tri y z (Word.tri z z W)) (nf_chain (chain_step (chain_step hW ok_zz g) ok_yz ok_zz)) (trefl (Word.tri y z (Word.tri z z W)))))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri z b (Word.tri z z W)))
          (fun _ k => k (Word.tri y x (Word.tri y x W)) (nf_delta (nf_delta (nf_chain hW))) (base4_zxzz W))
          (fun _ k => k (Word.tri y x (Word.tri z z W)) (nf_delta (nf_chain (chain_step hW ok_zz g))) (base4_zyzz W))
          (fun _ k => k (Word.tri z z (Word.tri z z W)) (nf_chain (chain_step (chain_step hW ok_zz g) ok_zz ok_zz)) (trefl (Word.tri z z (Word.tri z z W)))))
      b hb)
    (fun g _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b (Word.tri z x W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri x b (Word.tri z x W)))
          (fun _ k => k (Word.tri y x (Word.tri y x W)) (nf_delta (nf_delta (nf_chain hW))) (base4_xxzx W))
          (fun _ k => k (Word.tri x y (Word.tri z x W)) (nf_chain (chain_step (chain_step hW ok_zx g) ok_xy ok_yz)) (trefl (Word.tri x y (Word.tri z x W))))
          (fun _ k => k (Word.tri y x (Word.tri z x W)) (nf_delta (nf_chain (chain_step hW ok_zx g))) (base4_xzzx W)))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri y b (Word.tri z x W)))
          (fun _ k => k (Word.tri y x (Word.tri z x W)) (nf_delta (nf_chain (chain_step hW ok_zx g))) (base4_yxzx W))
          (fun _ k => k (Word.tri y y (Word.tri z x W)) (nf_chain (chain_step (chain_step hW ok_zx g) ok_yy ok_yz)) (trefl (Word.tri y y (Word.tri z x W))))
          (fun _ k => k (Word.tri y z (Word.tri z x W)) (nf_chain (chain_step (chain_step hW ok_zx g) ok_yz ok_zz)) (trefl (Word.tri y z (Word.tri z x W)))))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri z b (Word.tri z x W)))
          (fun _ k => k (Word.tri y x (Word.tri x x W)) (nf_delta (nf_chain (chain_step hW ok_xx g))) (base4_zxzx W))
          (fun _ k => k (Word.tri y x (Word.tri z x W)) (nf_delta (nf_chain (chain_step hW ok_zx g))) (base4_zyzx W))
          (fun _ k => k (Word.tri z z (Word.tri z x W)) (nf_chain (chain_step (chain_step hW ok_zx g) ok_zz ok_zz)) (trefl (Word.tri z z (Word.tri z x W)))))
      b hb)
    g

/-- a pair in front of one leg reaches a normal form -/
theorem base3_all {l : Word} (hl : Leg x y z l) :
    ∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b l) :=
  hl (fun l => ∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b l))
    (fun _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b x))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri x b x))
          (fun _ k => k (Word.tri x x x) (nf_chain (chain_step (chain_leg leg_x) ok_xx ok_xx)) (trefl (Word.tri x x x)))
          (fun _ k => k (Word.tri y x y) (nf_delta (nf_chain (chain_leg leg_y))) base3_xyx)
          (fun _ k => k (Word.tri y x x) (nf_delta (nf_chain (chain_leg leg_x))) base3_xzx))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri y b x))
          (fun _ k => k (Word.tri y x x) (nf_delta (nf_chain (chain_leg leg_x))) base3_yxx)
          (fun _ k => k (Word.tri y x z) (nf_delta (nf_chain (chain_leg leg_z))) base3_yyx)
          (fun _ k => k (Word.tri y z x) (nf_chain (chain_step (chain_leg leg_x) ok_yz ok_zx)) (trefl (Word.tri y z x))))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri z b x))
          (fun _ k => k (Word.tri z x x) (nf_chain (chain_step (chain_leg leg_x) ok_zx ok_xx)) (trefl (Word.tri z x x)))
          (fun _ k => k (Word.tri y x x) (nf_delta (nf_chain (chain_leg leg_x))) base3_zyx)
          (fun _ k => k (Word.tri z z x) (nf_chain (chain_step (chain_leg leg_x) ok_zz ok_zx)) (trefl (Word.tri z z x))))
      b hb)
    (fun _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b y))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri x b y))
          (fun _ k => k (Word.tri x x y) (nf_chain (chain_step (chain_leg leg_y) ok_xx ok_xy)) (trefl (Word.tri x x y)))
          (fun _ k => k (Word.tri x y y) (nf_chain (chain_step (chain_leg leg_y) ok_xy ok_yy)) (trefl (Word.tri x y y)))
          (fun _ k => k (Word.tri y x y) (nf_delta (nf_chain (chain_leg leg_y))) base3_xzy))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri y b y))
          (fun _ k => k (Word.tri y x y) (nf_delta (nf_chain (chain_leg leg_y))) base3_yxy)
          (fun _ k => k (Word.tri y y y) (nf_chain (chain_step (chain_leg leg_y) ok_yy ok_yy)) (trefl (Word.tri y y y)))
          (fun _ k => k (Word.tri y x z) (nf_delta (nf_chain (chain_leg leg_z))) base3_yzy))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri z b y))
          (fun _ k => k (Word.tri z x y) (nf_chain (chain_step (chain_leg leg_y) ok_zx ok_xy)) (trefl (Word.tri z x y)))
          (fun _ k => k (Word.tri y x y) (nf_delta (nf_chain (chain_leg leg_y))) base3_zyy)
          (fun _ k => k (Word.tri y x x) (nf_delta (nf_chain (chain_leg leg_x))) base3_zzy))
      b hb)
    (fun _ b ha hb => ha (fun a => ∀ (b : Word), Leg x y z b → Reach x y z (Word.tri a b z))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri x b z))
          (fun _ k => k (Word.tri y x y) (nf_delta (nf_chain (chain_leg leg_y))) base3_xxz)
          (fun _ k => k (Word.tri x y z) (nf_chain (chain_step (chain_leg leg_z) ok_xy ok_yz)) (trefl (Word.tri x y z)))
          (fun _ k => k (Word.tri y x z) (nf_delta (nf_chain (chain_leg leg_z))) base3_xzz))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri y b z))
          (fun _ k => k (Word.tri y x z) (nf_delta (nf_chain (chain_leg leg_z))) base3_yxz)
          (fun _ k => k (Word.tri y y z) (nf_chain (chain_step (chain_leg leg_z) ok_yy ok_yz)) (trefl (Word.tri y y z)))
          (fun _ k => k (Word.tri y z z) (nf_chain (chain_step (chain_leg leg_z) ok_yz ok_zz)) (trefl (Word.tri y z z))))
        (fun _ hb => hb (fun b => Reach x y z (Word.tri z b z))
          (fun _ k => k (Word.tri y x x) (nf_delta (nf_chain (chain_leg leg_x))) base3_zxz)
          (fun _ k => k (Word.tri y x z) (nf_delta (nf_chain (chain_leg leg_z))) base3_zyz)
          (fun _ k => k (Word.tri z z z) (nf_chain (chain_step (chain_leg leg_z) ok_zz ok_zz)) (trefl (Word.tri z z z))))
      b hb)

/-- a pair in front of a chain reaches a normal form (induction along `Chain`, the chain carried with it) -/
theorem base_all {C c : Word} (h : Chain x y z C c) :
    ∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b C) :=
  h (fun C c => Both (Chain x y z C c)
      (∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b C)))
    (fun _ hl _ k => k (chain_leg hl) (base3_all hl))
    (fun _ _ _ _ hM f g _ k => hM _ (fun hW _ => k (chain_step hW f g) (base4_all hW f g)))
    _ (fun _ q => q)

/-- a pair in front of a normal form reaches a normal form (induction along `NF`) -/
theorem prepend {v : Word} (h : NF x y z v) :
    ∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b v) :=
  h (fun v => ∀ (a b : Word), Leg x y z a → Leg x y z b → Reach x y z (Word.tri a b v))
    (fun _ _ hC => base_all hC)
    (fun u hu _ _ ha hb R k => pass_ex u ha hb R
      (fun a' b' ha' hb' t => hu a' b' ha' hb' R
        (fun v' hn t' => k (Word.tri y x v') (nf_delta hn) (ttrans t (tpush t')))))

/-- every right comb of legs is tied to a normal form (induction along `Comb`) -/
theorem nf_all {w : Word} (h : Comb x y z w) : Reach x y z w :=
  h (Reach x y z)
    (fun l hl _ k => k l (nf_chain (chain_leg hl)) (trefl l))
    (fun a b _ ha hb hv R k => hv R (fun _ hn t =>
      prepend hn a b ha hb R (fun v'' hn' t' => k v'' hn' (ttrans (tpush t) t'))))

/-- **every written word is tied to a normal form**, at every count -/
theorem nf_spelled {w : Word} (h : Spelled x y z w) : Reach x y z w :=
  fun R k => comb_of_spelled h R (fun _ hv t => nf_all hv R (fun v' hn t' => k v' hn (ttrans t t')))

end

end Tristar3

#print axioms Tristar3.chain_leg

#print axioms Tristar3.chain_step

#print axioms Tristar3.nf_chain

#print axioms Tristar3.nf_delta

#print axioms Tristar3.base4_all

#print axioms Tristar3.base3_all

#print axioms Tristar3.base_all

#print axioms Tristar3.prepend

#print axioms Tristar3.nf_all

#print axioms Tristar3.nf_spelled
