module

public import Free3

/-!
# Bridge: the starred writing, for the results stated in it (Lemma `lem:strings`, the reading back of the 16)

**A bridge**, as `Free3`: Lean's core library and inductive types, facts of the model, no axiom.

**The starred writing.** The kernel reads every place of the act alike. The starred writing reads the middle place of
every act through the duality; it is the image of the plain one under `ψ`, which mirrors the content of every middle
place, and has the same classes. Its rules are the lift `[[a b c] d e] ~ [a b [c d e]]` and the centre rule
`[c [d e f] g] ~ [c f [e d g]]` (the image of the nesting tie under `ψ`), with the congruence; its clauses are those
of the kernel's ties with every middle letter read through the duality.

`Strings16` and `Read16` state `lem:strings` and the reading back of the 16 in this writing: their coloured model reads
the middle place backwards, and the ties with one centre whose coloured model it is are those whose return maps are
involutions. In the plain writing the coloured model reads every place forwards, and the family it fits is another.
So this file states, for those two files and for `Rho3`:
- `TTieS`: the centre tie in the starred writing, its front clause `[y z w] ~ [x x w] ~ [z y w]` and back clause
  `[w x y] ~ [w z z] ~ [w y x]`;
- `OTieS`: the tie with one centre in the starred writing, front pairs `[x px w] ~ [y py w] ~ [z pz w]`, back pairs
  `[w qx x] ~ [w qy y] ~ [w qz z]`, with its rules as theorems (`oreflS`, ..., `ocentreS`, `of1S`, ..., `ob2S`);
- `ttie_otieS`, `otie_ttieS`: the starred centre tie is the starred tie with one centre whose return maps are `(y z)`
  and `(x y)`;
- `ocomb_of_spelledS`: every written word is tied by `OTieS` to a right comb of legs, by its lift and its centre rule.
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-- the centre tie in the starred writing -/
def TTieS (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e))) →
    (∀ (c d e f g : Word), R (Word.tri c (Word.tri d e f) g) (Word.tri c f (Word.tri e d g))) →
    (∀ (w : Word), R (Word.tri y z w) (Word.tri x x w)) →
    (∀ (w : Word), R (Word.tri x x w) (Word.tri z y w)) →
    (∀ (w : Word), R (Word.tri w x y) (Word.tri w z z)) →
    (∀ (w : Word), R (Word.tri w z z) (Word.tri w y x)) →
    R u v

/-- the tie with one centre in the starred writing -/
def OTieS (x y z px py pz qx qy qz : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e))) →
    (∀ (c d e f g : Word), R (Word.tri c (Word.tri d e f) g) (Word.tri c f (Word.tri e d g))) →
    (∀ (w : Word), R (Word.tri x px w) (Word.tri y py w)) →
    (∀ (w : Word), R (Word.tri y py w) (Word.tri z pz w)) →
    (∀ (w : Word), R (Word.tri w qx x) (Word.tri w qy y)) →
    (∀ (w : Word), R (Word.tri w qy y) (Word.tri w qz z)) →
    R u v

section
variable {x y z px py pz qx qy qz : Word}

/-! ## The rules of `TTieS` used by `otie_ttieS` -/

theorem treflS (w : Word) : TTieS x y z w w := fun _ r _ _ _ _ _ _ _ _ => r w

theorem tmeetS {s a c : Word} (h : TTieS x y z s a) (k : TTieS x y z s c) : TTieS x y z a c :=
  fun R r m g l e f1 f2 b1 b2 => m (h R r m g l e f1 f2 b1 b2) (k R r m g l e f1 f2 b1 b2)

theorem tbackS {a b : Word} (h : TTieS x y z a b) : TTieS x y z b a := tmeetS h (treflS a)

theorem ttransS {a b c : Word} (h : TTieS x y z a b) (k : TTieS x y z b c) : TTieS x y z a c :=
  tmeetS (tbackS h) k

theorem tcongS {u u' c c' v v' : Word} (hu : TTieS x y z u u') (hc : TTieS x y z c c') (hv : TTieS x y z v v') :
    TTieS x y z (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m g l e f1 f2 b1 b2 => g (hu R r m g l e f1 f2 b1 b2) (hc R r m g l e f1 f2 b1 b2) (hv R r m g l e f1 f2 b1 b2)

theorem tliftS (a b c d e : Word) : TTieS x y z (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  fun _ _ _ _ l _ _ _ _ _ => l a b c d e

theorem tcentreS (c d e f g : Word) : TTieS x y z (Word.tri c (Word.tri d e f) g) (Word.tri c f (Word.tri e d g)) :=
  fun _ _ _ _ _ k _ _ _ _ => k c d e f g

theorem tF1S (w : Word) : TTieS x y z (Word.tri y z w) (Word.tri x x w) := fun _ _ _ _ _ _ f _ _ _ => f w

theorem tF2S (w : Word) : TTieS x y z (Word.tri x x w) (Word.tri z y w) := fun _ _ _ _ _ _ _ f _ _ => f w

theorem tB1S (w : Word) : TTieS x y z (Word.tri w x y) (Word.tri w z z) := fun _ _ _ _ _ _ _ _ b _ => b w

theorem tB2S (w : Word) : TTieS x y z (Word.tri w z z) (Word.tri w y x) := fun _ _ _ _ _ _ _ _ _ b => b w

/-! ## The rules of `OTieS` as theorems -/

theorem oreflS (w : Word) : OTieS x y z px py pz qx qy qz w w := fun _ r _ _ _ _ _ _ _ _ => r w

theorem omeetS {s a c : Word} (h : OTieS x y z px py pz qx qy qz s a) (k : OTieS x y z px py pz qx qy qz s c) :
    OTieS x y z px py pz qx qy qz a c :=
  fun R r m g l e f1 f2 b1 b2 => m (h R r m g l e f1 f2 b1 b2) (k R r m g l e f1 f2 b1 b2)

theorem obackS {a b : Word} (h : OTieS x y z px py pz qx qy qz a b) : OTieS x y z px py pz qx qy qz b a :=
  omeetS h (oreflS a)

theorem otransS {a b c : Word} (h : OTieS x y z px py pz qx qy qz a b) (k : OTieS x y z px py pz qx qy qz b c) :
    OTieS x y z px py pz qx qy qz a c :=
  omeetS (obackS h) k

theorem ocongS {u u' c c' v v' : Word} (hu : OTieS x y z px py pz qx qy qz u u')
    (hc : OTieS x y z px py pz qx qy qz c c') (hv : OTieS x y z px py pz qx qy qz v v') :
    OTieS x y z px py pz qx qy qz (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m g l e f1 f2 b1 b2 => g (hu R r m g l e f1 f2 b1 b2) (hc R r m g l e f1 f2 b1 b2) (hv R r m g l e f1 f2 b1 b2)

/-- a tie carried into the third place -/
theorem opushS {v v' : Word} (a b : Word) (h : OTieS x y z px py pz qx qy qz v v') :
    OTieS x y z px py pz qx qy qz (Word.tri a b v) (Word.tri a b v') :=
  ocongS (oreflS a) (oreflS b) h

theorem oliftS (a b c d e : Word) :
    OTieS x y z px py pz qx qy qz (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  fun _ _ _ _ l _ _ _ _ _ => l a b c d e

theorem ocentreS (c d e f g : Word) :
    OTieS x y z px py pz qx qy qz (Word.tri c (Word.tri d e f) g) (Word.tri c f (Word.tri e d g)) :=
  fun _ _ _ _ _ k _ _ _ _ => k c d e f g

theorem of1S (w : Word) : OTieS x y z px py pz qx qy qz (Word.tri x px w) (Word.tri y py w) :=
  fun _ _ _ _ _ _ f _ _ _ => f w

theorem of2S (w : Word) : OTieS x y z px py pz qx qy qz (Word.tri y py w) (Word.tri z pz w) :=
  fun _ _ _ _ _ _ _ f _ _ => f w

theorem ob1S (w : Word) : OTieS x y z px py pz qx qy qz (Word.tri w qx x) (Word.tri w qy y) :=
  fun _ _ _ _ _ _ _ _ b _ => b w

theorem ob2S (w : Word) : OTieS x y z px py pz qx qy qz (Word.tri w qy y) (Word.tri w qz z) :=
  fun _ _ _ _ _ _ _ _ _ b => b w

/-! ## The starred centre tie is a starred tie with one centre -/

/-- the starred centre tie: front return map `(y z)`, back return map `(x y)` -/
theorem ttie_otieS {u v : Word} (h : TTieS x y z u v) : OTieS x y z x z y y x z u v :=
  h (OTieS x y z x z y y x z) oreflS omeetS ocongS oliftS ocentreS
    (fun w => obackS (of1S w)) (fun w => otransS (of1S w) (of2S w))
    ob2S (fun w => obackS (otransS (ob1S w) (ob2S w)))

/-- the starred tie with one centre whose return maps are `(y z)` and `(x y)` is inside the starred centre tie -/
theorem otie_ttieS {u v : Word} (h : OTieS x y z x z y y x z u v) : TTieS x y z u v :=
  h (TTieS x y z) treflS tmeetS tcongS tliftS tcentreS
    (fun w => tbackS (x := x) (y := y) (z := z) (tF1S w)) (fun w => ttransS (tF1S w) (tF2S w))
    (fun w => tbackS (ttransS (tB1S w) (tB2S w))) tB1S

/-! ## Every written word is tied to a right comb, by the lift and the centre rule -/

/-- a word tied by `OTieS` to a right comb of legs -/
def OCombReachS (x y z px py pz qx qy qz w : Word) : Prop :=
  ∀ (R : Prop), (∀ (v : Word), Comb x y z v → OTieS x y z px py pz qx qy qz w v → R) → R

/-- a leg, then a comb in the middle, then a comb: tied to a comb (the centre rule, along `Comb`) -/
theorem ocomb_midS {c : Word} (hc : Comb x y z c) :
    ∀ (l V : Word), Leg x y z l → Comb x y z V → OCombReachS x y z px py pz qx qy qz (Word.tri l c V) :=
  hc (fun c => ∀ (l V : Word), Leg x y z l → Comb x y z V → OCombReachS x y z px py pz qx qy qz (Word.tri l c V))
    (fun m hm l V hl hV _ k => k (Word.tri l m V) (comb_step hl hm hV) (oreflS (Word.tri l m V)))
    (fun d e f hd he hf l V hl hV R k => hf l (Word.tri e d V) hl (comb_step he hd hV) R
      (fun v hv t => k v hv (otransS (ocentreS l d e f V) t)))

/-- three combs in the act: tied to a comb (the lift, along `Comb`) -/
theorem ocomb_triS {U : Word} (hU : Comb x y z U) :
    ∀ (c V : Word), Comb x y z c → Comb x y z V → OCombReachS x y z px py pz qx qy qz (Word.tri U c V) :=
  hU (fun U => ∀ (c V : Word), Comb x y z c → Comb x y z V → OCombReachS x y z px py pz qx qy qz (Word.tri U c V))
    (fun l hl _ V hc hV => ocomb_midS hc l V hl hV)
    (fun a b U' ha hb hU' c V hc hV R k => hU' c V hc hV R
      (fun v hv t => k (Word.tri a b v) (comb_step ha hb hv) (otransS (oliftS a b U' c V) (opushS a b t))))

/-- **every written word is tied by `OTieS` to a right comb of legs**, by its lift and its centre rule alone -/
theorem ocomb_of_spelledS {w : Word} (h : Spelled x y z w) : OCombReachS x y z px py pz qx qy qz w :=
  h (OCombReachS x y z px py pz qx qy qz)
    (fun l hl _ k => k l (comb_leg hl) (oreflS l))
    (fun _ _ _ hu hc hv R k => hu R (fun _ hU tu => hc R (fun C hC tc => hv R (fun V hV tv =>
      ocomb_triS hU C V hC hV R (fun w' hw t => k w' hw (otransS (ocongS tu tc tv) t))))))

end

#print axioms treflS
#print axioms tmeetS
#print axioms tbackS
#print axioms ttransS
#print axioms tcongS
#print axioms tliftS
#print axioms tcentreS
#print axioms tF1S
#print axioms tF2S
#print axioms tB1S
#print axioms tB2S
#print axioms oreflS
#print axioms omeetS
#print axioms obackS
#print axioms otransS
#print axioms ocongS
#print axioms opushS
#print axioms oliftS
#print axioms ocentreS
#print axioms of1S
#print axioms of2S
#print axioms ob1S
#print axioms ob2S
#print axioms ttie_otieS
#print axioms otie_ttieS
#print axioms ocomb_midS
#print axioms ocomb_triS
#print axioms ocomb_of_spelledS

end Tristar3.Bridge
