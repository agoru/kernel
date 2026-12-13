module

prelude
public import NF3

/-!
# The ties with one centre

In the plain writing. A tie with one centre ties the three legs through one step on each side. At the front it ties
the three pairs `[x px w]`, `[y py w]`, `[z pz w]`, one led by each leg, and at the back the three pairs `[w qx x]`,
`[w qy y]`, `[w qz z]`, one ended by each leg, at every word `w`. The words `px`, `py`, `pz` are the images of the legs
under the front return map, and `qx`, `qy`, `qz` under the back return map; nothing of the centre tie is put into the
definition (`OTie`).

Every theorem here passes the core gate of `lean/check.sh`: it rests on none of the marks `REC`, `NAT`, `STEP`, `MAPS`,
`PAIR`, `CARRIER`, `ONESTEP` and `EMPTY`, as `lean/axioms/AuditDeep.lean` defines them. That every word written from
the legs is tied by the positive tie to a right comb (`ecomb_of_spelled`, `ocomb_of_spelled`) reads the comb one act at
a time, a least predicate classed `ONESTEP`: it is in `lean/steps/Pairs3Steps.lean`, which the bridge imports and no
kernel file does.

**What is compiled here** (all under `prelude`, `#print axioms` empty):
- the rules of the positive tie and the four clauses, as theorems of `OTie` (`orefl`, `otrans`, `ocong`, `oN12`,
  `oN23`, `olift`, ...), and the positive tie inside every tie with one centre (`otie_e`);
- `ttie_otie`, `otie_ttie`: the centre tie is the tie with one centre whose front return map is the 3-cycle
  `x -> z -> y -> x` and whose back return map is its inverse `x -> y -> z -> x`: read plainly, the centre's three
  writings `yx`, `xz`, `zy` lead with each leg once and end with each leg once;
- `otie_s12`, `otie_s23`: a tie with one centre read at another order of its legs is the tie with one centre at that
  order, the return maps carried along; so (`order_2` to `order_6'`) the centre tie at each of the six orders of the
  legs is a tie with one centre, both ways. At the three rotations of the order the return maps are the two 3-cycles
  above; at the three reflections they are exchanged, the front map `x -> y -> z -> x` and the back map its inverse.
  So the six orders give two ties with one centre, one for each orientation of the centre.
-/

@[expose] public section

namespace Tristar3

section
variable {x y z px py pz qx qy qz : Word}

/-- the tie with one centre: front pairs `[x px w] ~ [y py w] ~ [z pz w]`, back pairs `[w qx x] ~ [w qy y] ~ [w qz z]` -/
def OTie (x y z px py pz qx qy qz : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    (∀ (a b c d e : Word), R (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e))) →
    (∀ (w : Word), R (Word.tri x px w) (Word.tri y py w)) →
    (∀ (w : Word), R (Word.tri y py w) (Word.tri z pz w)) →
    (∀ (w : Word), R (Word.tri w qx x) (Word.tri w qy y)) →
    (∀ (w : Word), R (Word.tri w qy y) (Word.tri w qz z)) →
    R u v

/-! ## Its rules as theorems -/

theorem orefl (w : Word) : OTie x y z px py pz qx qy qz w w := fun _ r _ _ _ _ _ _ _ _ => r w

theorem omeet {s a c : Word} (h : OTie x y z px py pz qx qy qz s a) (k : OTie x y z px py pz qx qy qz s c) :
    OTie x y z px py pz qx qy qz a c :=
  fun R r m g l e f1 f2 b1 b2 => m (h R r m g l e f1 f2 b1 b2) (k R r m g l e f1 f2 b1 b2)

theorem oback {a b : Word} (h : OTie x y z px py pz qx qy qz a b) : OTie x y z px py pz qx qy qz b a :=
  omeet h (orefl a)

theorem otrans {a b c : Word} (h : OTie x y z px py pz qx qy qz a b) (k : OTie x y z px py pz qx qy qz b c) :
    OTie x y z px py pz qx qy qz a c :=
  omeet (oback h) k

theorem ocong {u u' c c' v v' : Word} (hu : OTie x y z px py pz qx qy qz u u')
    (hc : OTie x y z px py pz qx qy qz c c') (hv : OTie x y z px py pz qx qy qz v v') :
    OTie x y z px py pz qx qy qz (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m g l e f1 f2 b1 b2 => g (hu R r m g l e f1 f2 b1 b2) (hc R r m g l e f1 f2 b1 b2) (hv R r m g l e f1 f2 b1 b2)

/-- a tie carried into the third place -/
theorem opush {v v' : Word} (a b : Word) (h : OTie x y z px py pz qx qy qz v v') :
    OTie x y z px py pz qx qy qz (Word.tri a b v) (Word.tri a b v') :=
  ocong (orefl a) (orefl b) h

theorem oN12 (a b c d e : Word) :
    OTie x y z px py pz qx qy qz (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) :=
  fun _ _ _ _ n1 _ _ _ _ _ => n1 a b c d e

theorem oN23 (a b c d e : Word) :
    OTie x y z px py pz qx qy qz (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  fun _ _ _ _ _ n2 _ _ _ _ => n2 a b c d e

/-- the lift: `[[a b c] d e] ~ [a b [c d e]]` -/
theorem olift (a b c d e : Word) :
    OTie x y z px py pz qx qy qz (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  otrans (oN12 a b c d e) (oN23 a b c d e)

theorem of1 (w : Word) : OTie x y z px py pz qx qy qz (Word.tri x px w) (Word.tri y py w) :=
  fun _ _ _ _ _ _ f _ _ _ => f w

theorem of2 (w : Word) : OTie x y z px py pz qx qy qz (Word.tri y py w) (Word.tri z pz w) :=
  fun _ _ _ _ _ _ _ f _ _ => f w

theorem ob1 (w : Word) : OTie x y z px py pz qx qy qz (Word.tri w qx x) (Word.tri w qy y) :=
  fun _ _ _ _ _ _ _ _ b _ => b w

theorem ob2 (w : Word) : OTie x y z px py pz qx qy qz (Word.tri w qy y) (Word.tri w qz z) :=
  fun _ _ _ _ _ _ _ _ _ b => b w

/-- the positive tie is inside every tie with one centre -/
theorem otie_e {u v : Word} (h : ETie u v) : OTie x y z px py pz qx qy qz u v :=
  fun R r m g n1 n2 _ _ _ _ => h R r m g n1 n2

/-! ## Another order of the legs -/

/-- the first two legs exchanged, the return maps carried along -/
theorem otie_s12 {u v : Word} (h : OTie x y z px py pz qx qy qz u v) : OTie y x z py px pz qy qx qz u v :=
  h (OTie y x z py px pz qy qx qz) orefl omeet ocong oN12 oN23
    (fun w => oback (of1 w)) (fun w => otrans (of1 w) (of2 w))
    (fun w => oback (ob1 w)) (fun w => otrans (ob1 w) (ob2 w))

/-- the last two legs exchanged, the return maps carried along -/
theorem otie_s23 {u v : Word} (h : OTie x y z px py pz qx qy qz u v) : OTie x z y px pz py qx qz qy u v :=
  h (OTie x z y px pz py qx qz qy) orefl omeet ocong oN12 oN23
    (fun w => otrans (of1 w) (of2 w)) (fun w => oback (of2 w))
    (fun w => otrans (ob1 w) (ob2 w)) (fun w => oback (ob2 w))

/-! ## The centre tie is a tie with one centre -/

/-- the centre tie: front return map `x -> z -> y -> x`, back return map `x -> y -> z -> x` -/
theorem ttie_otie {u v : Word} (h : TTie x y z u v) : OTie x y z z x y y z x u v :=
  h (OTie x y z z x y y z x) orefl omeet ocong oN12 oN23
    (fun w => oback (of1 w)) (fun w => otrans (of1 w) (of2 w))
    (fun w => otrans (ob1 w) (ob2 w)) (fun w => oback (ob2 w))

/-- the tie with one centre whose return maps are `x -> z -> y -> x` and `x -> y -> z -> x` is inside the centre tie -/
theorem otie_ttie {u v : Word} (h : OTie x y z z x y y z x u v) : TTie x y z u v :=
  h (TTie x y z) trefl tmeet tcong tN12 tN23 tF_xz_yx tF_yx_zy tB_yx_zy tB_zy_xz

/-! ## The centre tie at the six orders of the legs: two ties with one centre -/

/-- the order `(x, z, y)`, a reflection: return maps `x -> y -> z -> x` and `x -> z -> y -> x` -/
theorem order_2 {u v : Word} (h : TTie x z y u v) : OTie x y z y z x z x y u v := otie_s23 (ttie_otie h)
theorem order_2' {u v : Word} (h : OTie x y z y z x z x y u v) : TTie x z y u v := otie_ttie (otie_s23 h)

/-- the order `(y, x, z)`, a reflection: the same return maps -/
theorem order_3 {u v : Word} (h : TTie y x z u v) : OTie x y z y z x z x y u v := otie_s12 (ttie_otie h)
theorem order_3' {u v : Word} (h : OTie x y z y z x z x y u v) : TTie y x z u v := otie_ttie (otie_s12 h)

/-- the order `(y, z, x)`, a rotation: the return maps of the centre tie -/
theorem order_4 {u v : Word} (h : TTie y z x u v) : OTie x y z z x y y z x u v :=
  otie_s12 (otie_s23 (ttie_otie h))
theorem order_4' {u v : Word} (h : OTie x y z z x y y z x u v) : TTie y z x u v :=
  otie_ttie (otie_s23 (otie_s12 h))

/-- the order `(z, y, x)`, a reflection -/
theorem order_5 {u v : Word} (h : TTie z y x u v) : OTie x y z y z x z x y u v :=
  otie_s12 (otie_s23 (otie_s12 (ttie_otie h)))
theorem order_5' {u v : Word} (h : OTie x y z y z x z x y u v) : TTie z y x u v :=
  otie_ttie (otie_s12 (otie_s23 (otie_s12 h)))

/-- the order `(z, x, y)`, a rotation -/
theorem order_6 {u v : Word} (h : TTie z x y u v) : OTie x y z z x y y z x u v :=
  otie_s23 (otie_s12 (ttie_otie h))
theorem order_6' {u v : Word} (h : OTie x y z z x y y z x u v) : TTie z x y u v :=
  otie_ttie (otie_s12 (otie_s23 h))

end

#print axioms orefl
#print axioms omeet
#print axioms oback
#print axioms otrans
#print axioms ocong
#print axioms opush
#print axioms oN12
#print axioms oN23
#print axioms olift
#print axioms of1
#print axioms of2
#print axioms ob1
#print axioms ob2
#print axioms otie_e
#print axioms otie_s12
#print axioms otie_s23
#print axioms ttie_otie
#print axioms otie_ttie
#print axioms order_2
#print axioms order_2'
#print axioms order_3
#print axioms order_3'
#print axioms order_4
#print axioms order_4'
#print axioms order_5
#print axioms order_5'
#print axioms order_6
#print axioms order_6'

end Tristar3
