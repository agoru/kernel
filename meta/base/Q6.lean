module

prelude
public import Prelude3

/-!
# The cube law's derived rules, the clauses behind, and the square

Over `Prelude3`, which writes the word and the law, each rule a hypothesis over a relation `R`. Nothing here is assumed: every statement is a
theorem of those rules, each proof a chain read at the same relation and the same rules as its premises.

* The derived rules: `tie_back`, `tie_trans`, the lift at each letter `tie_lift_*`, `tie_push`.
* **The six cube clauses behind every word** (`tie_B_*`): a doubled letter put behind both sides, the nesting at
  letters, the front clause, and the pull-back along the doubled letter behind (D').
* Each cube clause read the other way (`tie_F_*`, `tie_B_*` with the sides exchanged).
* **The square at every pair of letters** (`tie_SF_*`, `tie_SB_*`), in front of every word and behind every word:
  `a^4.p^6 ~ a^4.q^6` by nine cube steps that keep the word, `a` the third letter, then the pull-back along the doubled `a`
  twice, in front (D) or behind (D'); each other pair by the reverse.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (Word.tri (Word.tri a b x) d e) (Word.tri a (Word.tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (Word.tri (Word.tri a b y) d e) (Word.tri a (Word.tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (Word.tri (Word.tri a b z) d e) (Word.tri a (Word.tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (Word.tri a (Word.tri b x d) e) (Word.tri a b (Word.tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (Word.tri a (Word.tri b y d) e) (Word.tri a b (Word.tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (Word.tri a (Word.tri b z d) e) (Word.tri a b (Word.tri z d e)))
  (tie_F_yxxx : ∀ (w : Word), R (Word.tri y x (Word.tri x x w)) (Word.tri x x (Word.tri x z w)))
  (tie_F_zxxx : ∀ (w : Word), R (Word.tri z x (Word.tri x x w)) (Word.tri x x (Word.tri x y w)))
  (tie_F_xyyy : ∀ (w : Word), R (Word.tri x y (Word.tri y y w)) (Word.tri y y (Word.tri y z w)))
  (tie_F_zyyy : ∀ (w : Word), R (Word.tri z y (Word.tri y y w)) (Word.tri y y (Word.tri y x w)))
  (tie_F_xzzz : ∀ (w : Word), R (Word.tri x z (Word.tri z z w)) (Word.tri z z (Word.tri z y w)))
  (tie_F_yzzz : ∀ (w : Word), R (Word.tri y z (Word.tri z z w)) (Word.tri z z (Word.tri z x w)))
  (tie_pbF_x : ∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v)
  (tie_pbF_y : ∀ {u v : Word}, R (Word.tri y y u) (Word.tri y y v) → R u v)
  (tie_pbF_z : ∀ {u v : Word}, R (Word.tri z z u) (Word.tri z z v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (Word.tri u y y) (Word.tri v y y) → R u v)
  (tie_pbB_z : ∀ {u v : Word}, R (Word.tri u z z) (Word.tri v z z) → R u v)

include tie_refl tie_meet in
theorem tie_back {a b : Word} (h : R a b) : R b a := tie_meet h (tie_refl a)

include tie_refl tie_meet in
theorem tie_trans {a b c : Word} (h : R a b) (k : R b c) : R a c :=
  tie_meet (tie_back tie_refl tie_meet h) k

include tie_refl tie_meet tie_N12_x tie_N23_x in
/-- the lift at the letter `x`: `[[a b x] d e] ~ [a b [x d e]]` -/
theorem tie_lift_x (a b d e : Word) :
    R (Word.tri (Word.tri a b x) d e) (Word.tri a b (Word.tri x d e)) :=
  tie_trans tie_refl tie_meet (tie_N12_x a b d e) (tie_N23_x a b d e)

include tie_refl tie_meet tie_N12_y tie_N23_y in
/-- the lift at the letter `y`: `[[a b y] d e] ~ [a b [y d e]]` -/
theorem tie_lift_y (a b d e : Word) :
    R (Word.tri (Word.tri a b y) d e) (Word.tri a b (Word.tri y d e)) :=
  tie_trans tie_refl tie_meet (tie_N12_y a b d e) (tie_N23_y a b d e)

include tie_refl tie_meet tie_N12_z tie_N23_z in
/-- the lift at the letter `z`: `[[a b z] d e] ~ [a b [z d e]]` -/
theorem tie_lift_z (a b d e : Word) :
    R (Word.tri (Word.tri a b z) d e) (Word.tri a b (Word.tri z d e)) :=
  tie_trans tie_refl tie_meet (tie_N12_z a b d e) (tie_N23_z a b d e)

include tie_refl tie_cong in
/-- congruence in the last place, with the first two kept -/
theorem tie_push {a b u v : Word} (h : R u v) : R (Word.tri a b u) (Word.tri a b v) :=
  tie_cong (tie_refl a) (tie_refl b) h

/-! ## The relabellings of the frame: each rule of the law read with its letters relabelled is a rule of the law, so a theorem read at a relabelling is one application -/

/-! ## The frame `swap_yz`: `x` as `x`, `y` as `z`, `z` as `y`. The image of each rule, a rule of the law: the frame
relabels the letters, and takes each rule of `R` that names a letter to a rule: `tie_N12_x` is `tie_N12_x`, `tie_N12_y`
is `tie_N12_z`, `tie_N12_z` is `tie_N12_y`, `tie_N23_x` is `tie_N23_x`, `tie_N23_y` is `tie_N23_z`, `tie_N23_z` is
`tie_N23_y`, `tie_F_yxxx` is `tie_F_zxxx`, `tie_F_zxxx` is `tie_F_yxxx`, `tie_F_xyyy` is `tie_F_xzzz`, `tie_F_zyyy` is
`tie_F_yzzz`, `tie_F_xzzz` is `tie_F_xyyy`, `tie_F_yzzz` is `tie_F_zyyy`, `tie_pbF_x` is `tie_pbF_x`, `tie_pbF_y` is
`tie_pbF_z`, `tie_pbF_z` is `tie_pbF_y`, `tie_pbB_x` is `tie_pbB_x`, `tie_pbB_y` is `tie_pbB_z`, `tie_pbB_z` is
`tie_pbB_y` -/

/-! ## The frame `swap_xz`: `x` as `z`, `y` as `y`, `z` as `x`. The image of each rule, a rule of the law: the frame
relabels the letters, and takes each rule of `R` that names a letter to a rule: `tie_N12_x` is `tie_N12_z`, `tie_N12_y`
is `tie_N12_y`, `tie_N12_z` is `tie_N12_x`, `tie_N23_x` is `tie_N23_z`, `tie_N23_y` is `tie_N23_y`, `tie_N23_z` is
`tie_N23_x`, `tie_F_yxxx` is `tie_F_yzzz`, `tie_F_zxxx` is `tie_F_xzzz`, `tie_F_xyyy` is `tie_F_zyyy`, `tie_F_zyyy` is
`tie_F_xyyy`, `tie_F_xzzz` is `tie_F_zxxx`, `tie_F_yzzz` is `tie_F_yxxx`, `tie_pbF_x` is `tie_pbF_z`, `tie_pbF_y` is
`tie_pbF_y`, `tie_pbF_z` is `tie_pbF_x`, `tie_pbB_x` is `tie_pbB_z`, `tie_pbB_y` is `tie_pbB_y`, `tie_pbB_z` is
`tie_pbB_x` -/

/-! ## The frame `swap_xy`: `x` as `y`, `y` as `x`, `z` as `z`. The image of each rule, a rule of the law: the frame
relabels the letters, and takes each rule of `R` that names a letter to a rule: `tie_N12_x` is `tie_N12_y`, `tie_N12_y`
is `tie_N12_x`, `tie_N12_z` is `tie_N12_z`, `tie_N23_x` is `tie_N23_y`, `tie_N23_y` is `tie_N23_x`, `tie_N23_z` is
`tie_N23_z`, `tie_F_yxxx` is `tie_F_xyyy`, `tie_F_zxxx` is `tie_F_zyyy`, `tie_F_xyyy` is `tie_F_yxxx`, `tie_F_zyyy` is
`tie_F_zxxx`, `tie_F_xzzz` is `tie_F_yzzz`, `tie_F_yzzz` is `tie_F_xzzz`, `tie_pbF_x` is `tie_pbF_y`, `tie_pbF_y` is
`tie_pbF_x`, `tie_pbF_z` is `tie_pbF_z`, `tie_pbB_x` is `tie_pbB_y`, `tie_pbB_y` is `tie_pbB_x`, `tie_pbB_z` is
`tie_pbB_z` -/

/-! ## The frame `cyc_xyz`: `x` as `y`, `y` as `z`, `z` as `x`. The image of each rule, a rule of the law: the frame
relabels the letters, and takes each rule of `R` that names a letter to a rule: `tie_N12_x` is `tie_N12_y`, `tie_N12_y`
is `tie_N12_z`, `tie_N12_z` is `tie_N12_x`, `tie_N23_x` is `tie_N23_y`, `tie_N23_y` is `tie_N23_z`, `tie_N23_z` is
`tie_N23_x`, `tie_F_yxxx` is `tie_F_zyyy`, `tie_F_zxxx` is `tie_F_xyyy`, `tie_F_xyyy` is `tie_F_yzzz`, `tie_F_zyyy` is
`tie_F_xzzz`, `tie_F_xzzz` is `tie_F_yxxx`, `tie_F_yzzz` is `tie_F_zxxx`, `tie_pbF_x` is `tie_pbF_y`, `tie_pbF_y` is
`tie_pbF_z`, `tie_pbF_z` is `tie_pbF_x`, `tie_pbB_x` is `tie_pbB_y`, `tie_pbB_y` is `tie_pbB_z`, `tie_pbB_z` is
`tie_pbB_x` -/

/-! ## The frame `cyc_xzy`: `x` as `z`, `y` as `x`, `z` as `y`. The image of each rule, a rule of the law: the frame
relabels the letters, and takes each rule of `R` that names a letter to a rule: `tie_N12_x` is `tie_N12_z`, `tie_N12_y`
is `tie_N12_x`, `tie_N12_z` is `tie_N12_y`, `tie_N23_x` is `tie_N23_z`, `tie_N23_y` is `tie_N23_x`, `tie_N23_z` is
`tie_N23_y`, `tie_F_yxxx` is `tie_F_xzzz`, `tie_F_zxxx` is `tie_F_yzzz`, `tie_F_xyyy` is `tie_F_zxxx`, `tie_F_zyyy` is
`tie_F_yxxx`, `tie_F_xzzz` is `tie_F_zyyy`, `tie_F_yzzz` is `tie_F_xyyy`, `tie_pbF_x` is `tie_pbF_z`, `tie_pbF_y` is
`tie_pbF_x`, `tie_pbF_z` is `tie_pbF_y`, `tie_pbB_x` is `tie_pbB_z`, `tie_pbB_y` is `tie_pbB_x`, `tie_pbB_z` is
`tie_pbB_y` -/

/-! ## P1 behind: the six cube clauses behind every word, from the front ones and the pull-back behind (D') -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x in
/-- the cube clause behind every word, `w.y.xxx ~ w.xxx.z`: a doubled `x` put behind both sides, the nesting at letters, the front clause at `x`, and the pull-back along the doubled `x` behind -/
theorem tie_B_yxxx (w : Word) :
    R (Word.tri (Word.tri w y x) x x)
      (Word.tri (Word.tri w x x) x z) :=
  tie_pbB_x (tie_meet (tie_meet (tie_cong (tie_refl w) (tie_F_yxxx x) (tie_refl x)) (tie_meet (tie_N12_x w y (Word.tri x x x) x) (tie_meet (tie_N12_x (Word.tri w y x) x x x) (tie_refl (Word.tri (Word.tri (Word.tri w y x) x x) x x))))) (tie_meet (tie_N12_x w x (Word.tri x z x) x) (tie_meet (tie_N12_z (Word.tri w x x) x x x) (tie_refl (Word.tri (Word.tri (Word.tri w x x) x z) x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x in
/-- the cube clause behind every word, `w.z.xxx ~ w.xxx.y`: `tie_B_yxxx` read at the relabelling `swap_yz` (`y` and
`z` exchanged), one application -/
theorem tie_B_zxxx (w : Word) :
    R (Word.tri (Word.tri w z x) x x)
      (Word.tri (Word.tri w x x) x y) :=
  tie_B_yxxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y in
/-- the cube clause behind every word, `w.x.yyy ~ w.yyy.z`: `tie_B_yxxx` read at the relabelling `swap_xy` (`x` and
`y` exchanged), one application -/
theorem tie_B_xyyy (w : Word) :
    R (Word.tri (Word.tri w x y) y y)
      (Word.tri (Word.tri w y y) y z) :=
  tie_B_yxxx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y in
/-- the cube clause behind every word, `w.z.yyy ~ w.yyy.x`: `tie_B_yxxx` read at the relabelling `cyc_xyz` (`x` read
as `y`, `y` as `z`, `z` as `x`), one application -/
theorem tie_B_zyyy (w : Word) :
    R (Word.tri (Word.tri w z y) y y)
      (Word.tri (Word.tri w y y) y x) :=
  tie_B_yxxx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_F_zyyy tie_pbB_y w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z in
/-- the cube clause behind every word, `w.x.zzz ~ w.zzz.y`: `tie_B_yxxx` read at the relabelling `cyc_xzy` (`x` read
as `z`, `y` as `x`, `z` as `y`), one application -/
theorem tie_B_xzzz (w : Word) :
    R (Word.tri (Word.tri w x z) z z)
      (Word.tri (Word.tri w z z) z y) :=
  tie_B_yxxx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_F_xzzz tie_pbB_z w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yzzz tie_pbB_z in
/-- the cube clause behind every word, `w.y.zzz ~ w.zzz.x`: `tie_B_yxxx` read at the relabelling `swap_xz` (`x` and
`z` exchanged), one application -/
theorem tie_B_yzzz (w : Word) :
    R (Word.tri (Word.tri w y z) z z)
      (Word.tri (Word.tri w z z) z x) :=
  tie_B_yxxx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_F_yzzz tie_pbB_z w

/-! ## P1 read the other way -/

include tie_refl tie_meet tie_F_yxxx in
theorem tie_F_xxxz (w : Word) :
    R (Word.tri x x (Word.tri x z w))
      (Word.tri y x (Word.tri x x w)) :=
  tie_back tie_refl tie_meet (tie_F_yxxx w)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x in
theorem tie_B_xxxz (w : Word) :
    R (Word.tri (Word.tri w x x) x z)
      (Word.tri (Word.tri w y x) x x) :=
  tie_pbB_x (tie_meet (tie_meet (tie_N12_x w x (Word.tri x z x) x) (tie_meet (tie_N12_z (Word.tri w x x) x x x) (tie_refl (Word.tri (Word.tri (Word.tri w x x) x z) x x)))) (tie_meet (tie_cong (tie_refl w) (tie_F_yxxx x) (tie_refl x)) (tie_meet (tie_N12_x w y (Word.tri x x x) x) (tie_meet (tie_N12_x (Word.tri w y x) x x x) (tie_refl (Word.tri (Word.tri (Word.tri w y x) x x) x x))))))

include tie_refl tie_meet tie_F_zxxx in
/-- `tie_F_xxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem tie_F_xxxy (w : Word) :
    R (Word.tri x x (Word.tri x y w))
      (Word.tri z x (Word.tri x x w)) :=
  tie_F_xxxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_F_zxxx w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x in
/-- `tie_B_xxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem tie_B_xxxy (w : Word) :
    R (Word.tri (Word.tri w x x) x y)
      (Word.tri (Word.tri w z x) x x) :=
  tie_B_xxxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x w

include tie_refl tie_meet tie_F_xyyy in
/-- `tie_F_xxxz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem tie_F_yyyz (w : Word) :
    R (Word.tri y y (Word.tri y z w))
      (Word.tri x y (Word.tri y y w)) :=
  tie_F_xxxz (x := y) (y := x) (z := z) tie_refl tie_meet tie_F_xyyy w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y in
/-- `tie_B_xxxz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem tie_B_yyyz (w : Word) :
    R (Word.tri (Word.tri w y y) y z)
      (Word.tri (Word.tri w x y) y y) :=
  tie_B_xxxz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y w

include tie_refl tie_meet tie_F_zyyy in
/-- `tie_F_xxxz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem tie_F_yyyx (w : Word) :
    R (Word.tri y y (Word.tri y x w))
      (Word.tri z y (Word.tri y y w)) :=
  tie_F_xxxz (x := y) (y := z) (z := x) tie_refl tie_meet tie_F_zyyy w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y in
/-- `tie_B_xxxz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem tie_B_yyyx (w : Word) :
    R (Word.tri (Word.tri w y y) y x)
      (Word.tri (Word.tri w z y) y y) :=
  tie_B_xxxz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_F_zyyy tie_pbB_y w

include tie_refl tie_meet tie_F_xzzz in
/-- `tie_F_xxxz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem tie_F_zzzy (w : Word) :
    R (Word.tri z z (Word.tri z y w))
      (Word.tri x z (Word.tri z z w)) :=
  tie_F_xxxz (x := z) (y := x) (z := y) tie_refl tie_meet tie_F_xzzz w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z in
/-- `tie_B_xxxz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem tie_B_zzzy (w : Word) :
    R (Word.tri (Word.tri w z z) z y)
      (Word.tri (Word.tri w x z) z z) :=
  tie_B_xxxz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_F_xzzz tie_pbB_z w

include tie_refl tie_meet tie_F_yzzz in
/-- `tie_F_xxxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem tie_F_zzzx (w : Word) :
    R (Word.tri z z (Word.tri z x w))
      (Word.tri y z (Word.tri z z w)) :=
  tie_F_xxxz (x := z) (y := y) (z := x) tie_refl tie_meet tie_F_yzzz w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yzzz tie_pbB_z in
/-- `tie_B_xxxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem tie_B_zzzx (w : Word) :
    R (Word.tri (Word.tri w z z) z x)
      (Word.tri (Word.tri w y z) z z) :=
  tie_B_xxxz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_F_yzzz tie_pbB_z w

/-! ## The square at every pair of letters, in front and behind: nine cube steps that keep the word, then the pull-back along a doubled letter twice (D in front, D' behind) -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- the square in front of every word: `yyyyyy ~ zzzzzz`, by `x.xxx.yyyyyy ~ x.xxx.zzzzzz` (9 cube steps, the word kept) and the pull-back along the pair `xx` twice -/
theorem tie_SF_y_z (W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri y y W)))
      (Word.tri z z (Word.tri z z (Word.tri z z W))) :=
  tie_pbF_x (tie_pbF_x (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y x x y (Word.tri y y (Word.tri y y W)))) (tie_meet (tie_N23_x x x (Word.tri x y y) (Word.tri y y (Word.tri y y W))) (tie_meet (tie_meet (tie_N23_x x z (Word.tri x x y) (Word.tri y y (Word.tri y y W))) (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (Word.tri y y (Word.tri y y W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y y W))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (Word.tri y y W))) (tie_meet (tie_N23_x z x (Word.tri x y y) (Word.tri y y W)) (tie_meet (tie_meet (tie_N23_x z z (Word.tri x x y) (Word.tri y y W)) (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (Word.tri y y W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z W) (tie_refl (Word.tri y (Word.tri y y z) W))) (tie_meet (tie_F_xyyy W) (tie_refl (Word.tri x y (Word.tri y y W)))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z W)) (tie_meet (tie_N23_y x y (Word.tri y z z) W) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W)) (tie_N23_y x x (Word.tri y y z) W)))) (tie_F_xyyy (Word.tri z z W)))) (tie_meet (tie_N23_x x x y (Word.tri y y W)) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y W)))))) (tie_meet (tie_N23_y z z y (Word.tri y z (Word.tri z z W))) (tie_refl (Word.tri z (Word.tri z y y) (Word.tri y z (Word.tri z z W)))))))))) (tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri y y W))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y (Word.tri y y W))))))) (tie_meet (tie_N23_z x z (Word.tri z y y) (Word.tri y z (Word.tri z z W))) (tie_meet (tie_meet (tie_N23_z x x (Word.tri z z y) (Word.tri y z (Word.tri z z W))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (Word.tri y z (Word.tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (Word.tri y z (Word.tri z z W))) (tie_refl (Word.tri z (Word.tri z z y) (Word.tri y z (Word.tri z z W))))) (tie_meet (tie_F_xzzz (Word.tri y z (Word.tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (Word.tri z z W))) (tie_meet (tie_N23_z x z (Word.tri z y z) (Word.tri z z W)) (tie_meet (tie_meet (tie_N23_z x x (Word.tri z z z) (Word.tri z z W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (Word.tri z z W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z z (Word.tri z z W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
theorem tie_SF_z_y (W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri z z W)))
      (Word.tri y y (Word.tri y y (Word.tri y y W))) :=
  tie_pbF_x (tie_pbF_x (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_F_xzzz (Word.tri y z (Word.tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (Word.tri z z W))) (tie_meet (tie_N23_z x z (Word.tri z y z) (Word.tri z z W)) (tie_meet (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (Word.tri z z W))) (tie_N23_z x x (Word.tri z z z) (Word.tri z z W)))))) (tie_meet (tie_N23_z z z y (Word.tri y z (Word.tri z z W))) (tie_refl (Word.tri z (Word.tri z z y) (Word.tri y z (Word.tri z z W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z z (Word.tri z z W))))) (tie_meet (tie_meet (tie_N23_z x z (Word.tri z y y) (Word.tri y z (Word.tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (Word.tri y z (Word.tri z z W)))) (tie_N23_z x x (Word.tri z z y) (Word.tri y z (Word.tri z z W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z W)) (tie_meet (tie_N23_y x y (Word.tri y z z) W) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y z) W) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_F_xyyy W) (tie_refl (Word.tri x y (Word.tri y y W)))) (tie_meet (tie_N23_y y y z W) (tie_refl (Word.tri y (Word.tri y y z) W))))) (tie_meet (tie_N23_x x x y (Word.tri y y W)) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y W)))))))) (tie_F_xyyy (Word.tri z z W)))) (tie_meet (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y y W))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (Word.tri y y W))) (tie_meet (tie_N23_x z x (Word.tri x y y) (Word.tri y y W)) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (Word.tri y y W))) (tie_N23_x z z (Word.tri x x y) (Word.tri y y W)))))) (tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri y y W))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y (Word.tri y y W))))))) (tie_meet (tie_N23_y z z y (Word.tri y z (Word.tri z z W))) (tie_refl (Word.tri z (Word.tri z y y) (Word.tri y z (Word.tri z z W))))))) (tie_meet (tie_meet (tie_N23_x x x (Word.tri x y y) (Word.tri y y (Word.tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (Word.tri y y (Word.tri y y W)))) (tie_N23_x x z (Word.tri x x y) (Word.tri y y (Word.tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y x x y (Word.tri y y (Word.tri y y W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- the square behind every word: `yyyyyy ~ zzzzzz`, by `yyyyyy.xxx.x ~ zzzzzz.xxx.x` (9 cube steps, the word kept) and the pull-back along the pair `xx` twice -/
theorem tie_SB_y_z (W : Word) :
    R (Word.tri (Word.tri (Word.tri W y y) y y) y y)
      (Word.tri (Word.tri (Word.tri W z z) z z) z z) :=
  tie_pbB_x (tie_pbB_x (tie_meet (tie_meet (tie_N23_y W y y (Word.tri y y (Word.tri y x (Word.tri x x x)))) (tie_meet (tie_N12_y W y y (Word.tri y y (Word.tri y x (Word.tri x x x)))) (tie_meet (tie_N23_y (Word.tri W y y) y y (Word.tri y x (Word.tri x x x))) (tie_meet (tie_N12_y (Word.tri W y y) y y (Word.tri y x (Word.tri x x x))) (tie_meet (tie_N23_y (Word.tri (Word.tri W y y) y y) y x (Word.tri x x x)) (tie_meet (tie_N12_y (Word.tri (Word.tri W y y) y y) y x (Word.tri x x x)) (tie_meet (tie_N23_x (Word.tri (Word.tri (Word.tri W y y) y y) y y) x x x) (tie_meet (tie_N12_x (Word.tri (Word.tri (Word.tri W y y) y y) y y) x x x) (tie_refl (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) x x) x x)))))))))) (tie_meet (tie_cong (tie_refl W) (tie_refl y) (tie_meet (tie_meet (tie_N23_x y y x (Word.tri x z (Word.tri z z x))) (tie_refl (Word.tri y (Word.tri y x x) (Word.tri x z (Word.tri z z x))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z x)) (tie_meet (tie_N23_x y x (Word.tri x z z) x) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl x)) (tie_N23_x y y (Word.tri x x z) x)))) (tie_F_yxxx (Word.tri z z x))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z x) (tie_refl (Word.tri x (Word.tri x x z) x))) (tie_meet (tie_F_yxxx x) (tie_refl (Word.tri y x (Word.tri x x x)))))))))) (tie_meet (tie_N23_y W y (Word.tri y x x) (Word.tri x z (Word.tri z z x))) (tie_meet (tie_meet (tie_N23_y W z (Word.tri y y x) (Word.tri x z (Word.tri z z x))) (tie_cong (tie_refl W) (tie_F_zyyy x) (tie_refl (Word.tri x z (Word.tri z z x))))) (tie_meet (tie_cong (tie_refl W) (tie_refl z) (tie_meet (tie_meet (tie_F_zyyy (Word.tri x z (Word.tri z z x))) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x y y z (Word.tri z z x))) (tie_meet (tie_N23_y z y (Word.tri y x z) (Word.tri z z x)) (tie_meet (tie_meet (tie_N23_y z z (Word.tri y y z) (Word.tri z z x)) (tie_cong (tie_refl z) (tie_F_zyyy z) (tie_refl (Word.tri z z x)))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y z (Word.tri z z x)) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri z z x)))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_z z z x x) (tie_refl (Word.tri z (Word.tri z z x) x))) (tie_meet (tie_F_yzzz x) (tie_refl (Word.tri y z (Word.tri z z x)))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x x)) (tie_meet (tie_N23_z y z (Word.tri z x x) x) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x)) (tie_N23_z y y (Word.tri z z x) x)))) (tie_F_yzzz (Word.tri x x x)))))))))) (tie_meet (tie_N23_y y y x (Word.tri x z (Word.tri z z x))) (tie_refl (Word.tri y (Word.tri y y x) (Word.tri x z (Word.tri z z x))))))) (tie_meet (tie_N23_z W z z (Word.tri z z (Word.tri z x (Word.tri x x x)))) (tie_meet (tie_N12_z W z z (Word.tri z z (Word.tri z x (Word.tri x x x)))) (tie_meet (tie_N23_z (Word.tri W z z) z z (Word.tri z x (Word.tri x x x))) (tie_meet (tie_N12_z (Word.tri W z z) z z (Word.tri z x (Word.tri x x x))) (tie_meet (tie_N23_z (Word.tri (Word.tri W z z) z z) z x (Word.tri x x x)) (tie_meet (tie_N12_z (Word.tri (Word.tri W z z) z z) z x (Word.tri x x x)) (tie_meet (tie_N23_x (Word.tri (Word.tri (Word.tri W z z) z z) z z) x x x) (tie_meet (tie_N12_x (Word.tri (Word.tri (Word.tri W z z) z z) z z) x x x) (tie_refl (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) x x) x x))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
theorem tie_SB_z_y (W : Word) :
    R (Word.tri (Word.tri (Word.tri W z z) z z) z z)
      (Word.tri (Word.tri (Word.tri W y y) y y) y y) :=
  tie_pbB_x (tie_pbB_x (tie_meet (tie_meet (tie_N12_z (Word.tri W z z) z (Word.tri z z (Word.tri x x x)) x) (tie_meet (tie_N12_z (Word.tri (Word.tri W z z) z z) z (Word.tri x x x) x) (tie_meet (tie_N12_x (Word.tri (Word.tri (Word.tri W z z) z z) z z) x x x) (tie_refl (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) x x) x x))))) (tie_meet (tie_cong (tie_refl (Word.tri W z z)) (tie_meet (tie_meet (tie_N23_z z z (Word.tri z x x) x) (tie_meet (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl x)) (tie_N23_z z y (Word.tri z z x) x))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x z z x x))) (tie_refl x)) (tie_meet (tie_N12_y (Word.tri W z z) z (Word.tri z (Word.tri z z x) x) x) (tie_meet (tie_meet (tie_N23_z (Word.tri (Word.tri W z z) z y) y (Word.tri z z x) x) (tie_cong (tie_refl (Word.tri (Word.tri W z z) z y)) (tie_meet (tie_meet (tie_F_yzzz x) (tie_refl (Word.tri y z (Word.tri z z x)))) (tie_meet (tie_N23_z z z x x) (tie_refl (Word.tri z (Word.tri z z x) x)))) (tie_refl x))) (tie_meet (tie_cong (tie_refl (Word.tri (Word.tri W z z) z y)) (tie_refl y) (tie_meet (tie_meet (tie_F_yzzz x) (tie_refl (Word.tri y z (Word.tri z z x)))) (tie_meet (tie_N23_z z z x x) (tie_refl (Word.tri z (Word.tri z z x) x))))) (tie_meet (tie_meet (tie_N23_z W z (Word.tri y y (Word.tri y x z)) (Word.tri z z x)) (tie_meet (tie_N12_z W z (Word.tri y y (Word.tri y x z)) (Word.tri z z x)) (tie_meet (tie_cong (tie_refl (Word.tri W z z)) (tie_F_zyyy z) (tie_refl (Word.tri z z x))) (tie_meet (tie_N12_y (Word.tri W z z) z (Word.tri y y z) (Word.tri z z x)) (tie_N23_y (Word.tri (Word.tri W z z) z y) y z (Word.tri z z x)))))) (tie_meet (tie_cong (tie_refl W) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y x (Word.tri x z (Word.tri z z x))) (tie_refl (Word.tri y (Word.tri y y x) (Word.tri x z (Word.tri z z x))))) (tie_meet (tie_F_zyyy (Word.tri x z (Word.tri z z x))) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x y y z (Word.tri z z x))) (tie_meet (tie_N23_y z y (Word.tri y x z) (Word.tri z z x)) (tie_refl (Word.tri z (Word.tri y y (Word.tri y x z)) (Word.tri z z x)))))))) (tie_meet (tie_meet (tie_cong (tie_refl W) (tie_F_zyyy x) (tie_refl (Word.tri x z (Word.tri z z x)))) (tie_N23_y W z (Word.tri y y x) (Word.tri x z (Word.tri z z x)))) (tie_meet (tie_meet (tie_N23_x (Word.tri W y y) y x (Word.tri x z (Word.tri z z x))) (tie_N12_y W y (Word.tri y x x) (Word.tri x z (Word.tri z z x)))) (tie_meet (tie_cong (tie_refl (Word.tri W y y)) (tie_refl y) (tie_F_yxxx (Word.tri z z x))) (tie_meet (tie_N23_y (Word.tri W y y) y x (Word.tri x x (Word.tri z z x))) (tie_meet (tie_N12_y (Word.tri W y y) y x (Word.tri x x (Word.tri z z x))) (tie_meet (tie_cong (tie_refl (Word.tri (Word.tri W y y) y y)) (tie_refl x) (tie_N23_z x x z x)) (tie_meet (tie_N23_x (Word.tri (Word.tri W y y) y y) x (Word.tri x z z) x) (tie_meet (tie_meet (tie_N23_x (Word.tri (Word.tri W y y) y y) y (Word.tri x x z) x) (tie_cong (tie_refl (Word.tri (Word.tri W y y) y y)) (tie_F_yxxx z) (tie_refl x))) (tie_meet (tie_cong (tie_refl (Word.tri (Word.tri W y y) y y)) (tie_refl y) (tie_meet (tie_meet (tie_F_yxxx x) (tie_refl (Word.tri y x (Word.tri x x x)))) (tie_meet (tie_N23_x x x z x) (tie_refl (Word.tri x (Word.tri x x z) x))))) (tie_meet (tie_N23_y (Word.tri (Word.tri W y y) y y) y x (Word.tri x x x)) (tie_meet (tie_N12_y (Word.tri (Word.tri W y y) y y) y x (Word.tri x x x)) (tie_meet (tie_N23_x (Word.tri (Word.tri (Word.tri W y y) y y) y y) x x x) (tie_meet (tie_N12_x (Word.tri (Word.tri (Word.tri W y y) y y) y y) x x x) (tie_refl (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) x x) x x)))))))))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- the square in front of every word: `xxxxxx ~ zzzzzz`, by `y.yyy.xxxxxx ~ y.yyy.zzzzzz` (9 cube steps, the word kept) and the pull-back along the pair `yy` twice -/
theorem tie_SF_x_z (W : Word) :
    R (Word.tri x x (Word.tri x x (Word.tri x x W)))
      (Word.tri z z (Word.tri z z (Word.tri z z W))) :=
  tie_pbF_y (tie_pbF_y (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yxxx (Word.tri z x (Word.tri x x W))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x (Word.tri x x W))) (tie_meet (tie_N23_x y x (Word.tri x z x) (Word.tri x x W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl (Word.tri x x W))) (tie_N23_x y y (Word.tri x x x) (Word.tri x x W)))))) (tie_meet (tie_N23_x x x z (Word.tri z x (Word.tri x x W))) (tie_refl (Word.tri x (Word.tri x x z) (Word.tri z x (Word.tri x x W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x (Word.tri x x W))))) (tie_meet (tie_meet (tie_N23_x y x (Word.tri x z z) (Word.tri z x (Word.tri x x W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (Word.tri z x (Word.tri x x W)))) (tie_N23_x y y (Word.tri x x z) (Word.tri z x (Word.tri x x W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x W)) (tie_meet (tie_N23_z y z (Word.tri z x x) W) (tie_meet (tie_meet (tie_N23_z y y (Word.tri z z x) W) (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl W))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_F_yzzz W) (tie_refl (Word.tri y z (Word.tri z z W)))) (tie_meet (tie_N23_z z z x W) (tie_refl (Word.tri z (Word.tri z z x) W))))) (tie_meet (tie_N23_y y y z (Word.tri z z W)) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri z z W)))))))) (tie_F_yzzz (Word.tri x x W)))) (tie_meet (tie_meet (tie_F_xyyy (Word.tri z z (Word.tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (Word.tri z z W))) (tie_meet (tie_N23_y x y (Word.tri y z z) (Word.tri z z W)) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (Word.tri z z W))) (tie_N23_y x x (Word.tri y y z) (Word.tri z z W)))))) (tie_meet (tie_N23_y y y z (Word.tri z z (Word.tri z z W))) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri z z (Word.tri z z W))))))) (tie_meet (tie_N23_z x x z (Word.tri z x (Word.tri x x W))) (tie_refl (Word.tri x (Word.tri x z z) (Word.tri z x (Word.tri x x W))))))) (tie_meet (tie_meet (tie_N23_y y y (Word.tri y z z) (Word.tri z z (Word.tri z z W))) (tie_meet (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (Word.tri z z (Word.tri z z W)))) (tie_N23_y y x (Word.tri y y z) (Word.tri z z (Word.tri z z W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z y y z (Word.tri z z (Word.tri z z W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
theorem tie_SF_z_x (W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri z z W)))
      (Word.tri x x (Word.tri x x (Word.tri x x W))) :=
  tie_pbF_y (tie_pbF_y (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z y y z (Word.tri z z (Word.tri z z W)))) (tie_meet (tie_N23_y y y (Word.tri y z z) (Word.tri z z (Word.tri z z W))) (tie_meet (tie_meet (tie_N23_y y x (Word.tri y y z) (Word.tri z z (Word.tri z z W))) (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (Word.tri z z (Word.tri z z W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_F_xyyy (Word.tri z z (Word.tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (Word.tri z z W))) (tie_meet (tie_N23_y x y (Word.tri y z z) (Word.tri z z W)) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y z) (Word.tri z z W)) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (Word.tri z z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_z z z x W) (tie_refl (Word.tri z (Word.tri z z x) W))) (tie_meet (tie_F_yzzz W) (tie_refl (Word.tri y z (Word.tri z z W)))))) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x W)) (tie_meet (tie_N23_z y z (Word.tri z x x) W) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl W)) (tie_N23_z y y (Word.tri z z x) W)))) (tie_F_yzzz (Word.tri x x W)))) (tie_meet (tie_N23_y y y z (Word.tri z z W)) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri z z W)))))) (tie_meet (tie_N23_z x x z (Word.tri z x (Word.tri x x W))) (tie_refl (Word.tri x (Word.tri x z z) (Word.tri z x (Word.tri x x W)))))))))) (tie_meet (tie_N23_y y y z (Word.tri z z (Word.tri z z W))) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri z z (Word.tri z z W))))))) (tie_meet (tie_N23_x y x (Word.tri x z z) (Word.tri z x (Word.tri x x W))) (tie_meet (tie_meet (tie_N23_x y y (Word.tri x x z) (Word.tri z x (Word.tri x x W))) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (Word.tri z x (Word.tri x x W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (Word.tri z x (Word.tri x x W))) (tie_refl (Word.tri x (Word.tri x x z) (Word.tri z x (Word.tri x x W))))) (tie_meet (tie_F_yxxx (Word.tri z x (Word.tri x x W))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x (Word.tri x x W))) (tie_meet (tie_N23_x y x (Word.tri x z x) (Word.tri x x W)) (tie_meet (tie_meet (tie_N23_x y y (Word.tri x x x) (Word.tri x x W)) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl (Word.tri x x W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x (Word.tri x x W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- the square behind every word: `tie_SB_z_y` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as
`x`), one application -/
theorem tie_SB_x_z (W : Word) :
    R (Word.tri (Word.tri (Word.tri W x x) x x) x x)
      (Word.tri (Word.tri (Word.tri W z z) z z) z z) :=
  tie_SB_z_y (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xzzz tie_F_zxxx tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `tie_SB_y_z` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem tie_SB_z_x (W : Word) :
    R (Word.tri (Word.tri (Word.tri W z z) z z) z z)
      (Word.tri (Word.tri (Word.tri W x x) x x) x x) :=
  tie_SB_y_z (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xzzz tie_F_zxxx tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- the square in front of every word: `tie_SF_x_z` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem tie_SF_x_y (W : Word) :
    R (Word.tri x x (Word.tri x x (Word.tri x x W)))
      (Word.tri y y (Word.tri y y (Word.tri y y W))) :=
  tie_SF_x_z (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `tie_SF_z_x` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem tie_SF_y_x (W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri y y W)))
      (Word.tri x x (Word.tri x x (Word.tri x x W))) :=
  tie_SF_z_x (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- the square behind every word: `tie_SB_z_y` read at the relabelling `swap_xz` (`x` and `z` exchanged), one
application -/
theorem tie_SB_x_y (W : Word) :
    R (Word.tri (Word.tri (Word.tri W x x) x x) x x)
      (Word.tri (Word.tri (Word.tri W y y) y y) y y) :=
  tie_SB_z_y (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xyyy tie_F_yxxx tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `tie_SB_y_z` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem tie_SB_y_x (W : Word) :
    R (Word.tri (Word.tri (Word.tri W y y) y y) y y)
      (Word.tri (Word.tri (Word.tri W x x) x x) x x) :=
  tie_SB_y_z (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xyyy tie_F_yxxx tie_pbB_z W

end

end Tristar3

#print axioms Tristar3.tie_back
#print axioms Tristar3.tie_trans
#print axioms Tristar3.tie_lift_x
#print axioms Tristar3.tie_lift_y
#print axioms Tristar3.tie_lift_z
#print axioms Tristar3.tie_push
#print axioms Tristar3.tie_B_yxxx
#print axioms Tristar3.tie_B_zxxx
#print axioms Tristar3.tie_B_xyyy
#print axioms Tristar3.tie_B_zyyy
#print axioms Tristar3.tie_B_xzzz
#print axioms Tristar3.tie_B_yzzz
#print axioms Tristar3.tie_F_xxxz
#print axioms Tristar3.tie_B_xxxz
#print axioms Tristar3.tie_F_xxxy
#print axioms Tristar3.tie_B_xxxy
#print axioms Tristar3.tie_F_yyyz
#print axioms Tristar3.tie_B_yyyz
#print axioms Tristar3.tie_F_yyyx
#print axioms Tristar3.tie_B_yyyx
#print axioms Tristar3.tie_F_zzzy
#print axioms Tristar3.tie_B_zzzy
#print axioms Tristar3.tie_F_zzzx
#print axioms Tristar3.tie_B_zzzx
#print axioms Tristar3.tie_SF_y_z
#print axioms Tristar3.tie_SF_z_y
#print axioms Tristar3.tie_SB_y_z
#print axioms Tristar3.tie_SB_z_y
#print axioms Tristar3.tie_SF_x_z
#print axioms Tristar3.tie_SF_z_x
#print axioms Tristar3.tie_SB_x_z
#print axioms Tristar3.tie_SB_z_x
#print axioms Tristar3.tie_SF_x_y
#print axioms Tristar3.tie_SF_y_x
#print axioms Tristar3.tie_SB_x_y
#print axioms Tristar3.tie_SB_y_x
