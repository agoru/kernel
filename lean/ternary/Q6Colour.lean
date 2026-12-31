module

prelude
public import Q6

/-!
# The colour: the law at the frame of the cubes `(x^3, y^3, z^3)`, closed ties

Over `Q6`, whose law is in `Prelude3` (the cube clauses and the pull-backs, assumed there). Nothing here is
assumed.

The frame `(x^3, y^3, z^3)` writes each letter `a` as its cube `[a a a]`, the act of `a`, which carries the other two
letters across it, each turned into the other (`b.aaa ~ aaa.c`). Read at that frame, a word is sent to a word in the
cubes: its colour, the cube map `a -> aaa`, which reads each letter as the act that exchanges the two others.
Here the nesting, the clauses in front and behind and the square at that frame are each a closed tie of the law at
`(x, y, z)`:

* **The nesting at the words** `xxx`, `yyy`, `zzz` (`colour_N12_<a>`, `colour_N23_<a>`), from the nesting at the
  letters: a cube in a middle place opened and closed again by the lift.
* **The six cube clauses** (`colour_F_<b><a>`, `colour_B_<b><a>`): `bbb.(aaa)^3 ~ (aaa)^3.ccc`, in front of every
  word and behind it, each by nine cube steps.
* **The square** (`colour_SF_<a>_<b>`, `colour_SB_<a>_<b>`): `(aaa)^6 ~ (bbb)^6`, in front of every word and behind
  it, by three square steps.

So every relation `R` that holds the law at `(x, y, z)` holds these rules at `(x^3, y^3, z^3)`: the colour is a
push-forward that keeps the ties, one theorem per rule and no statement at every word. A theorem read at that frame also
needs the image of each pull-back along a doubled letter, the pull-back along a doubled cube, a derived rule from its
premise (`Q6Cubes`). No frame is declared here and no theorem is read at it.

* **The cubes on the turns** (`twine_<a>_<b><b>`): `aaa.bb ~ cc.aaa`, the act of `a` carries the turn of `b` to the
  turn of `c`: the intertwiner carries one cycle's turn to another's; the turn `aa` is sent to `(aaa)^2 = a^6`,
  the centre, by the colour.

**What is not here.** That the colour has exactly three images at each count (the cubes at an odd count; the centre,
the turn `xxx.yyy` and its mirror at an even count), that the words of one image and one count, read with their place
in the tree of the turns, are one class (the pull back is exact), and every count of classes: separations, not stated here.
The images at counts 2 and 3 are closed ties already (`hub6_*` of `Q6Rows`, `hub9_*` of `Q6Hub`), each saying that its
pair holds, and no more.

Each chain of single steps applies a cube clause or the square at its place, and the words go from one bracketing
to the next by the nestings at letters; a lift or a nesting at a written word is written out as steps at letters.
Each tie says that its pair holds, and no more.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.

-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
  (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
  (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
  (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
  (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)

/-! ## The nesting at the words of the frame of the cubes, from the nesting at the letters -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- the nesting at the word `xxx`: `[[a b xxx] d e] ~ [a [b xxx d] e]` -/
theorem colour_N12_x (a b d e : Word) :
    R (tri (tri a b (tri x x x)) d e)
      (tri a (tri b (tri x x x) d) e) :=
  tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_N23_x a b x x)) (tie_refl d) (tie_refl e))
    (tie_trans tie_refl tie_meet (tie_N12_x a (tri b x x) d e)
    (tie_cong (tie_refl a) (tie_N12_x b x x d) (tie_refl e)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the nesting at the word `yyy`: `colour_N12_x` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem colour_N12_y (a b d e : Word) :
    R (tri (tri a b (tri y y y)) d e)
      (tri a (tri b (tri y y y) d) e) :=
  colour_N12_x (x := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y a b d e

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the nesting at the word `zzz`: `colour_N12_x` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`,
`z` as `y`), one application -/
theorem colour_N12_z (a b d e : Word) :
    R (tri (tri a b (tri z z z)) d e)
      (tri a (tri b (tri z z z) d) e) :=
  colour_N12_x (x := z) tie_refl tie_meet tie_cong tie_N12_z tie_N23_z a b d e

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- the nesting at the word `xxx`: `[a [b xxx d] e] ~ [a b [xxx d e]]` -/
theorem colour_N23_x (a b d e : Word) :
    R (tri a (tri b (tri x x x) d) e)
      (tri a b (tri (tri x x x) d e)) :=
  tie_trans tie_refl tie_meet (tie_cong (tie_refl a) (tie_N23_x b x x d) (tie_refl e))
    (tie_trans tie_refl tie_meet (tie_N23_x a b (tri x x d) e)
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x x x d e))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the nesting at the word `yyy`: `colour_N23_x` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem colour_N23_y (a b d e : Word) :
    R (tri a (tri b (tri y y y) d) e)
      (tri a b (tri (tri y y y) d e)) :=
  colour_N23_x (x := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y a b d e

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the nesting at the word `zzz`: `colour_N23_x` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`,
`z` as `y`), one application -/
theorem colour_N23_z (a b d e : Word) :
    R (tri a (tri b (tri z z z) d) e)
      (tri a b (tri (tri z z z) d e)) :=
  colour_N23_x (x := z) tie_refl tie_meet tie_cong tie_N12_z tie_N23_z a b d e

/-! ## The six cube clauses at the frame of the cubes, in front of every word -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube clause `y.xxx ~ xxx.z` with every letter written as its cube: `yyy.(xxx)^3 ~ (xxx)^3.zzz`, in front of
every word (nine cube steps) -/
theorem colour_F_yx (w : Word) :
    R (tri (tri y y y) (tri x x x) (tri (tri x x x) (tri x x x) w))
      (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri z z z) w)) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x x) (tri (tri x x x) (tri x x x) w)) (tie_push tie_refl tie_cong (tie_N23_x y x x (tri (tri x x x) (tri x x x) w)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx (tri (tri x x x) (tri x x x) w))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x (tri x x x) x x w)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N12_x x x x (tri x x w))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x x) (tri x x w)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_zxxx x) (tie_refl (tri x x w))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl (tri x x w)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x (tri x x x) x (tri x x w)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yxxx w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x (tri x z w))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x (tri x x (tri x z w)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x x) (tri x x (tri x x (tri x z w))))) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl (tri x x (tri x x (tri x z w)))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl (tri x x (tri x x (tri x z w))))) (tie_N23_z y (tri x x x) x (tri x x (tri x x (tri x z w))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx (tri x x (tri x z w)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z w)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x z) w)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl w)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x x (tri x x (tri x (tri x x (tri x z z)) w))) (tie_F_yxxx (tri x x (tri x (tri x x (tri x z z)) w)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x z z) w)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x (tri x z z) w))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x x) (tri x (tri x z z) w)))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_zxxx x) (tie_refl (tri x (tri x z z) w))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl (tri x (tri x z z) w)))) (tie_push tie_refl tie_cong (tie_N23_y x (tri x x x) x (tri x (tri x z z) w)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x z w)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yxxx (tri z z w)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) (tri x x (tri x z (tri z z w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z w))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z (tri x x x) z z w))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube clause `z.xxx ~ xxx.y` with every letter written as its cube: `colour_F_yx` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem colour_F_zx (w : Word) :
    R (tri (tri z z z) (tri x x x) (tri (tri x x x) (tri x x x) w))
      (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri y y y) w)) :=
  colour_F_yx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the cube clause `x.yyy ~ yyy.z` with every letter written as its cube: `colour_F_yx` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem colour_F_xy (w : Word) :
    R (tri (tri x x x) (tri y y y) (tri (tri y y y) (tri y y y) w))
      (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri z z z) w)) :=
  colour_F_yx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the cube clause `z.yyy ~ yyy.x` with every letter written as its cube: `colour_F_yx` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem colour_F_zy (w : Word) :
    R (tri (tri z z z) (tri y y y) (tri (tri y y y) (tri y y y) w))
      (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri x x x) w)) :=
  colour_F_yx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xyyy w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the cube clause `x.zzz ~ zzz.y` with every letter written as its cube: `colour_F_yx` read at the relabelling
`cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem colour_F_xz (w : Word) :
    R (tri (tri x x x) (tri z z z) (tri (tri z z z) (tri z z z) w))
      (tri (tri z z z) (tri z z z) (tri (tri z z z) (tri y y y) w)) :=
  colour_F_yx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the cube clause `y.zzz ~ zzz.x` with every letter written as its cube: `colour_F_yx` read at the relabelling
`swap_xz` (`x` and `z` exchanged), one application -/
theorem colour_F_yz (w : Word) :
    R (tri (tri y y y) (tri z z z) (tri (tri z z z) (tri z z z) w))
      (tri (tri z z z) (tri z z z) (tri (tri z z z) (tri x x x) w)) :=
  colour_F_yx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz w

/-! ## The six cube clauses at the frame of the cubes, behind every word -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube clause `y.xxx ~ xxx.z` with every letter written as its cube, behind every word (9 cube steps, each behind)
-/
theorem colour_B_yx (w : Word) :
    R (tri (tri w (tri y y y) (tri x x x)) (tri x x x) (tri x x x))
      (tri (tri w (tri x x x) (tri x x x)) (tri x x x) (tri z z z)) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w (tri y y y) x x)) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_y w y y x)) (tie_refl x) (tie_refl x)) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_cong (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x (tri w y y)) (tie_refl (tri x x x)) (tie_refl (tri x x x))))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_N12_y w y x x) (tie_refl x) (tie_refl z)) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_trans tie_refl tie_meet (tie_cong (tie_N12_x w (tri y y x) x z) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_cong (tie_N23_x w (tri y y x) x z) (tie_refl (tri x x x)) (tie_refl (tri x x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w (tri y y x) x z)) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_trans tie_refl tie_meet (tie_N12_z (tri w (tri y y x) x) x (tri x x x) (tri x x x)) (tie_cong (tie_refl (tri w (tri y y x) x)) (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl (tri x x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong
  (tie_refl (tri w (tri y y x) x)) (tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x x) (tie_refl (tri x x x))) (tie_cong (tie_refl (tri w (tri y y x) x)) (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y) (tie_refl (tri x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri w (tri y y x) x) x (tri x x y) (tri x x x))) (tie_cong (tie_N12_x w (tri y y x) x x) (tie_refl (tri x x y)) (tie_refl (tri x x x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_N23_x w (tri y y x) x x) (tie_refl (tri x x y)) (tie_refl (tri x x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri w (tri y y x) (tri x x x)) (tri x x y) x x)) (tie_cong (tie_back tie_refl tie_meet (tie_N12_x (tri w (tri y y x) (tri x x x)) x y x)) (tie_refl x) (tie_refl x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x (tri (tri w (tri y y x) (tri x x x)) x x)) (tie_cong (tie_N12_x (tri w (tri y y x) (tri x x x)) x x x) (tie_refl x) (tie_refl z))) (tie_trans tie_refl tie_meet (tie_N12_x (tri w (tri y y x) (tri x x x)) (tri x x x) x z) (tie_N23_x (tri w (tri y y x) (tri x x x)) (tri x x x) x z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_N23_x w (tri y y x) x x)) (tie_refl (tri x x x))
  (tie_refl (tri x x z))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_refl w) (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x y) (tie_refl x)) (tie_refl (tri x x x)) (tie_refl (tri x x z))) (tie_cong (tie_N23_x w (tri y x x) z x) (tie_refl (tri x x x)) (tie_refl (tri x x z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri w (tri y x x) (tri x z x)) x x (tri x x z))) (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w (tri y x x) z x)) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl (tri x x z)))) (tie_trans tie_refl tie_meet (tie_cong (tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x (tri w (tri y x x) x)) (tie_refl x) (tie_refl (tri x x z))) (tie_N12_y (tri (tri w (tri y x x) x) x x) x x (tri x x z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_N12_x w (tri y x x) x x) (tie_refl (tri x y x)) (tie_refl (tri x x z))) (tie_trans tie_refl tie_meet (tie_cong (tie_N23_x w (tri y x x) x x) (tie_refl (tri x y x)) (tie_refl (tri x x z))) (tie_back tie_refl tie_meet (tie_N23_x (tri w (tri y x x) (tri x x x)) (tri x y x) x z)))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri w (tri y x x) (tri x x x))) (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x x) (tie_refl z)) (tie_trans tie_refl tie_meet (tie_N23_x (tri w (tri y x x) (tri x x x)) (tri x x x) z z) (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w (tri y x x) x x)) (tie_refl (tri x x x)) (tie_refl (tri x z z)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_x w y x x)) (tie_refl x) (tie_refl x)) (tie_refl (tri x x x)) (tie_refl (tri x z z))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x w) (tie_refl x) (tie_refl x)) (tie_refl (tri x x x)) (tie_refl (tri x z z))) (tie_cong (tie_cong (tie_N12_x w x x z) (tie_refl x) (tie_refl x)) (tie_refl (tri x x x)) (tie_refl (tri x z z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_N12_z w (tri x x x) x x) (tie_refl (tri x x x)) (tie_refl (tri x
    z z))) (tie_cong (tie_N23_z w (tri x x x) x x) (tie_refl (tri x x x)) (tie_refl (tri x z z)))) (tie_trans tie_refl tie_meet (tie_N23_x (tri w (tri x x x) (tri z x x)) x x (tri x z z)) (tie_cong (tie_back tie_refl tie_meet (tie_N12_x w x x (tri z x x))) (tie_refl x) (tie_refl (tri x x (tri x z z))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_N23_z (tri w x x) x x x)) (tie_refl x) (tie_refl (tri x x (tri x z z)))) (tie_trans tie_refl tie_meet (tie_N12_x (tri w x x) (tri x z x) x (tri x x (tri x z z))) (tie_cong (tie_refl (tri w x x)) (tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x x) (tie_refl (tri x x (tri x z z)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri w x x) (tri x x x) y (tri x x (tri x z z)))) (tie_back tie_refl tie_meet (tie_N23_x (tri (tri w x x) (tri x x x) x) y x (tri x z z)))) (tie_trans tie_refl tie_meet (tie_cong (tie_N12_x w x (tri x x x) x) (tie_refl (tri y x x)) (tie_refl (tri x z z))) (tie_cong (tie_cong (tie_refl w) (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x)) (tie_refl (tri y x x)) (tie_refl (tri x z z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_N23_x w (tri x x x) x x) (tie_refl (tri y x x)) (tie_refl (tri x z z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri w (tri x x x) (tri x x x)) (tri y x x) z z)) (tie_cong (tie_back tie_refl tie_meet (tie_N12_x (tri w (tri x x x) (tri x x x)) y x x)) (tie_refl z) (tie_refl z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x (tri w (tri x x x) (tri x x x))) (tie_refl z) (tie_refl z)) (tie_cong (tie_N12_x (tri w (tri x x x) (tri x x x)) x x z) (tie_refl z) (tie_refl z)))
    (tie_trans tie_refl tie_meet (tie_N12_z (tri w (tri x x x) (tri x x x)) (tri x x x) z z)
    (tie_N23_z (tri w (tri x x x) (tri x x x)) (tri x x x) z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube clause `z.xxx ~ xxx.y` with every letter written as its cube, behind every word (9 cube steps, each
behind): `colour_B_yx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem colour_B_zx (w : Word) :
    R (tri (tri w (tri z z z) (tri x x x)) (tri x x x) (tri x x x))
      (tri (tri w (tri x x x) (tri x x x)) (tri x x x) (tri y y y)) :=
  colour_B_yx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_yxxx tie_pbB_x w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_y in
/-- the cube clause `x.yyy ~ yyy.z` with every letter written as its cube, behind every word (9 cube steps, each
behind): `colour_B_yx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem colour_B_xy (w : Word) :
    R (tri (tri w (tri x x x) (tri y y y)) (tri y y y) (tri y y y))
      (tri (tri w (tri y y y) (tri y y y)) (tri y y y) (tri z z z)) :=
  colour_B_yx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_y w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y in
/-- the cube clause `z.yyy ~ yyy.x` with every letter written as its cube, behind every word (9 cube steps, each
behind): `colour_B_yx` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem colour_B_zy (w : Word) :
    R (tri (tri w (tri z z z) (tri y y y)) (tri y y y) (tri y y y))
      (tri (tri w (tri y y y) (tri y y y)) (tri y y y) (tri x x x)) :=
  colour_B_yx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_x tie_F_zyyy tie_F_xyyy tie_pbB_y w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- the cube clause `x.zzz ~ zzz.y` with every letter written as its cube, behind every word (9 cube steps, each
behind): `colour_B_yx` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem colour_B_xz (w : Word) :
    R (tri (tri w (tri x x x) (tri z z z)) (tri z z z) (tri z z z))
      (tri (tri w (tri z z z) (tri z z z)) (tri z z z) (tri y y y)) :=
  colour_B_yx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_y tie_F_xzzz tie_F_yzzz tie_pbB_z w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- the cube clause `y.zzz ~ zzz.x` with every letter written as its cube, behind every word (9 cube steps, each
behind): `colour_B_yx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem colour_B_yz (w : Word) :
    R (tri (tri w (tri y y y) (tri z z z)) (tri z z z) (tri z z z))
      (tri (tri w (tri z z z) (tri z z z)) (tri z z z) (tri x x x)) :=
  colour_B_yx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_x tie_F_yzzz tie_F_xzzz tie_pbB_z w

/-! ## The square at the frame of the cubes, in front of every word and behind -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- the square `(xxx)^6 ~ (yyy)^6`, in front of every word (three square steps) -/
theorem colour_SF_x_y (W : Word) :
    R (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) W)))
      (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) W))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x (tri x x x) (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) W))) (tie_N23_x x x (tri x x x) (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x x x x (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) W)))) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) W))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri y y (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) W))))) (tie_back tie_refl tie_meet (tie_N23_y (tri y y y) y y (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N12_x x x (tri x x x) (tri (tri x x x) (tri x x x) W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x x) (tri (tri x x x) (tri x x x) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri (tri x x x) (tri x x x) W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri (tri x x x) (tri x x x) W))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri y y (tri (tri x x x) (tri x x x) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y (tri y y y) y y (tri (tri x x x) (tri x x x) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N12_x x x (tri x x x) W)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x x) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri y y W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y (tri y y y) y y W))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- the square `(yyy)^6 ~ (zzz)^6`, in front of every word (three square steps) -/
theorem colour_SF_y_z (W : Word) :
    R (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) W)))
      (tri (tri z z z) (tri z z z) (tri (tri z z z) (tri z z z) (tri (tri z z z) (tri z z z) W))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y (tri y y y) (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) W))) (tie_N23_y y y (tri y y y) (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y y y y (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) W)))) (tie_back tie_refl tie_meet (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri z z (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) W))))) (tie_back tie_refl tie_meet (tie_N23_z (tri z z z) z z (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N12_y y y (tri y y y) (tri (tri y y y) (tri y y y) W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y y) (tri (tri y y y) (tri y y y) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y (tri (tri y y y) (tri y y y) W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri (tri y y y) (tri y y y) W)))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri z z (tri (tri y y y) (tri y y y) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z (tri z z z) z z (tri (tri y y y) (tri y y y) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N12_y y y (tri y y y) W)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y y) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri z z W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z (tri z z z) z z W))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- the square `(xxx)^6 ~ (yyy)^6`, behind every word (three square steps) -/
theorem colour_SB_x_y (W : Word) :
    R (tri (tri (tri W (tri x x x) (tri x x x)) (tri x x x) (tri x x x)) (tri x x x) (tri x x x))
      (tri (tri (tri W (tri y y y) (tri y y y)) (tri y y y) (tri y y y)) (tri y y y) (tri y y y)) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x W (tri x x x) x x)) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_cong (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_x W x x x)) (tie_refl x) (tie_refl x)) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_refl (tri x x x)) (tie_refl (tri x x x)))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z W) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_cong (tie_cong (tie_cong (tie_N12_y W y y y) (tie_refl y) (tie_refl y)) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_refl (tri x x x)) (tie_refl (tri x x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_N12_y W (tri y y y) y y) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_cong (tie_cong (tie_N23_y W (tri y y y) y y) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_refl (tri x x x)) (tie_refl (tri x x x)))) (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri W (tri y y y) (tri y y y)) (tri x x x) x x))
  (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_x (tri W (tri y y y) (tri y y y)) x x x)) (tie_refl x) (tie_refl x)) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z (tri W (tri y y y) (tri y y y))) (tie_refl (tri x x x)) (tie_refl (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_N12_y (tri W (tri y y y) (tri y y y)) y y y) (tie_refl y) (tie_refl y)) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_cong (tie_N12_y (tri W (tri y y y) (tri y y y)) (tri y y y) y y) (tie_refl (tri x x x)) (tie_refl (tri x x x)))) (tie_trans tie_refl tie_meet (tie_cong (tie_N23_y (tri W (tri y y y) (tri y y y)) (tri y y y) y y) (tie_refl (tri x x x)) (tie_refl (tri x x x))) (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri (tri W (tri y y y) (tri y y y)) (tri y y y) (tri y y y)) (tri x x x) x x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_N12_x (tri (tri W (tri y y y) (tri y y y)) (tri y y y) (tri y y y)) x x x)) (tie_refl x) (tie_refl x)) (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z (tri (tri W (tri y y y) (tri y y y)) (tri y y y) (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_N12_y (tri (tri W (tri y y y) (tri y y y)) (tri y y y) (tri y y y)) y y y) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N12_y (tri (tri W (tri y y y) (tri y y y)) (tri y y y) (tri y y y)) (tri y y y) y y)
    (tie_N23_y (tri (tri W (tri y y y) (tri y y y)) (tri y y y) (tri y y y)) (tri y y y) y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- the square `(yyy)^6 ~ (zzz)^6`, behind every word (three square steps) -/
theorem colour_SB_y_z (W : Word) :
    R (tri (tri (tri W (tri y y y) (tri y y y)) (tri y y y) (tri y y y)) (tri y y y) (tri y y y))
      (tri (tri (tri W (tri z z z) (tri z z z)) (tri z z z) (tri z z z)) (tri z z z) (tri z z z)) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y W (tri y y y) y y)) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_cong (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_y W y y y)) (tie_refl y) (tie_refl y)) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_refl (tri y y y)) (tie_refl (tri y y y)))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x W)) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_cong (tie_cong (tie_cong (tie_N12_z W z z z) (tie_refl z) (tie_refl z)) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_refl (tri y y y)) (tie_refl (tri y y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_N12_z W (tri z z z) z z) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_cong (tie_cong (tie_N23_z W (tri z z z) z z) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_refl (tri y y y)) (tie_refl (tri y y y)))) (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri W (tri z z z) (tri z
  z z)) (tri y y y) y y)) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_y (tri W (tri z z z) (tri z z z)) y y y)) (tie_refl y) (tie_refl y)) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_cong (tie_back tie_refl tie_meet (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x (tri W (tri z z z) (tri z z z)))) (tie_refl (tri y y y)) (tie_refl (tri y y y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_N12_z (tri W (tri z z z) (tri z z z)) z z z) (tie_refl z) (tie_refl z)) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_cong (tie_N12_z (tri W (tri z z z) (tri z z z)) (tri z z z) z z) (tie_refl (tri y y y)) (tie_refl (tri y y y)))) (tie_trans tie_refl tie_meet (tie_cong (tie_N23_z (tri W (tri z z z) (tri z z z)) (tri z z z) z z) (tie_refl (tri y y y)) (tie_refl (tri y y y))) (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri (tri W (tri z z z) (tri z z z)) (tri z z z) (tri z z z)) (tri y y y) y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_N12_y (tri (tri W (tri z z z) (tri z z z)) (tri z z z) (tri z z z)) y y y)) (tie_refl y) (tie_refl y)) (tie_back tie_refl tie_meet (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x (tri (tri W (tri z z z) (tri z z z)) (tri z z z) (tri z z z)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_N12_z (tri (tri W (tri z z z) (tri z z z)) (tri z z z) (tri z z z)) z z z) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N12_z (tri (tri W (tri z z z) (tri z z z)) (tri z z z) (tri z z z)) (tri z z z) z z)
    (tie_N23_z (tri (tri W (tri z z z) (tri z z z)) (tri z z z) (tri z z z)) (tri z z z) z z)))))

/-! ## The intertwiners on the turns: each cube carries the turn of each other letter to the turn of the third -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- `xxx.yy ~ zz.xxx`: the cube of `x` carries the turn `yy` to the turn `zz` (2 cube steps) -/
theorem twine_x_yy (P W : Word) :
    R (tri x x (tri x y (tri y P W)))
      (tri z z (tri x x (tri x P W))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y P W))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x P W)))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y P) W))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx P)) (tie_refl W))) (tie_N23_x z z (tri x x P) W))
    (tie_push tie_refl tie_cong (tie_N23_x x x P W))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- `xxx.zz ~ yy.xxx`: `twine_x_yy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem twine_x_zz (P W : Word) :
    R (tri x x (tri x z (tri z P W)))
      (tri y y (tri x x (tri x P W))) :=
  twine_x_yy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- `yyy.xx ~ zz.yyy`: `twine_x_yy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem twine_y_xx (P W : Word) :
    R (tri y y (tri y x (tri x P W)))
      (tri z z (tri y y (tri y P W))) :=
  twine_x_yy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy P W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- `yyy.zz ~ xx.yyy`: `twine_x_yy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one
application -/
theorem twine_y_zz (P W : Word) :
    R (tri y y (tri y z (tri z P W)))
      (tri x x (tri y y (tri y P W))) :=
  twine_x_yy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz in
/-- `zzz.xx ~ yy.zzz`: `twine_x_yy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one
application -/
theorem twine_z_xx (P W : Word) :
    R (tri z z (tri z x (tri x P W)))
      (tri y y (tri z z (tri z P W))) :=
  twine_x_yy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_yzzz P W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz in
/-- `zzz.yy ~ xx.zzz`: `twine_x_yy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem twine_z_yy (P W : Word) :
    R (tri z z (tri z y (tri y P W)))
      (tri x x (tri z z (tri z P W))) :=
  twine_x_yy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_xzzz P W

end

end Tristar3

#print axioms Tristar3.colour_N12_x
#print axioms Tristar3.colour_N12_y
#print axioms Tristar3.colour_N12_z
#print axioms Tristar3.colour_N23_x
#print axioms Tristar3.colour_N23_y
#print axioms Tristar3.colour_N23_z
#print axioms Tristar3.colour_F_yx
#print axioms Tristar3.colour_F_zx
#print axioms Tristar3.colour_F_xy
#print axioms Tristar3.colour_F_zy
#print axioms Tristar3.colour_F_xz
#print axioms Tristar3.colour_F_yz
#print axioms Tristar3.colour_B_yx
#print axioms Tristar3.colour_B_zx
#print axioms Tristar3.colour_B_xy
#print axioms Tristar3.colour_B_zy
#print axioms Tristar3.colour_B_xz
#print axioms Tristar3.colour_B_yz
#print axioms Tristar3.colour_SF_x_y
#print axioms Tristar3.colour_SF_y_z
#print axioms Tristar3.colour_SB_x_y
#print axioms Tristar3.colour_SB_y_z
#print axioms Tristar3.twine_x_yy
#print axioms Tristar3.twine_x_zz
#print axioms Tristar3.twine_y_xx
#print axioms Tristar3.twine_y_zz
#print axioms Tristar3.twine_z_xx
#print axioms Tristar3.twine_z_yy
