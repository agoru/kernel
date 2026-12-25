module

prelude
public import Q6

/-!
# The colour: the law at the frame of the cubes `(x^3, y^3, z^3)`, closed ties

Over `Q6`, whose law is in `Prelude3` (the side's cube clauses and the demand, assumed there). Nothing here is
assumed.

The frame `(x^3, y^3, z^3)` writes each letter `a` as its cube `[a a a]`, the act of `a`, which carries the other two
letters across it, each turned into the other (`b.aaa ~ aaa.c`). Read at that frame, a word is sent to a word in the
cubes: its colour, the cube map `a -> aaa`, which reads each letter as the act that exchanges the two others.
Here, each rule of the square law at that frame is a closed tie of the law at `(x, y, z)` (at the pull law, the
clauses behind and the square are theorems of `Q6`):

* **The nesting at the words** `xxx`, `yyy`, `zzz` (`colour_N12_<a>`, `colour_N23_<a>`), from the nesting at the
  letters: a cube in a middle place opened and closed again by the lift.
* **The six cube clauses** (`colour_F_<b><a>`, `colour_B_<b><a>`): `bbb.(aaa)^3 ~ (aaa)^3.ccc`, in front of every word
  and behind it, each by nine cube steps (every letter of `bbb` crosses the three cubes of `(aaa)^3`, turned at each).
  P1 alone.
* **The square** (`colour_SF_<a>_<b>`, `colour_SB_<a>_<b>`): `(aaa)^6 ~ (bbb)^6`, in front of every word and behind
  it, by three square steps.

So every relation `R` that holds the square law at `(x, y, z)` holds it at `(x^3, y^3, z^3)`: each of that law's
rules there is one of these theorems: the colour is a push-forward that keeps the ties, one theorem per rule
and no statement at every word. At the pull law, a theorem read at that frame (a frame entry) also needs the image
of each pull-back along a doubled letter, the pull-back along a doubled cube, a derived rule from its premise; it is
not written here, so no frame is declared here and no theorem is read at it.

* **The cubes on the turns** (`twine_<a>_<b><b>`): `aaa.bb ~ cc.aaa`, the act of `a` carries the turn of `b` to the
  turn of `c`: the intertwiner carries one cycle's turn to another's; the turn `aa` is sent to `(aaa)^2 = a^6`,
  the centre, by the colour.

**What is not here.** That the colour has exactly three images at each count (the cubes at an odd count; the centre,
the turn `xxx.yyy` and its mirror at an even count), that the words of one image and one count, read with their place
in the tree of the turns, are one class (the pull back is exact), and every count of classes: separations, not stated here.
The images at counts 2 and 3 are closed ties already (`hub6_*` of `Q6Rows`, `hub9_*` of `Q6Hub`), each saying that its
pair holds, and no more.

Each proof is a chain of single steps that a search on strings found outside Lean, written step by step; a lift or a
nesting at a written word is written out as steps at letters. Each tie says that its pair holds, and no more.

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

/-! ## The nesting at the words of the frame of the cubes, from the nesting at the letters -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- the nesting at the word `xxx`: `[[a b xxx] d e] ~ [a [b xxx d] e]` -/
theorem colour_N12_x (a b d e : Word) :
    R (Word.tri (Word.tri a b (Word.tri x x x)) d e)
      (Word.tri a (Word.tri b (Word.tri x x x) d) e) :=
  tie_meet (tie_meet (tie_N12_x a (Word.tri b x x) d e) (tie_cong (tie_N23_x a b x x) (tie_refl d) (tie_refl e))) (tie_cong (tie_refl a) (tie_N12_x b x x d) (tie_refl e))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the nesting at the word `yyy`: `colour_N12_x` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem colour_N12_y (a b d e : Word) :
    R (Word.tri (Word.tri a b (Word.tri y y y)) d e)
      (Word.tri a (Word.tri b (Word.tri y y y) d) e) :=
  colour_N12_x (x := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y a b d e

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the nesting at the word `zzz`: `colour_N12_x` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`,
`z` as `y`), one application -/
theorem colour_N12_z (a b d e : Word) :
    R (Word.tri (Word.tri a b (Word.tri z z z)) d e)
      (Word.tri a (Word.tri b (Word.tri z z z) d) e) :=
  colour_N12_x (x := z) tie_refl tie_meet tie_cong tie_N12_z tie_N23_z a b d e

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- the nesting at the word `xxx`: `[a [b xxx d] e] ~ [a b [xxx d e]]` -/
theorem colour_N23_x (a b d e : Word) :
    R (Word.tri a (Word.tri b (Word.tri x x x) d) e)
      (Word.tri a b (Word.tri (Word.tri x x x) d e)) :=
  tie_meet (tie_meet (tie_N23_x a b (Word.tri x x d) e) (tie_cong (tie_refl a) (tie_meet (tie_N23_x b x x d) (tie_refl (Word.tri b (Word.tri x x x) d))) (tie_refl e))) (tie_cong (tie_refl a) (tie_refl b) (tie_meet (tie_N12_x x x d e) (tie_refl (Word.tri (Word.tri x x x) d e))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the nesting at the word `yyy`: `colour_N23_x` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem colour_N23_y (a b d e : Word) :
    R (Word.tri a (Word.tri b (Word.tri y y y) d) e)
      (Word.tri a b (Word.tri (Word.tri y y y) d e)) :=
  colour_N23_x (x := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y a b d e

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the nesting at the word `zzz`: `colour_N23_x` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`,
`z` as `y`), one application -/
theorem colour_N23_z (a b d e : Word) :
    R (Word.tri a (Word.tri b (Word.tri z z z) d) e)
      (Word.tri a b (Word.tri (Word.tri z z z) d e)) :=
  colour_N23_x (x := z) tie_refl tie_meet tie_cong tie_N12_z tie_N23_z a b d e

/-! ## The six cube clauses at the frame of the cubes, in front of every word -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube clause `y.xxx ~ xxx.z` with every letter written as its cube: `yyy.(xxx)^3 ~ (xxx)^3.zzz`, in front of every word (9 cube steps) -/
theorem colour_F_yx (w : Word) :
    R (Word.tri (Word.tri y y y) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) w))
      (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri z z z) w)) :=
  tie_meet (tie_meet (tie_N23_y y y (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) w)) (tie_meet (tie_N12_y y y (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) w)) (tie_refl (Word.tri (Word.tri y y y) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) w))))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yxxx (Word.tri x (Word.tri x x x) (Word.tri x x w))) (tie_cong (tie_refl y) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N12_x x x x (Word.tri x x w)) (tie_meet (tie_N23_x (Word.tri x x x) x x w) (tie_refl (Word.tri (Word.tri x x x) (Word.tri x x x) w))))))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_x x x (Word.tri x y x) (Word.tri x x w)) (tie_meet (tie_cong (tie_refl x) (tie_F_zxxx x) (tie_refl (Word.tri x x w))) (tie_N23_x x z (Word.tri x x x) (Word.tri x x w))))) (tie_meet (tie_N23_x x x x (Word.tri x (Word.tri x y x) (Word.tri x x w))) (tie_refl (Word.tri x (Word.tri x x x) (Word.tri x (Word.tri x y x) (Word.tri x x w))))))) (tie_meet (tie_N23_x y x x (Word.tri (Word.tri x x x) (Word.tri x x x) w)) (tie_refl (Word.tri y (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) w)))))) (tie_meet (tie_meet (tie_N23_x y x (Word.tri x z x) (Word.tri x x (Word.tri y x (Word.tri x x w)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_N23_y x x x (Word.tri x x w))) (tie_N23_x y y (Word.tri x x x) (Word.tri x (Word.tri x y x) (Word.tri x x w))))) (tie_meet (tie_meet (tie_F_yxxx (Word.tri x (Word.tri x x y) (Word.tri y x (Word.tri x x w)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_F_zxxx (Word.tri y x (Word.tri x x w))) (tie_refl (Word.tri z x (Word.tri x x (Word.tri y x (Word.tri x x w)))))) (tie_meet (tie_N23_x x x y (Word.tri y x (Word.tri x x w))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y x (Word.tri x x w))))))) (tie_meet (tie_N23_z x x x (Word.tri x x (Word.tri y x (Word.tri x x w)))) (tie_refl (Word.tri x (Word.tri x z x) (Word.tri x x (Word.tri y x (Word.tri x x w))))))))) (tie_meet (tie_N23_x x x z (Word.tri x (Word.tri x x y) (Word.tri y x (Word.tri x x w)))) (tie_meet (tie_N12_x x x z (Word.tri x (Word.tri x x y) (Word.tri y x (Word.tri x x w)))) (tie_meet (tie_meet (tie_N23_y (Word.tri x x x) (Word.tri x x x) y (Word.tri x x (Word.tri x z w))) (tie_meet (tie_cong (tie_refl (Word.tri x x x)) (tie_meet (tie_meet (tie_F_zxxx y) (tie_refl (Word.tri z x (Word.tri x x y)))) (tie_meet (tie_N23_x x x y y) (tie_meet (tie_N12_x x x y y) (tie_refl (Word.tri (Word.tri x x x) y y))))) (tie_F_yxxx w)) (tie_N23_x (Word.tri x x x) z (Word.tri x x y) (Word.tri y x (Word.tri x x w))))) (tie_cong (tie_refl (Word.tri x x x)) (tie_refl (Word.tri x x x)) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z w)) (tie_meet (tie_meet (tie_F_yxxx (Word.tri z z w)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z w)) (tie_meet (tie_N23_x y x (Word.tri x z z) w) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl w)) (tie_N23_x y y (Word.tri x x z) w))))) (tie_meet (tie_N23_x x x z (Word.tri z z w)) (tie_meet (tie_N12_x x x z (Word.tri z z w)) (tie_meet (tie_N23_z (Word.tri x x x) z z w) (tie_refl (Word.tri (Word.tri x x x) (Word.tri z z z) w))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube clause `z.xxx ~ xxx.y` with every letter written as its cube: `colour_F_yx` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem colour_F_zx (w : Word) :
    R (Word.tri (Word.tri z z z) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) w))
      (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri y y y) w)) :=
  colour_F_yx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the cube clause `x.yyy ~ yyy.z` with every letter written as its cube: `colour_F_yx` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem colour_F_xy (w : Word) :
    R (Word.tri (Word.tri x x x) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) w))
      (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri z z z) w)) :=
  colour_F_yx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the cube clause `z.yyy ~ yyy.x` with every letter written as its cube: `colour_F_yx` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem colour_F_zy (w : Word) :
    R (Word.tri (Word.tri z z z) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) w))
      (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri x x x) w)) :=
  colour_F_yx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xyyy w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the cube clause `x.zzz ~ zzz.y` with every letter written as its cube: `colour_F_yx` read at the relabelling
`cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem colour_F_xz (w : Word) :
    R (Word.tri (Word.tri x x x) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) w))
      (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri y y y) w)) :=
  colour_F_yx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the cube clause `y.zzz ~ zzz.x` with every letter written as its cube: `colour_F_yx` read at the relabelling
`swap_xz` (`x` and `z` exchanged), one application -/
theorem colour_F_yz (w : Word) :
    R (Word.tri (Word.tri y y y) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) w))
      (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri x x x) w)) :=
  colour_F_yx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz w

/-! ## The six cube clauses at the frame of the cubes, behind every word -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube clause `y.xxx ~ xxx.z` with every letter written as its cube, behind every word (9 cube steps) -/
theorem colour_B_yx (w : Word) :
    R (Word.tri (Word.tri w (Word.tri y y y) (Word.tri x x x)) (Word.tri x x x) (Word.tri x x x))
      (Word.tri (Word.tri w (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) (Word.tri z z z)) :=
  tie_pbB_x (tie_meet (tie_meet (tie_N23_x (Word.tri w (Word.tri y y y) (Word.tri x x x)) x x (Word.tri x x (Word.tri x x x))) (tie_meet (tie_N23_x (Word.tri w (Word.tri y y y) (Word.tri x x x)) (Word.tri x x x) x (Word.tri x x x)) (tie_meet (tie_N23_x (Word.tri w (Word.tri y y y) (Word.tri x x x)) (Word.tri (Word.tri x x x) x x) x x) (tie_meet (tie_N12_x (Word.tri w (Word.tri y y y) (Word.tri x x x)) (Word.tri (Word.tri x x x) x x) x x) (tie_cong (tie_N23_x (Word.tri w (Word.tri y y y) (Word.tri x x x)) (Word.tri x x x) x x) (tie_refl x) (tie_refl x)))))) (tie_meet (tie_meet (tie_N12_x (Word.tri w y y) (Word.tri y x x) x (Word.tri x x (Word.tri x x (Word.tri x x x)))) (tie_cong (tie_meet (tie_meet (tie_N23_x (Word.tri w y y) y x x) (tie_refl (Word.tri (Word.tri w y y) (Word.tri y x x) x))) (tie_N12_y w y y (Word.tri x x x))) (tie_refl x) (tie_refl (Word.tri x x (Word.tri x x (Word.tri x x x)))))) (tie_meet (tie_meet (tie_N23_y w y (Word.tri x x (Word.tri x z x)) (Word.tri x x (Word.tri x (Word.tri x x x) x))) (tie_meet (tie_N12_y w y (Word.tri x x (Word.tri x z x)) (Word.tri x x (Word.tri x (Word.tri x x x) x))) (tie_cong (tie_refl (Word.tri w y y)) (tie_meet (tie_F_yxxx x) (tie_meet (tie_N23_x y x x x) (tie_meet (tie_N12_x y x x x) (tie_refl (Word.tri (Word.tri y x x) x x))))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x x x x))))) (tie_meet (tie_cong (tie_refl w) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (Word.tri z x (Word.tri x x (Word.tri x (Word.tri x x x) x)))) (tie_refl (Word.tri x (Word.tri x x z) (Word.tri z x (Word.tri x x (Word.tri x (Word.tri x x x) x)))))) (tie_meet (tie_F_yxxx (Word.tri z x (Word.tri x x (Word.tri x (Word.tri x x x) x)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x (Word.tri x x (Word.tri x (Word.tri x x x) x)))) (tie_meet (tie_N23_x y x (Word.tri x z x) (Word.tri x x (Word.tri x (Word.tri x x x) x))) (tie_refl (Word.tri y (Word.tri x x (Word.tri x z x)) (Word.tri x x (Word.tri x (Word.tri x x x) x))))))))) (tie_meet (tie_meet (tie_N23_z w (Word.tri x x x) z (Word.tri x x (Word.tri x y (Word.tri x (Word.tri x x x) x)))) (tie_meet (tie_cong (tie_refl w) (tie_meet (tie_meet (tie_F_yxxx z) (tie_refl (Word.tri y x (Word.tri x x z)))) (tie_meet (tie_N23_x x x z z) (tie_meet (tie_N12_x x x z z) (tie_refl (Word.tri (Word.tri x x x) z z))))) (tie_F_zxxx (Word.tri x (Word.tri x x x) x))) (tie_N23_x w y (Word.tri x x z) (Word.tri z x (Word.tri x x (Word.tri x (Word.tri x x x) x)))))) (tie_meet (tie_cong (tie_refl w) (tie_refl (Word.tri x x x)) (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x (Word.tri y x (Word.tri x x x)) x)) (tie_meet (tie_N23_x z x (Word.tri x y (Word.tri y x (Word.tri x x x))) x) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx (Word.tri y x (Word.tri x x x))) (tie_refl x)) (tie_N23_x z z (Word.tri x x (Word.tri y x (Word.tri x x x))) x)))) (tie_F_zxxx (Word.tri y (Word.tri y x (Word.tri x x x)) x))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x (Word.tri y x (Word.tri x x x)) x) (tie_refl (Word.tri x (Word.tri x x (Word.tri y x (Word.tri x x x))) x))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x y (Word.tri x x x) x)))))) (tie_meet (tie_N23_x w (Word.tri x x x) x (Word.tri x y (Word.tri y (Word.tri y x (Word.tri x x x)) x))) (tie_meet (tie_N23_x w (Word.tri (Word.tri x x x) x x) y (Word.tri y (Word.tri y x (Word.tri x x x)) x)) (tie_meet (tie_meet (tie_cong (tie_N23_x w (Word.tri x x x) x x) (tie_refl y) (tie_meet (tie_meet (tie_F_yxxx (Word.tri z x x)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x x)) (tie_meet (tie_N23_x y x (Word.tri x z x) x) (tie_cong (tie_refl y) (tie_meet (tie_F_yxxx x) (tie_refl (Word.tri y x (Word.tri x x x)))) (tie_refl x))))) (tie_meet (tie_N23_x x x z (Word.tri z x x)) (tie_refl (Word.tri x (Word.tri x x z) (Word.tri z x x)))))) (tie_N12_x w (Word.tri (Word.tri x x x) x x) y (Word.tri y (Word.tri y x (Word.tri x x x)) x))) (tie_meet (tie_meet (tie_cong (tie_refl (Word.tri w (Word.tri x x x) (Word.tri x x x))) (tie_F_yxxx z) (tie_refl (Word.tri z x x))) (tie_N23_x (Word.tri w (Word.tri x x x) (Word.tri x x x)) y (Word.tri x x z) (Word.tri z x x))) (tie_meet (tie_N12_x (Word.tri w (Word.tri x x x) (Word.tri x x x)) x (Word.tri x z z) (Word.tri z x x)) (tie_meet (tie_N23_z (Word.tri (Word.tri w (Word.tri x x x) (Word.tri x x x)) x x) (Word.tri x z z) x x) (tie_meet (tie_N12_z (Word.tri (Word.tri w (Word.tri x x x) (Word.tri x x x)) x x) (Word.tri x z z) x x) (tie_cong (tie_meet (tie_meet (tie_N23_z (Word.tri (Word.tri w (Word.tri x x x) (Word.tri x x x)) x x) x z z) (tie_refl (Word.tri (Word.tri (Word.tri w (Word.tri x x x) (Word.tri x x x)) x x) (Word.tri x z z) z))) (tie_N12_x (Word.tri w (Word.tri x x x) (Word.tri x x x)) x x (Word.tri z z z))) (tie_refl x) (tie_refl x)))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube clause `z.xxx ~ xxx.y` with every letter written as its cube, behind every word (9 cube steps):
`colour_B_yx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem colour_B_zx (w : Word) :
    R (Word.tri (Word.tri w (Word.tri z z z) (Word.tri x x x)) (Word.tri x x x) (Word.tri x x x))
      (Word.tri (Word.tri w (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) (Word.tri y y y)) :=
  colour_B_yx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_pbB_x w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_y in
/-- the cube clause `x.yyy ~ yyy.z` with every letter written as its cube, behind every word (9 cube steps):
`colour_B_yx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem colour_B_xy (w : Word) :
    R (Word.tri (Word.tri w (Word.tri x x x) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y))
      (Word.tri (Word.tri w (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri z z z)) :=
  colour_B_yx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_y w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_y in
/-- the cube clause `z.yyy ~ yyy.x` with every letter written as its cube, behind every word (9 cube steps):
`colour_B_yx` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem colour_B_zy (w : Word) :
    R (Word.tri (Word.tri w (Word.tri z z z) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y))
      (Word.tri (Word.tri w (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri x x x)) :=
  colour_B_yx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xyyy tie_pbB_y w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- the cube clause `x.zzz ~ zzz.y` with every letter written as its cube, behind every word (9 cube steps):
`colour_B_yx` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem colour_B_xz (w : Word) :
    R (Word.tri (Word.tri w (Word.tri x x x) (Word.tri z z z)) (Word.tri z z z) (Word.tri z z z))
      (Word.tri (Word.tri w (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) (Word.tri y y y)) :=
  colour_B_yx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_pbB_z w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- the cube clause `y.zzz ~ zzz.x` with every letter written as its cube, behind every word (9 cube steps):
`colour_B_yx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem colour_B_yz (w : Word) :
    R (Word.tri (Word.tri w (Word.tri y y y) (Word.tri z z z)) (Word.tri z z z) (Word.tri z z z))
      (Word.tri (Word.tri w (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) (Word.tri x x x)) :=
  colour_B_yx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz tie_pbB_z w

/-! ## The square at the frame of the cubes, in front of every word and behind -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- the square `(xxx)^6 ~ (yyy)^6`, in front of every word (three square steps) -/
theorem colour_SF_x_y (W : Word) :
    R (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) W)))
      (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W))) :=
  tie_meet (tie_meet (tie_N23_x x x (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) W))) (tie_meet (tie_N12_x x x (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) W))) (tie_refl (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) W)))))) (tie_meet (tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y y (Word.tri y y W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_x x x (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) W)) (tie_meet (tie_N12_x x x (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) W)) (tie_refl (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_x x x x (Word.tri (Word.tri x x x) (Word.tri x x x) W)) (tie_refl (Word.tri x (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x x x W)) (tie_meet (tie_N23_x x x (Word.tri x x x) W) (tie_meet (tie_N12_x x x (Word.tri x x x) W) (tie_refl (Word.tri (Word.tri x x x) (Word.tri x x x) W))))) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))))))) (tie_meet (tie_N23_x x x x (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) W))) (tie_refl (Word.tri x (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) W)))))))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y y (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W))) (tie_refl (Word.tri y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y y (Word.tri (Word.tri y y y) (Word.tri y y y) W)) (tie_refl (Word.tri y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y (Word.tri y y y) W) (tie_meet (tie_N12_y y y (Word.tri y y y) W) (tie_refl (Word.tri (Word.tri y y y) (Word.tri y y y) W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_y y y y W))))))) (tie_meet (tie_N23_y y y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W)) (tie_meet (tie_N12_y y y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W)) (tie_refl (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W)))))) (tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (Word.tri y y (Word.tri y y (Word.tri y y W)))) (tie_refl (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y y (Word.tri y y W))))))))))))) (tie_meet (tie_N23_y y y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W))) (tie_meet (tie_N12_y y y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W))) (tie_refl (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- the square `(yyy)^6 ~ (zzz)^6`, in front of every word (three square steps) -/
theorem colour_SF_y_z (W : Word) :
    R (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W)))
      (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) W))) :=
  tie_meet (tie_meet (tie_N23_y y y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W))) (tie_meet (tie_N12_y y y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W))) (tie_refl (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W)))))) (tie_meet (tie_meet (tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri z z (Word.tri z z (Word.tri z z W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W)) (tie_meet (tie_N12_y y y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W)) (tie_refl (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y y (Word.tri (Word.tri y y y) (Word.tri y y y) W)) (tie_refl (Word.tri y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_y y y y W)) (tie_meet (tie_N23_y y y (Word.tri y y y) W) (tie_meet (tie_N12_y y y (Word.tri y y y) W) (tie_refl (Word.tri (Word.tri y y y) (Word.tri y y y) W))))) (tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x W))))))))) (tie_meet (tie_N23_y y y y (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W))) (tie_refl (Word.tri y (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) W)))))))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_z z z z (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) W))) (tie_refl (Word.tri z (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_z z z z (Word.tri (Word.tri z z z) (Word.tri z z z) W)) (tie_refl (Word.tri z (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) W)))) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_z z z (Word.tri z z z) W) (tie_meet (tie_N12_z z z (Word.tri z z z) W) (tie_refl (Word.tri (Word.tri z z z) (Word.tri z z z) W)))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_z z z z W))))))) (tie_meet (tie_N23_z z z (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) W)) (tie_meet (tie_N12_z z z (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) W)) (tie_refl (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) W)))))) (tie_meet (tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (Word.tri z z (Word.tri z z (Word.tri z z W)))) (tie_refl (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri z z (Word.tri z z (Word.tri z z W))))))))))))) (tie_meet (tie_N23_z z z (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) W))) (tie_meet (tie_N12_z z z (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) W))) (tie_refl (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri z z z) W))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_x tie_pbB_z in
/-- the square `(xxx)^6 ~ (yyy)^6`, behind every word (three square steps) -/
theorem colour_SB_x_y (W : Word) :
    R (Word.tri (Word.tri (Word.tri W (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) (Word.tri x x x))
      (Word.tri (Word.tri (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y)) :=
  tie_pbB_x (tie_meet (tie_meet (tie_N23_x W x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x x))))))))) (tie_meet (tie_N12_x W x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x x))))))))) (tie_meet (tie_N23_x (Word.tri W x x) x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x x)))))))) (tie_meet (tie_N12_x (Word.tri W x x) x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x x)))))))) (tie_meet (tie_N23_x (Word.tri (Word.tri W x x) x x) x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x x))))))) (tie_meet (tie_N12_x (Word.tri (Word.tri W x x) x x) x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x x))))))) (tie_meet (tie_N23_x (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x x)))))) (tie_meet (tie_N12_x (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x x)))))) (tie_meet (tie_N23_x (Word.tri (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x) x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x x))))) (tie_meet (tie_N12_x (Word.tri (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x) x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x x))))) (tie_meet (tie_N23_x (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x) x x) x x (Word.tri x x (Word.tri x x (Word.tri x x x)))) (tie_meet (tie_N12_x (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x) x x) x x (Word.tri x x (Word.tri x x (Word.tri x x x)))) (tie_meet (tie_N23_x (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x) x x) x x) x x (Word.tri x x (Word.tri x x x))) (tie_meet (tie_N12_x (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x) x x) x x) x x (Word.tri x x (Word.tri x x x))) (tie_meet (tie_N23_x (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x) x x) x x) x x) x x (Word.tri x x x)) (tie_meet (tie_N12_x (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x) x x) x x) x x) x x (Word.tri x x x)) (tie_meet (tie_N23_x (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x) x x) x x) x x) x x) x x x) (tie_meet (tie_N12_x (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W x x) x x) x x) x x) x x) x x) x x) x x) x x x) (tie_cong (tie_meet (tie_meet (tie_N12_x (Word.tri (Word.tri W (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) x x) (tie_cong (tie_meet (tie_N12_x (Word.tri (Word.tri W (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) (Word.tri x x x)) x x x) (tie_cong (tie_cong (tie_meet (tie_N23_x (Word.tri W (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) x x) (tie_meet (tie_N12_x (Word.tri W (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) x x) (tie_cong (tie_meet (tie_N12_x (Word.tri W (Word.tri x x x) (Word.tri x x x)) x x x) (tie_cong (tie_cong (tie_meet (tie_N23_x W (Word.tri x x x) x x) (tie_meet (tie_N12_x W (Word.tri x x x) x x) (tie_cong (tie_meet (tie_N12_x W x x x) (tie_refl (Word.tri (Word.tri W x x) x x))) (tie_refl x) (tie_refl x)))) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x))) (tie_refl x) (tie_refl x)))) (tie_refl x) (tie_refl x)) (tie_refl x) (tie_refl x))) (tie_refl x) (tie_refl x))) (tie_N23_x (Word.tri (Word.tri W (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) (Word.tri x x x)) (Word.tri x x x) x x)) (tie_refl x) (tie_refl x)))))))))))))))))))) (tie_meet (tie_cong (tie_refl W) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N12_x x x x (Word.tri x x (Word.tri x x x))) (tie_meet (tie_N23_x (Word.tri x x x) x x (Word.tri x x x)) (tie_meet (tie_N12_x (Word.tri x x x) x x (Word.tri x x x)) (tie_meet (tie_N23_x (Word.tri (Word.tri x x x) x x) x x x) (tie_meet (tie_meet (tie_N12_y x y y (Word.tri y y (Word.tri y x x))) (tie_meet (tie_N23_y (Word.tri x y y) y y (Word.tri y x x)) (tie_meet (tie_N12_y (Word.tri x y y) y y (Word.tri y x x)) (tie_meet (tie_N23_y (Word.tri (Word.tri x y y) y y) y x x) (tie_meet (tie_N12_y (Word.tri (Word.tri x y y) y y) y x x) (tie_meet (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl x)) (tie_N12_x (Word.tri (Word.tri x x x) x x) x x x))))))) (tie_N23_y x y y (Word.tri y y (Word.tri y x x)))))))) (tie_N23_x x x x (Word.tri x x (Word.tri x x x)))))))))) (tie_meet (tie_N23_x W x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x))))))))) (tie_meet (tie_N12_x W x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x))))))))) (tie_meet (tie_N23_x (Word.tri W x x) x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))) (tie_meet (tie_N12_x (Word.tri W x x) x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))) (tie_meet (tie_N23_x (Word.tri (Word.tri W x x) x x) x x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x))))))) (tie_meet (tie_meet (tie_N23_y W y y (Word.tri y y (Word.tri y x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x))))))))) (tie_meet (tie_N12_y W y y (Word.tri y y (Word.tri y x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x))))))))) (tie_meet (tie_N23_y (Word.tri W y y) y y (Word.tri y x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))) (tie_meet (tie_N12_y (Word.tri W y y) y y (Word.tri y x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))) (tie_meet (tie_N23_y (Word.tri (Word.tri W y y) y y) y x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x))))))) (tie_meet (tie_N12_y (Word.tri (Word.tri W y y) y y) y x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x))))))) (tie_meet (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z W) (tie_refl x) (tie_refl (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))) (tie_N12_x (Word.tri (Word.tri W x x) x x) x x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))))))))) (tie_meet (tie_cong (tie_refl W) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N12_x y x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x)))))) (tie_meet (tie_N23_x (Word.tri y x x) x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x))))) (tie_meet (tie_N12_x (Word.tri y x x) x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x))))) (tie_meet (tie_N23_x (Word.tri (Word.tri y x x) x x) x y (Word.tri y y (Word.tri y y (Word.tri y x x)))) (tie_meet (tie_meet (tie_N12_y y y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x)))))) (tie_meet (tie_N23_y (Word.tri y y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))) (tie_meet (tie_N12_y (Word.tri y y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))) (tie_meet (tie_N23_y (Word.tri (Word.tri y y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y x x)))) (tie_meet (tie_N12_y (Word.tri (Word.tri y y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y x x)))) (tie_meet (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z y) (tie_refl y) (tie_refl (Word.tri y y (Word.tri y y (Word.tri y x x))))) (tie_N12_x (Word.tri (Word.tri y x x) x x) x y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))))) (tie_N23_y y y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))))))))) (tie_N23_x y x x (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))))) (tie_meet (tie_N23_y W y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))))))) (tie_meet (tie_N12_y W y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))))))) (tie_meet (tie_N23_y (Word.tri W y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))) (tie_meet (tie_N12_y (Word.tri W y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))) (tie_meet (tie_N23_y (Word.tri (Word.tri W y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))))) (tie_meet (tie_N12_y (Word.tri (Word.tri W y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))))) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x)))))) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x)))))) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y x x)))) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y x x)))) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y (Word.tri y y (Word.tri y x x))) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y (Word.tri y y (Word.tri y x x))) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y) y y (Word.tri y x x)) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y) y y (Word.tri y x x)) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y) y y) y x x) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y) y y) y x x) (tie_cong (tie_meet (tie_meet (tie_N12_y (Word.tri (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) y y) (tie_cong (tie_meet (tie_N12_y (Word.tri (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y)) y y y) (tie_cong (tie_cong (tie_meet (tie_N23_y (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) y y) (tie_meet (tie_N12_y (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) y y) (tie_cong (tie_meet (tie_N12_y (Word.tri W (Word.tri y y y) (Word.tri y y y)) y y y) (tie_cong (tie_cong (tie_meet (tie_N23_y W (Word.tri y y y) y y) (tie_meet (tie_N12_y W (Word.tri y y y) y y) (tie_cong (tie_meet (tie_N12_y W y y y) (tie_refl (Word.tri (Word.tri W y y) y y))) (tie_refl y) (tie_refl y)))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y))) (tie_refl y) (tie_refl y)))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y))) (tie_refl y) (tie_refl y))) (tie_N23_y (Word.tri (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) y y)) (tie_refl x) (tie_refl x)))))))))))))))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- the square `(yyy)^6 ~ (zzz)^6`, behind every word (three square steps) -/
theorem colour_SB_y_z (W : Word) :
    R (Word.tri (Word.tri (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y))
      (Word.tri (Word.tri (Word.tri W (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) (Word.tri z z z)) :=
  tie_pbB_x (tie_meet (tie_meet (tie_N23_y W y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))))))) (tie_meet (tie_N12_y W y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))))))) (tie_meet (tie_N23_y (Word.tri W y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))) (tie_meet (tie_N12_y (Word.tri W y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x)))))))) (tie_meet (tie_N23_y (Word.tri (Word.tri W y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))))) (tie_meet (tie_N12_y (Word.tri (Word.tri W y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))))) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x)))))) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x)))))) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y x x))))) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y x x)))) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y (Word.tri y y (Word.tri y y (Word.tri y x x)))) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y (Word.tri y y (Word.tri y x x))) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y (Word.tri y y (Word.tri y x x))) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y) y y (Word.tri y x x)) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y) y y (Word.tri y x x)) (tie_meet (tie_N23_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y) y y) y x x) (tie_meet (tie_N12_y (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W y y) y y) y y) y y) y y) y y) y y) y y) y x x) (tie_cong (tie_meet (tie_meet (tie_N12_y (Word.tri (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) y y) (tie_cong (tie_meet (tie_N12_y (Word.tri (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y)) y y y) (tie_cong (tie_cong (tie_meet (tie_N23_y (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) y y) (tie_meet (tie_N12_y (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) y y) (tie_cong (tie_meet (tie_N12_y (Word.tri W (Word.tri y y y) (Word.tri y y y)) y y y) (tie_cong (tie_cong (tie_meet (tie_N23_y W (Word.tri y y y) y y) (tie_meet (tie_N12_y W (Word.tri y y y) y y) (tie_cong (tie_meet (tie_N12_y W y y y) (tie_refl (Word.tri (Word.tri W y y) y y))) (tie_refl y) (tie_refl y)))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y))) (tie_refl y) (tie_refl y)))) (tie_refl y) (tie_refl y)) (tie_refl y) (tie_refl y))) (tie_refl y) (tie_refl y))) (tie_N23_y (Word.tri (Word.tri W (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) (Word.tri y y y)) (Word.tri y y y) y y)) (tie_refl x) (tie_refl x)))))))))))))))))))) (tie_meet (tie_cong (tie_refl W) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y y (Word.tri y y (Word.tri y z (Word.tri z z (Word.tri z z (Word.tri z x x)))))) (tie_meet (tie_N12_y y y y (Word.tri y y (Word.tri y z (Word.tri z z (Word.tri z z (Word.tri z x x)))))) (tie_meet (tie_N23_y (Word.tri y y y) y y (Word.tri y z (Word.tri z z (Word.tri z z (Word.tri z x x))))) (tie_meet (tie_N12_y (Word.tri y y y) y y (Word.tri y z (Word.tri z z (Word.tri z z (Word.tri z x x))))) (tie_meet (tie_N23_y (Word.tri (Word.tri y y y) y y) y z (Word.tri z z (Word.tri z z (Word.tri z x x)))) (tie_meet (tie_meet (tie_N12_z y z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))) (tie_meet (tie_N23_z (Word.tri y z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))) (tie_meet (tie_N12_z (Word.tri y z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))) (tie_meet (tie_N23_z (Word.tri (Word.tri y z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z x x)))) (tie_meet (tie_N12_z (Word.tri (Word.tri y z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z x x)))) (tie_meet (tie_cong (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl z) (tie_refl (Word.tri z z (Word.tri z z (Word.tri z x x))))) (tie_N12_y (Word.tri (Word.tri y y y) y y) y z (Word.tri z z (Word.tri z z (Word.tri z x x)))))))))) (tie_N23_z y z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N12_y y y y (Word.tri y y (Word.tri y x x))) (tie_meet (tie_N23_y (Word.tri y y y) y y (Word.tri y x x)) (tie_meet (tie_N12_y (Word.tri y y y) y y (Word.tri y x x)) (tie_meet (tie_N23_y (Word.tri (Word.tri y y y) y y) y x x) (tie_meet (tie_meet (tie_N12_z y z z (Word.tri z z (Word.tri z x x))) (tie_meet (tie_N23_z (Word.tri y z z) z z (Word.tri z x x)) (tie_meet (tie_N12_z (Word.tri y z z) z z (Word.tri z x x)) (tie_meet (tie_N23_z (Word.tri (Word.tri y z z) z z) z x x) (tie_meet (tie_N12_z (Word.tri (Word.tri y z z) z z) z x x) (tie_meet (tie_cong (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl x) (tie_refl x)) (tie_N12_y (Word.tri (Word.tri y y y) y y) y x x))))))) (tie_N23_z y z z (Word.tri z z (Word.tri z x x)))))))) (tie_N23_y y y y (Word.tri y y (Word.tri y x x))))))))))) (tie_meet (tie_N23_y W y y (Word.tri y y (Word.tri y z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))))) (tie_meet (tie_N12_y W y y (Word.tri y y (Word.tri y z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))))) (tie_meet (tie_N23_y (Word.tri W y y) y y (Word.tri y z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))))) (tie_meet (tie_N12_y (Word.tri W y y) y y (Word.tri y z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))))) (tie_meet (tie_N23_y (Word.tri (Word.tri W y y) y y) y z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))) (tie_meet (tie_meet (tie_N23_z W z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))))) (tie_meet (tie_N12_z W z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))))) (tie_meet (tie_N23_z (Word.tri W z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))))) (tie_meet (tie_N12_z (Word.tri W z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))))) (tie_meet (tie_N23_z (Word.tri (Word.tri W z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))) (tie_meet (tie_N12_z (Word.tri (Word.tri W z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))) (tie_meet (tie_cong (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x W) (tie_refl z) (tie_refl (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))))) (tie_N12_y (Word.tri (Word.tri W y y) y y) y z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))))))))))) (tie_meet (tie_N23_z W z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))))) (tie_meet (tie_N12_z W z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))))) (tie_meet (tie_N23_z (Word.tri W z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))))) (tie_meet (tie_N12_z (Word.tri W z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))))) (tie_meet (tie_N23_z (Word.tri (Word.tri W z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))) (tie_meet (tie_N12_z (Word.tri (Word.tri W z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))))) (tie_meet (tie_N23_z (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))) (tie_meet (tie_N12_z (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x)))))) (tie_meet (tie_N23_z (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))) (tie_meet (tie_N12_z (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z x x))))) (tie_meet (tie_N23_z (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z x x)))) (tie_meet (tie_N12_z (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z) z z) z z (Word.tri z z (Word.tri z z (Word.tri z x x)))) (tie_meet (tie_N23_z (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z) z z) z z) z z (Word.tri z z (Word.tri z x x))) (tie_meet (tie_N12_z (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z) z z) z z) z z (Word.tri z z (Word.tri z x x))) (tie_meet (tie_N23_z (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z) z z) z z) z z) z z (Word.tri z x x)) (tie_meet (tie_N12_z (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z) z z) z z) z z) z z (Word.tri z x x)) (tie_meet (tie_N23_z (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z) z z) z z) z z) z z) z x x) (tie_meet (tie_N12_z (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri (Word.tri W z z) z z) z z) z z) z z) z z) z z) z z) z x x) (tie_cong (tie_meet (tie_meet (tie_N12_z (Word.tri (Word.tri W (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) z z) (tie_cong (tie_meet (tie_N12_z (Word.tri (Word.tri W (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) (Word.tri z z z)) z z z) (tie_cong (tie_cong (tie_meet (tie_N23_z (Word.tri W (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) z z) (tie_meet (tie_N12_z (Word.tri W (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) z z) (tie_cong (tie_meet (tie_N12_z (Word.tri W (Word.tri z z z) (Word.tri z z z)) z z z) (tie_cong (tie_cong (tie_meet (tie_N23_z W (Word.tri z z z) z z) (tie_meet (tie_N12_z W (Word.tri z z z) z z) (tie_cong (tie_meet (tie_N12_z W z z z) (tie_refl (Word.tri (Word.tri W z z) z z))) (tie_refl z) (tie_refl z)))) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z))) (tie_refl z) (tie_refl z)))) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl z))) (tie_refl z) (tie_refl z))) (tie_N23_z (Word.tri (Word.tri W (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) (Word.tri z z z)) (Word.tri z z z) z z)) (tie_refl x) (tie_refl x))))))))))))))))))))))))))))

/-! ## The intertwiners on the turns: each cube carries the turn of each other letter to the turn of the third -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- `xxx.yy ~ zz.xxx`: the cube of `x` carries the turn `yy` to the turn `zz` (2 cube steps) -/
theorem twine_x_yy (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y P W)))
      (Word.tri z z (Word.tri x x (Word.tri x P W))) :=
  tie_meet (tie_F_zxxx (Word.tri y P W)) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x P W)) (tie_meet (tie_N23_x z x (Word.tri x y P) W) (tie_meet (tie_meet (tie_N23_x z z (Word.tri x x P) W) (tie_cong (tie_refl z) (tie_F_zxxx P) (tie_refl W))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x x x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- `xxx.zz ~ yy.xxx`: `twine_x_yy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem twine_x_zz (P W : Word) :
    R (Word.tri x x (Word.tri x z (Word.tri z P W)))
      (Word.tri y y (Word.tri x x (Word.tri x P W))) :=
  twine_x_yy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- `yyy.xx ~ zz.yyy`: `twine_x_yy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem twine_y_xx (P W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri x P W)))
      (Word.tri z z (Word.tri y y (Word.tri y P W))) :=
  twine_x_yy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy P W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- `yyy.zz ~ xx.yyy`: `twine_x_yy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one
application -/
theorem twine_y_zz (P W : Word) :
    R (Word.tri y y (Word.tri y z (Word.tri z P W)))
      (Word.tri x x (Word.tri y y (Word.tri y P W))) :=
  twine_x_yy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz in
/-- `zzz.xx ~ yy.zzz`: `twine_x_yy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one
application -/
theorem twine_z_xx (P W : Word) :
    R (Word.tri z z (Word.tri z x (Word.tri x P W)))
      (Word.tri y y (Word.tri z z (Word.tri z P W))) :=
  twine_x_yy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_yzzz P W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz in
/-- `zzz.yy ~ xx.zzz`: `twine_x_yy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem twine_z_yy (P W : Word) :
    R (Word.tri z z (Word.tri z y (Word.tri y P W)))
      (Word.tri x x (Word.tri z z (Word.tri z P W))) :=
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
