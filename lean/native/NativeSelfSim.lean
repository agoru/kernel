module

prelude
public import NativeFrame7

/-!
# The scale schema read as self-similarity: one frame multiplies the count, two frames add

A theorem whose only hypotheses are the law's 21 rules at its frame holds at the frame `(x^7, y^7, z^7)`: there the
clauses and the pull-backs come by the lap's step (`NativeFrame7`) and the nesting by the lift. The step applies to
its own output: one frame multiplies the count. The lap's step holds the law at two frames for one relation, and adds
six. At the fifth powers and their fifth powers the law is `NativeEmerge`'s.

The word `a -> a^5` writes at `x^7`, `x^7` with `x^5` at each letter, is tied to `[X X [X X X]]` with `X = x^7` by the
nesting (`frame7_f5_tied_x`). The section of `twoframe_ties_yx` follows.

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

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- `x^7` written with `x^5` at each letter, the word `a -> a^5` writes at `x^7`, is tied to `[X X [X X X]]` with `X = x^7` by the nesting at `x` alone: the two are one string and two writings -/
theorem frame7_f5_tied_x :
    R (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))))
      (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x x)) (tie_back tie_refl tie_meet (tie_N12_x x x x
    x)))) (tie_N12_x (tri x x x) x (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x
    (tri x x x))))) (tie_trans tie_refl tie_meet (tie_N12_x x x (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x
    x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x (tri x x
    (tri x x x))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x (tri x x (tri x x x)) (tri (tri x
    x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x))))) (tie_trans tie_refl tie_meet (tie_N12_x x x (tri x x
    (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tie_N23_x x x (tri x x (tri
    x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x))))))))))) (tie_back tie_refl
    tie_meet (tie_N23_x (tri x x (tri x x x)) (tri x x (tri x x x)) x (tri x x (tri x (tri x x (tri x x x)) (tri (tri
    x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))))))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_N12_x x (tri x x x) x x)) (tie_trans tie_refl tie_meet
    (tie_N23_x x (tri x x x) x x) (tie_N23_x x x x (tri x x x))))) (tie_back tie_refl tie_meet (tie_N12_x (tri x x
    (tri x x x)) x (tri x x (tri x x x)) (tri x x (tri x (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x
    (tri x x x)) (tri x x (tri x x x))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_N12_x x (tri x x x) x x)) (tie_trans tie_refl tie_meet
    (tie_N23_x x (tri x x x) x x) (tie_N23_x x x x (tri x x x))))) (tie_back tie_refl tie_meet (tie_N23_x (tri x x
    (tri x x (tri x x x))) (tri x x (tri x x x)) x (tri x (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x
    (tri x x x)) (tri x x (tri x x x))))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x x x x x))) (tie_N12_x x (tri x x x) x x)) (tie_trans tie_refl tie_meet (tie_N23_x x (tri x x x) x x)
    (tie_N23_x x x x (tri x x x))))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x (tri x x x) (tri (tri x x (tri x
    x x)) (tri x x (tri x x x)) (tri x x (tri x x x))))) (tie_trans tie_refl tie_meet (tie_N23_x (tri x x x) x x (tri
    (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tie_N12_x x x x (tri x x (tri (tri x x (tri x
    x x)) (tri x x (tri x x x)) (tri x x (tri x x x))))))) (tie_trans tie_refl tie_meet (tie_N23_x x x x (tri x x (tri
    (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x))))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x
    x))) (tie_trans tie_refl tie_meet (tie_N12_x x (tri x x x) (tri x x (tri x x x)) (tri x x (tri x x x))) (tie_N23_x
    x (tri x x x) (tri x x (tri x x x)) (tri x x (tri x x x)))))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x
    x) (tri x (tri x x (tri x x x)) (tri x x (tri x x x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x x (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x))))
    (tie_N12_x x (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x))))))) (tie_back tie_refl tie_meet
    (tie_N23_x x x (tri (tri x x (tri x x x)) x (tri x x (tri x x x))) (tri x x (tri x x x))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x (tri (tri x x (tri x x x)) x (tri x x (tri x x x))) (tri x x
    (tri x x x)))) (tie_back tie_refl tie_meet (tie_N12_x (tri x x x) (tri x x (tri x x x)) (tri x x (tri x x x)) (tri
    x x (tri x x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x x x)) (tie_back tie_refl tie_meet (tie_N12_x x x x x)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x (tri x x x) (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_x (tri x x x) x x x) (tie_trans tie_refl tie_meet (tie_N12_x x x x (tri x x x))
    (tie_N23_x x x x (tri x x x)))))))) (tie_N12_x (tri x x (tri x x (tri x x x))) x (tri x x (tri x x x)) (tri x x
    (tri x x x)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_back tie_refl tie_meet
    (tie_N23_x x x (tri x x x) x)))) (tie_N12_x x (tri x x (tri x x x)) (tri x x (tri x x (tri x x x))) (tri x x (tri
    x x x))))))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri (tri x x (tri x x x)) x (tri x x (tri x x (tri x x
    x)))) (tri x x (tri x x x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x x x (tri (tri x x (tri x x x)) x (tri x x (tri x x (tri x x x)))) (tri x x (tri x x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri x x x) (tri x x (tri x x x)) (tri x x
    (tri x x (tri x x x))) (tri x x (tri x x x)))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x x))
    (tie_back tie_refl tie_meet (tie_N12_x x x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x (tri x x x) (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x
    (tri x x x) x x x) (tie_trans tie_refl tie_meet (tie_N12_x x x x (tri x x x)) (tie_N23_x x x x (tri x x
    x)))))))))) (tie_trans tie_refl tie_meet (tie_N12_x (tri x x (tri x x (tri x x x))) x (tri x x (tri x x (tri x x
    x))) (tri x x (tri x x x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_back tie_refl tie_meet (tie_N23_x x x
    (tri x x x) x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x (tri x x x))
    x)) (tie_back tie_refl tie_meet (tie_N12_x x x (tri x x (tri x x x)) x)))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x x))
    (tie_back tie_refl tie_meet (tie_N12_x x x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x (tri x x x) (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x
    (tri x x x) x x x) (tie_trans tie_refl tie_meet (tie_N12_x x x x (tri x x x)) (tie_N23_x x x x (tri x x x)))))))))
    (tie_N23_x (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) x (tri x x (tri x x x)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- Q6's clause behind, `w.y.xxx ~ w.xxx.z`, cited at the frame `F^7`: a frame instance, its rules there given by the law at `(x, y, z)` -/
theorem read7_B_yxxx (w : Word) :
    R (tri (tri w (tri y y (tri y y (tri y y y))) (tri x x (tri x x (tri x x x)))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))))
      (tri (tri w (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))) (tri x x (tri x x (tri x x x))) (tri z z (tri z z (tri z z z)))) :=
  (tie_B_yxxx (x := (tri x x (tri x x (tri x x x)))) (y := (tri y y (tri y y (tri y y y)))) (z := (tri z z (tri z z (tri z z z)))) tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x)) (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z)) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z)) (frame7_F_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z) (frame7_pbB_x tie_refl tie_meet tie_cong tie_N12_x
  tie_N23_x tie_pbB_x) w)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- Q6's square in front, `x^6 ~ y^6`, cited at the frame `F^7`: `x^42 ~ y^42` in front of every word -/
theorem read7_SF_x_y (W : Word) :
    R (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) W)))
      (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) W))) :=
  (tie_SF_x_y (x := (tri x x (tri x x (tri x x x)))) (y := (tri y y (tri y y (tri y y y)))) (z := (tri z z (tri z z (tri z z z)))) tie_refl tie_meet tie_cong (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z))
  tie_N23_z tie_N23_z) (frame7_F_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_y) (frame7_F_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y) (frame7_F_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_y tie_pbB_z) (frame7_pbF_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- `frame7_F_yxxx` cited at its own image `F^7`: the clause at `F^49`. The step from a frame to `F^7` is one theorem at a variable frame, and it applies to its own conclusion: a reading multiplies the count -/
theorem frame49_F_yxxx (w : Word) :
    R (tri (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y)))))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) (tri (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) w))
      (tri (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) (tri (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z)))))) w)) :=
  (frame7_F_yxxx (x := (tri x x (tri x x (tri x x x)))) (y := (tri y y (tri y y (tri y y y)))) (z := (tri z z (tri z z (tri z z z)))) tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x)) (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y)) (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z
  tie_N23_z tie_N23_z)) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z
  tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z)) tie_N23_z tie_N23_z) (frame7_F_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z) (frame7_F_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_y) (frame7_F_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_y tie_pbB_z) (frame7_F_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y) (frame7_F_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_y tie_pbB_z) (frame7_F_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_z) (frame7_pbF_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (frame7_pbB_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_x)
    (frame7_pbB_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_z) w)

end

section twoframe
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 x) k3 k4) (tri k1 (tri k2 x k3) k4))
  (tie_N12_y : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 y) k3 k4) (tri k1 (tri k2 y k3) k4))
  (tie_N12_z : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 z) k3 k4) (tri k1 (tri k2 z k3) k4))
  (tie_N23_x : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 x k3) k4) (tri k1 k2 (tri x k3 k4)))
  (tie_N23_y : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 y k3) k4) (tri k1 k2 (tri y k3 k4)))
  (tie_N23_z : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 z k3) k4) (tri k1 k2 (tri z k3 k4)))
  (tie_F_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri x x (tri x z w)))
  (fr_F_xxxx : ∀ (w : Word), R (tri x x (tri x x w)) (tri x x (tri x z w)))
  (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)

include tie_refl tie_meet tie_N12_x tie_N23_x tie_F_yxxx fr_F_xxxx tie_pbB_x in
/-- one relation holding the law at the frame `(x, y, z)` and the clause `tie_F_yxxx` at the frame `(x, x, z)` ties
`y` to `x`: `x.xxx.xxx ~ xxx.z.xxx ~ y.xxx.xxx`, then the pull-back along the doubled `x` behind, three times -/
theorem twoframe_ties_yx :
    R y x :=
  (tie_pbB_x (u := y) (v := x) (tie_pbB_x (u := (tri y x x)) (v := (tri x x x)) (tie_pbB_x (u := (tri (tri y x x) x x)) (v := (tri (tri x x x) x x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x x))) (tie_back tie_refl tie_meet (fr_F_xxxx (tri x x x))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x x)))))))))

end twoframe

end Tristar3
