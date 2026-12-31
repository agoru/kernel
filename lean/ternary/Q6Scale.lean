module

prelude
public import Q6

/-!
# The scale `a -> a^5`: the cube clauses and the square, rewritten, are ties of the cube law

Over `Q6`, whose law is in `Prelude3` (the cube clauses and the pull-backs, assumed there). The square is used through
the square at every pair of letters of `Q6`. Nothing here is assumed.

The scale is the substitution `x -> x^5`, `y -> y^5`, `z -> z^5`. It completes each letter to the centre,
`a.a^5 = a^6`: it reads each letter's cycle of six backwards.

* **The cube clauses** (`scale_<a>_<b>`): each clause `aaa.b ~ c.aaa`, every letter written as its fifth power, is a
  tie: `a^15.b^5 ~ c^5.a^15`, by moving each `b` across `a^15`, five cube clauses for each letter, the letter
  turned at each cube.
* **The square** (`scale_square_<a>_<b>`): `a^30 ~ b^30`, by five square steps.

So the scale carries each cube clause and the square, in front of every word, to a tie of the law. Not written here:
the cube clauses and the square behind every word rewritten (`tie_B_*`, `tie_SB_*`). That it carries every tie is a
schema over the ties and is not stated; that it keeps the classes of count 3 apart, and that it is a duality and not
a copy of the law at another scale, are separations, not stated here.

Each proof is its chain written out: each step a cube clause or the square at its place, read in front when it starts
at an even place and behind the letter before it otherwise.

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

/-! ## The cube clauses, every letter written as its fifth power -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube clause `xxx.y ~ z.xxx` with every letter written as its fifth power: `(x^5)^3.y^5 ~ z^5.(x^5)^3` (25 cube
steps) -/
theorem scale_x_y (W : Word) :
    R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x y (tri y y (tri y y W))))))))))
      (tri z z (tri z z (tri z x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y y W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri y y W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) (tri y y W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z z (tri z x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x)
    (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z z (tri z x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x y (tri x x z) (tri z z (tri z x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z (tri z x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z (tri z x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong
  (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x z) (tri z x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri
  x x x) (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y y (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri y y (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) (tri y y (tri x x (tri x x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) (tri x x (tri x x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z z (tri z x (tri x x (tri x x (tri x x (tri x x
  W))))))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z z (tri z x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_N23_x x y (tri x x z) (tri z z (tri z x (tri x x (tri x x (tri x x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z (tri z x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z (tri z x (tri x x (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z x (tri x x (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x z) (tri z x (tri x x (tri x x (tri x x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x (tri x x (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x (tri x x (tri x x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y y (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))))
  (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri y y (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_N23_x z z (tri x x y) (tri y y (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W))))))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube clause `xxx.z ~ y.xxx` with every letter written as its fifth power: `scale_x_y` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem scale_x_z (W : Word) :
    R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x z (tri z z (tri z z W))))))))))
      (tri y y (tri y y (tri y x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))) :=
  scale_x_y (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the cube clause `yyy.x ~ z.yyy` with every letter written as its fifth power: `scale_x_y` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem scale_y_x (W : Word) :
    R (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y x (tri x x (tri x x W))))))))))
      (tri z z (tri z z (tri z y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y W)))))))))) :=
  scale_x_y (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the cube clause `yyy.z ~ x.yyy` with every letter written as its fifth power: `scale_x_y` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem scale_y_z (W : Word) :
    R (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y z (tri z z (tri z z W))))))))))
      (tri x x (tri x x (tri x y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y W)))))))))) :=
  scale_x_y (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xyyy W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the cube clause `zzz.x ~ y.zzz` with every letter written as its fifth power: `scale_x_y` read at the relabelling
`cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem scale_z_x (W : Word) :
    R (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z x (tri x x (tri x x W))))))))))
      (tri y y (tri y y (tri y z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z W)))))))))) :=
  scale_x_y (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the cube clause `zzz.y ~ x.zzz` with every letter written as its fifth power: `scale_x_y` read at the relabelling
`swap_xz` (`x` and `z` exchanged), one application -/
theorem scale_z_y (W : Word) :
    R (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z y (tri y y (tri y y W))))))))))
      (tri x x (tri x x (tri x z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z W)))))))))) :=
  scale_x_y (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz W

/-! ## The square, every letter written as its fifth power -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- the square `x^6 ~ y^6` with every letter written as its fifth power: `(x^5)^6 ~ (y^5)^6` (5 square steps) -/
theorem scale_square_x_y (W : Word) :
    R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))))))))
      (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y W))))))))))))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W))))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- the square `y^6 ~ z^6` with every letter written as its fifth power: `(y^5)^6 ~ (z^5)^6` (5 square steps) -/
theorem scale_square_y_z (W : Word) :
    R (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y W)))))))))))))))
      (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z W))))))))))))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y W)))))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y W))))))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y W))))))))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri y y (tri y y (tri y y
  W)))))))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x W))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- the square `x^6 ~ z^6` with every letter written as its fifth power: `scale_square_x_y` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem scale_square_x_z (W : Word) :
    R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))))))))))))
      (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z W))))))))))))))) :=
  scale_square_x_y (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

end

end Tristar3

#print axioms Tristar3.scale_x_y
#print axioms Tristar3.scale_x_z
#print axioms Tristar3.scale_y_x
#print axioms Tristar3.scale_y_z
#print axioms Tristar3.scale_z_x
#print axioms Tristar3.scale_z_y
#print axioms Tristar3.scale_square_x_y
#print axioms Tristar3.scale_square_y_z
#print axioms Tristar3.scale_square_x_z
