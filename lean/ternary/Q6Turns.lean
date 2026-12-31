module

prelude
public import Q6

/-!
# The turn and its mirror on every row of three letters, closed ties

Over `Q6`, whose law is in `Prelude3` (the cube clauses and the pull-backs, assumed there). The square is not used here.
Nothing here is assumed.

Closed ties in every context after the row, as in `Q6Rows`: `T.r` has an odd count of letters, so each tie
carries two words `P W` after the row, and `T.r ~ rho(r).T` below reads `T.r.P.W ~ rho(r).T.P.W`.

The turn `T = xxx.yyy` moves every letter `x -> y -> z -> x`, its mirror `T' = yyy.xxx` moves them back. `Q6Rows`
writes the turn on the letters and on the eighteen words of the place row, and the mirror turn on the letters. Here:

* **The turn on the other nine rows** (`turn_T_<r>`): `T.r ~ rho(r).T` for the three cubes and the six words of three
  different letters.
* **The mirror turn on all 27 rows** (`turn_T'_<r>`): `T'.r ~ rho'(r).T'`.

So with `Q6Rows` both turns carry every row of three letters across them, each letter turned, the two in opposite
senses: each keeps the cubes, the nine, the nine' and the words of three different letters as sets. That the
rows are 27 classes, apart, is not proved as a congruence or a derived rule.

Each chain of single steps applies a cube clause or the square at its place, and the words go from one bracketing
to the next by the nestings at letters; a lift or a nesting at a written word is written out as steps at letters.
Each tie says that its pair holds, and no more.
Each step is a cube clause at its place.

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

/-! ## The turn `T = xxx.yyy` on the cubes and on the words of three different letters -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- the turn on the row `xxx`: `T.xxx ~ yyy.T` -/
theorem turn_T_xxx (P W : Word) :
    R (tri x x (tri x y (tri y y (tri x x (tri x P W)))))
      (tri y y (tri y x (tri x x (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri x x (tri x P W)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri x x (tri x P W)))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri x x (tri x P W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri x x (tri x P W))) (tie_push tie_refl tie_cong (tie_N23_z y y z (tri x x (tri x P W))))) (tie_trans tie_refl tie_meet (tie_F_xyyy (tri z z (tri x x (tri x P W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x P) W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zxxx P) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z x (tri x y P) W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y P W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y z (tri x x y) (tri y P W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_zxxx y) (tie_refl (tri y P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x y x (tri x y y) (tri y P W)))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y P W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- the turn on the row `yyy`: `T.yyy ~ zzz.T` -/
theorem turn_T_yyy (P W : Word) :
    R (tri x x (tri x y (tri y y (tri y y (tri y P W)))))
      (tri z z (tri z x (tri x x (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y y (tri y P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y (tri y P W)))))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri y y (tri y P W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y (tri y P W))))) (tie_N23_x z z (tri x x y) (tri y y (tri y P W)))) (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y (tri y P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y P W)))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- the turn on the row `zzz`: `T.zzz ~ xxx.T` -/
theorem turn_T_zzz (P W : Word) :
    R (tri x x (tri x y (tri y y (tri z z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri z P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri z P W))))) (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y z) (tri z P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the turn on the row `xyz`: `T.xyz ~ yzx.T` -/
theorem turn_T_xyz (P W : Word) :
    R (tri x x (tri x y (tri y y (tri x y (tri z P W)))))
      (tri y z (tri x x (tri x x (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y y (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y x y) (tri z P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy y)) (tie_refl (tri z P W))))) (tie_push tie_refl tie_cong (tie_N23_y x z (tri y y y) (tri z P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y (tri z P W))))) (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y (tri y y (tri z P W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y (tri z P W)))))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y) (tri y y (tri z P W))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y (tri z P W))))) (tie_N23_x y z (tri x x y) (tri y y (tri z P W)))) (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_back tie_refl tie_meet (tie_N23_z y y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the turn on the row `xzy`: `T.xzy ~ yxz.T` -/
theorem turn_T_xzy (P W : Word) :
    R (tri x x (tri x y (tri y y (tri x z (tri y P W)))))
      (tri y x (tri z x (tri x x (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y z (tri y P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y x z) (tri y P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl (tri y P W))))) (tie_push tie_refl tie_cong (tie_N23_y x z (tri y y z) (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z (tri y P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri y P W)))))) (tie_back tie_refl tie_meet (tie_F_yxxx (tri x y (tri y y (tri y P W))))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the turn on the row `yxz`: `T.yxz ~ zyx.T` -/
theorem turn_T_yxz (P W : Word) :
    R (tri x x (tri x y (tri y y (tri y x (tri z P W)))))
      (tri z y (tri x x (tri x x (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y x (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri z P W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x y (tri y y (tri z P W)))))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri x z y) (tri y y (tri z P W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl (tri y y (tri z P W))))) (tie_N23_x z y (tri x x y) (tri y y (tri z P W)))) (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the turn on the row `yzx`: `T.yzx ~ zxy.T` -/
theorem turn_T_yzx (P W : Word) :
    R (tri x x (tri x y (tri y y (tri y z (tri x P W)))))
      (tri z x (tri y x (tri x x (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri x P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y x P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x z (tri y y P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W))))) (tie_back tie_refl tie_meet (tie_F_zxxx (tri x z (tri y y (tri y P W))))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y (tri y P W)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the turn on the row `zxy`: `T.zxy ~ xyz.T` -/
theorem turn_T_zxy (P W : Word) :
    R (tri x x (tri x y (tri y y (tri z x (tri y P W)))))
      (tri x y (tri z x (tri x x (tri y y (tri y P W))))) :=
  tie_meet (tie_N23_x x x y (tri y y (tri z x (tri y P W)))) (tie_meet (tie_N12_x x x y (tri y y (tri z x (tri y P W)))) (tie_meet (tie_cong (tie_refl (tri x x x)) (tie_refl y) (tie_N23_z y y x (tri y P W))) (tie_meet (tie_N23_y (tri x x x) y (tri y z x) (tri y P W)) (tie_meet (tie_meet (tie_N23_y (tri x x x) x (tri y y x) (tri y P W)) (tie_cong (tie_refl (tri x x x)) (tie_F_xyyy x) (tie_refl (tri y P W)))) (tie_meet (tie_cong (tie_refl (tri x x x)) (tie_refl x) (tie_meet (tie_meet (tie_F_zyyy (tri y P W)) (tie_refl (tri z y (tri y y (tri y P W))))) (tie_meet (tie_N23_y y y x (tri y P W)) (tie_refl (tri y (tri y y x) (tri y P W)))))) (tie_meet (tie_meet (tie_N12_x x x (tri x z y) (tri y y (tri y P W))) (tie_N23_z (tri x x x) x y (tri y y (tri y P W)))) (tie_meet (tie_meet (tie_N23_x x y (tri x x y) (tri y y (tri y P W))) (tie_cong (tie_refl x) (tie_F_yxxx y) (tie_refl (tri y y (tri y P W))))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x y (tri y y (tri y P W))) (tie_refl (tri x (tri x x y) (tri y y (tri y P W))))) (tie_meet (tie_F_zxxx (tri y y (tri y P W))) (tie_refl (tri z x (tri x x (tri y y (tri y P W)))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the turn on the row `zyx`: `T.zyx ~ xzy.T` -/
theorem turn_T_zyx (P W : Word) :
    R (tri x x (tri x y (tri y y (tri z y (tri x P W)))))
      (tri x z (tri y x (tri x x (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y y (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z y) (tri x P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy y)) (tie_refl (tri x P W))))) (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y y) (tri x P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y (tri x P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y (tri y x P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y z (tri y y P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_N23_y y y P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x z (tri y y (tri y P W)))))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x y z) (tri y y (tri y P W))))) (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl (tri y y (tri y P W))))) (tie_N23_x x z (tri x x z) (tri y y (tri y P W)))) (tie_push tie_refl tie_cong (tie_N23_x x x z (tri y y (tri y P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y (tri y P W)))))

/-! ## The mirror turn `T' = yyy.xxx` on every row of three letters -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `xxy`: `T'.xxy ~ zzx.T'` -/
theorem turn_T'_xxy (P W : Word) :
    R (tri y y (tri y x (tri x x (tri x x (tri y P W)))))
      (tri z z (tri x y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x x (tri y P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x (tri x x (tri y P W)))))) (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x x) (tri x x (tri y P W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl (tri x x (tri y P W))))) (tie_N23_y z z (tri y y x) (tri x x (tri y P W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x (tri y P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy in
/-- the mirror turn on the row `yyz`: `T'.yyz ~ xxy.T'` -/
theorem turn_T'_yyz (P W : Word) :
    R (tri y y (tri y x (tri x x (tri y y (tri z P W)))))
      (tri x x (tri y y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y) (tri z P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri z P W))))) (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x y) (tri z P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri z P W))))) (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x y (tri z P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri z P W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y x (tri x x (tri z P W)))))) (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z x) (tri x x (tri z P W))))) (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy x)) (tie_refl (tri x x (tri z P W))))) (tie_N23_y x x (tri y y x) (tri x x (tri z P W))))
    (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- the mirror turn on the row `zzx`: `T'.zzx ~ yyz.T'` -/
theorem turn_T'_zzx (P W : Word) :
    R (tri y y (tri y x (tri x x (tri z z (tri x P W)))))
      (tri y y (tri z y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri x P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri x P W))))) (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x z) (tri x P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri x P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri x P W))))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `xyx`: `T'.xyx ~ zxz.T'` -/
theorem turn_T'_xyx (P W : Word) :
    R (tri y y (tri y x (tri x x (tri x y (tri x P W)))))
      (tri z x (tri z y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x y (tri x P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri x P W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y x (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_y z y (tri y z x) (tri x x (tri x P W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_xyyy x)) (tie_refl (tri x x (tri x P W))))) (tie_N23_y z x (tri y y x) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x (tri x P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_F_xyyy in
/-- the mirror turn on the row `yzy`: `T'.yzy ~ xyx.T'` -/
theorem turn_T'_yzy (P W : Word) :
    R (tri y y (tri y x (tri x x (tri y z (tri y P W)))))
      (tri x y (tri x y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x z (tri y P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y z) (tri y P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl (tri y P W))))) (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x z) (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri y P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_push tie_refl tie_cong (tie_N23_x x x P W))))) (tie_back tie_refl tie_meet (tie_F_xyyy (tri y z (tri x x (tri x P W))))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- the mirror turn on the row `zxz`: `T'.zxz ~ yzy.T'` -/
theorem turn_T'_zxz (P W : Word) :
    R (tri y y (tri y x (tri x x (tri z x (tri z P W)))))
      (tri y z (tri y y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri z P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri z P W))))) (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri z P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x y (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W)))))
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y y (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y x y) (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy y)) (tie_refl (tri x x (tri x P W))))) (tie_N23_y y z (tri y y y) (tri x x (tri x P W))))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri x x (tri x P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `xyy`: `T'.xyy ~ zxx.T'` -/
theorem turn_T'_xyy (P W : Word) :
    R (tri y y (tri y x (tri x x (tri x y (tri y P W)))))
      (tri z x (tri x y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x y (tri y P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y P W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y x (tri x x (tri y P W)))))) (tie_back tie_refl tie_meet (tie_N23_y z y (tri y z x) (tri x x (tri y P W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_xyyy x)) (tie_refl (tri x x (tri y P W))))) (tie_N23_y z x (tri y y x) (tri x x (tri y P W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x (tri y P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_N23_x x x P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy in
/-- the mirror turn on the row `yzz`: `T'.yzz ~ xyy.T'` -/
theorem turn_T'_yzz (P W : Word) :
    R (tri y y (tri y x (tri x x (tri y z (tri z P W)))))
      (tri x y (tri y y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x z (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y z) (tri z P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl (tri z P W))))) (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x z) (tri z P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z P W))))) (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x z (tri z P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- the mirror turn on the row `zxx`: `T'.zxx ~ yzz.T'` -/
theorem turn_T'_zxx (P W : Word) :
    R (tri y y (tri y x (tri x x (tri z x (tri x P W)))))
      (tri y z (tri z y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x P W))))) (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y x x) (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl (tri x x (tri x P W))))) (tie_N23_y y z (tri y y x) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x (tri x P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `yyx`: `T'.yyx ~ xxz.T'` -/
theorem turn_T'_yyx (P W : Word) :
    R (tri y y (tri y x (tri x x (tri y y (tri x P W)))))
      (tri x x (tri z y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y) (tri x P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri x P W))))) (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x y) (tri x P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri x P W))))) (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x y (tri x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri x P W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y x (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z x) (tri x x (tri x P W))))) (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy x)) (tie_refl (tri x x (tri x P W))))) (tie_N23_y x x (tri y y x) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x (tri x P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy in
/-- the mirror turn on the row `zzy`: `T'.zzy ~ yyx.T'` -/
theorem turn_T'_zzy (P W : Word) :
    R (tri y y (tri y x (tri x x (tri z z (tri y P W)))))
      (tri y y (tri x y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri y P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri y P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri y P W))))) (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x z) (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri y P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_N23_x x x P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- the mirror turn on the row `xxz`: `T'.xxz ~ zzy.T'` -/
theorem turn_T'_xxz (P W : Word) :
    R (tri y y (tri y x (tri x x (tri x x (tri z P W)))))
      (tri z z (tri y y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x x (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x (tri x x (tri z P W)))))) (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x x) (tri x x (tri z P W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl (tri x x (tri z P W))))) (tie_N23_y z z (tri y y x) (tri x x (tri z P W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `yxy`: `T'.yxy ~ xzx.T'` -/
theorem turn_T'_yxy (P W : Word) :
    R (tri y y (tri y x (tri x x (tri y x (tri y P W)))))
      (tri x z (tri x y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x x (tri y P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y x) (tri y P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl (tri y P W))))) (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x x) (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri y P W))))) (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x x (tri y P W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x (tri x x (tri y P W)))))) (tie_back tie_refl tie_meet (tie_N23_y x y (tri y x x) (tri x x (tri y P W))))) (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl (tri x x (tri y P W))))) (tie_N23_y x z (tri y y x) (tri x x (tri y P W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x (tri y P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy in
/-- the mirror turn on the row `zyz`: `T'.zyz ~ yxy.T'` -/
theorem turn_T'_zyz (P W : Word) :
    R (tri y y (tri y x (tri x x (tri z y (tri z P W)))))
      (tri y x (tri y y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x y (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z y) (tri z P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl (tri z P W))))) (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x y) (tri z P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri z P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_N23_x z y (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y y (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y z y) (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_xyyy y)) (tie_refl (tri x x (tri x P W))))) (tie_N23_y y x (tri y y y) (tri x x (tri x P W))))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri x x (tri x P W))))

include tie_refl tie_meet tie_cong tie_F_yxxx tie_F_zyyy in
/-- the mirror turn on the row `xzx`: `T'.xzx ~ zyz.T'` -/
theorem turn_T'_xzx (P W : Word) :
    R (tri y y (tri y x (tri x x (tri x z (tri x P W)))))
      (tri z y (tri z y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri x P W))))) (tie_back tie_refl tie_meet (tie_F_zyyy (tri y x (tri x x (tri x P W))))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `yxx`: `T'.yxx ~ xzz.T'` -/
theorem turn_T'_yxx (P W : Word) :
    R (tri y y (tri y x (tri x x (tri y x (tri x P W)))))
      (tri x z (tri z y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y x) (tri x P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl (tri x P W))))) (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x x) (tri x P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x P W))))) (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x x (tri x P W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_y x y (tri y x x) (tri x x (tri x P W))))) (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl (tri x x (tri x P W))))) (tie_N23_y x z (tri y y x) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x (tri x P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy in
/-- the mirror turn on the row `zyy`: `T'.zyy ~ yxx.T'` -/
theorem turn_T'_zyy (P W : Word) :
    R (tri y y (tri y x (tri x x (tri z y (tri y P W)))))
      (tri y x (tri x y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x y (tri y P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z y) (tri y P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl (tri y P W))))) (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x y) (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong
  (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri x x (tri x P W))))) (tie_N23_y y x (tri y y z) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_y y y z (tri x x (tri x P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- the mirror turn on the row `xzz`: `T'.xzz ~ zyy.T'` -/
theorem turn_T'_xzz (P W : Word) :
    R (tri y y (tri y x (tri x x (tri x z (tri z P W)))))
      (tri z y (tri y y (tri y y (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri x z (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- the mirror turn on the row `xxx`: `turn_T_yyy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_xxx (P W : Word) :
    R (tri y y (tri y x (tri x x (tri x x (tri x P W)))))
      (tri z z (tri z y (tri y y (tri x x (tri x P W))))) :=
  turn_T_yyy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- the mirror turn on the row `yyy`: `turn_T_xxx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_yyy (P W : Word) :
    R (tri y y (tri y x (tri x x (tri y y (tri y P W)))))
      (tri x x (tri x y (tri y y (tri x x (tri x P W))))) :=
  turn_T_xxx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_yxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- the mirror turn on the row `zzz`: `turn_T_zzz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_zzz (P W : Word) :
    R (tri y y (tri y x (tri x x (tri z z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri x x (tri x P W))))) :=
  turn_T_zzz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `xyz`: `turn_T_yxz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_xyz (P W : Word) :
    R (tri y y (tri y x (tri x x (tri x y (tri z P W)))))
      (tri z x (tri y y (tri y y (tri x x (tri x P W))))) :=
  turn_T_yxz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_F_zxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `xzy`: `turn_T_yzx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_xzy (P W : Word) :
    R (tri y y (tri y x (tri x x (tri x z (tri y P W)))))
      (tri z y (tri x y (tri y y (tri x x (tri x P W))))) :=
  turn_T_yzx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_F_zxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `yxz`: `turn_T_xyz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_yxz (P W : Word) :
    R (tri y y (tri y x (tri x x (tri y x (tri z P W)))))
      (tri x z (tri y y (tri y y (tri x x (tri x P W))))) :=
  turn_T_xyz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_F_zxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `yzx`: `turn_T_xzy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_yzx (P W : Word) :
    R (tri y y (tri y x (tri x x (tri y z (tri x P W)))))
      (tri x y (tri z y (tri y y (tri x x (tri x P W))))) :=
  turn_T_xzy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_F_zxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `zxy`: `turn_T_zyx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_zxy (P W : Word) :
    R (tri y y (tri y x (tri x x (tri z x (tri y P W)))))
      (tri y z (tri x y (tri y y (tri x x (tri x P W))))) :=
  turn_T_zyx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_F_zxxx P W

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the mirror turn on the row `zyx`: `turn_T_zxy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_zyx (P W : Word) :
    R (tri y y (tri y x (tri x x (tri z y (tri x P W)))))
      (tri y x (tri z y (tri y y (tri x x (tri x P W))))) :=
  turn_T_zxy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_F_zxxx P W

end

end Tristar3

#print axioms Tristar3.turn_T_xxx
#print axioms Tristar3.turn_T_yyy
#print axioms Tristar3.turn_T_zzz
#print axioms Tristar3.turn_T_xyz
#print axioms Tristar3.turn_T_xzy
#print axioms Tristar3.turn_T_yxz
#print axioms Tristar3.turn_T_yzx
#print axioms Tristar3.turn_T_zxy
#print axioms Tristar3.turn_T_zyx
#print axioms Tristar3.turn_T'_xxy
#print axioms Tristar3.turn_T'_yyz
#print axioms Tristar3.turn_T'_zzx
#print axioms Tristar3.turn_T'_xyx
#print axioms Tristar3.turn_T'_yzy
#print axioms Tristar3.turn_T'_zxz
#print axioms Tristar3.turn_T'_xyy
#print axioms Tristar3.turn_T'_yzz
#print axioms Tristar3.turn_T'_zxx
#print axioms Tristar3.turn_T'_yyx
#print axioms Tristar3.turn_T'_zzy
#print axioms Tristar3.turn_T'_xxz
#print axioms Tristar3.turn_T'_yxy
#print axioms Tristar3.turn_T'_zyz
#print axioms Tristar3.turn_T'_xzx
#print axioms Tristar3.turn_T'_yxx
#print axioms Tristar3.turn_T'_zyy
#print axioms Tristar3.turn_T'_xzz
#print axioms Tristar3.turn_T'_xxx
#print axioms Tristar3.turn_T'_yyy
#print axioms Tristar3.turn_T'_zzz
#print axioms Tristar3.turn_T'_xyz
#print axioms Tristar3.turn_T'_xzy
#print axioms Tristar3.turn_T'_yxz
#print axioms Tristar3.turn_T'_yzx
#print axioms Tristar3.turn_T'_zxy
#print axioms Tristar3.turn_T'_zyx
