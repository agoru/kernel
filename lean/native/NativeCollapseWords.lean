module

prelude
public import NativeCollapse

/-!
# Two letters tied from the tie of two words of three letters, continued

The pairs as in `NativeCollapse` at the words `yzy`, `yzz`, `zzx`, `zxz` and `zxx`, and `xyz ~ xxx`.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

section words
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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxy` ties `x` and `y`: `collapse_xyx_xzx` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_yzy_yxy (h : R (tri y z y) (tri y x y)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_xyx_xzx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_z tie_N23_x tie_F_yxxx tie_pbF_y tie_pbB_y tie_pbB_x (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxx` ties `x` and `y`: `collapse_xyy_xzx` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_yzy_yxx (h : R (tri y z y) (tri y x x)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_xyy_xzx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_F_xzzz tie_pbF_y tie_pbF_x
    tie_pbF_z tie_pbB_y (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `yzy ~ zzy` ties `x` and `y` -/
theorem collapse_yzy_zzy (h : R (tri y z y) (tri z z y)) :
    R x
      y :=
  (tie_pbF_y (tie_pbF_y (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y y x))) (tie_N12_x y (tri y y y) x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y x
    x) (tie_N23_y y y x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_trans
    tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y y x))) (tie_N12_x z (tri y y y)
    x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y x x)
    (tie_trans tie_refl tie_meet (tie_N23_y y y x x) (tie_back tie_refl tie_meet (tie_F_zyyy x))))) (tie_back tie_refl
    tie_meet (tie_N12_y z z (tri y y x) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_N12_y y z (tri y y x) x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_zyyy x) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y y y x x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x))))) (tie_back tie_refl
    tie_meet (tie_N12_x y (tri y y y) x x)))))) (tie_back tie_refl tie_meet (tie_N12_y y y y x)))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_N23_y y y y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_yzzz tie_pbF_z tie_pbB_y in
/-- the cube law with the pair `yzy ~ zyy` ties `x` and `y` -/
theorem collapse_yzy_zyy (h : R (tri y z y) (tri z y y)) :
    R x
      y :=
  (tie_pbF_z (tie_pbF_z (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z z x))) (tie_N12_x z (tri z z z)
    y y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z x y)
    (tie_trans tie_refl tie_meet (tie_N23_z z z x y) (tie_back tie_refl tie_meet (tie_F_yzzz y))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z y (tri z z y) y)) (tie_N23_z (tri z y z) z y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_y (tie_trans
    tie_refl tie_meet (tie_N12_z z y y y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_back
    tie_refl tie_meet (tie_N12_y z z y y)))))) (tie_trans tie_refl tie_meet (tie_N12_y z z z (tri z y y)) (tie_back
    tie_refl tie_meet (tie_N23_z z (tri z y z) y y)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_y (tie_trans
    tie_refl tie_meet (tie_N12_z z y y y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_back
    tie_refl tie_meet (tie_N12_y z z y y)))))) (tie_trans tie_refl tie_meet (tie_N12_y z z z y) (tie_N23_y z z z y)))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z z z y y)) (tie_back tie_refl tie_meet (tie_N12_z z z y y)))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y z (tri z z z) y y)) (Nesting.at1 tie_refl tie_cong (tie_N23_z z z z
    y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzy ~ xxz` ties `x` and `y`: `collapse_yyz_xzx` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_yzy_xxz (h : R (tri y z y) (tri x x z)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_yyz_xzx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_pbF_y tie_pbF_x tie_pbB_y
    tie_pbB_x tie_pbB_z (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy
  tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ yyx` ties `x` and `y`: `collapse_xxy_xzz` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_yzz_yyx (h : R (tri y z z) (tri y y x)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_xxy_xzz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_F_xzzz tie_pbF_y tie_pbB_y
    tie_pbB_x tie_pbB_z (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzz ~ yxy` ties `x` and `y` -/
theorem collapse_yzz_yxy (h : R (tri y z z) (tri y x y)) :
    R x
      y :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x y y x x))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y x x) x))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_zyyy x)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y y x))) (tie_N12_x z (tri y y y) x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y x
    x) (tie_N23_y y y x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet (tie_N12_y z y y
    x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z (tri z y y) x x)) (Nesting.at1
    tie_refl tie_cong (tie_N23_y z z y y)))))))) (tie_back tie_refl tie_meet (tie_N12_z y z (tri y y y) x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong h) (tie_N12_y y x (tri y
    y y) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_xyyy y)) (tie_N23_y y y (tri y z y)
    x))))) (tie_N23_z y y y x))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri z y x) x y
    y) (tie_trans tie_refl tie_meet (tie_N12_x z y (tri x x y) y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_F_yxxx y) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z y)) (tie_back
    tie_refl tie_meet (tie_N12_x x x z y))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z
    (tri x x x) y y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_x z x x z) (tie_F_zxxx z)) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y y z))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_N23_z y y z
    z))))) (tie_back tie_refl tie_meet (tie_N23_z x x z z))))) (tie_N12_z x (tri x z z) y y)))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri x z z) z x x) (tie_N12_z x z (tri z y x)
    x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_F_xzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z z x)) (tie_back
    tie_refl tie_meet (tie_N12_z x z z x))))) (tie_back tie_refl tie_meet (tie_N12_z x (tri x z z) x x))))) (tie_back
    tie_refl tie_meet (tie_N12_z x x z z)))) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x x z) z y) (Nesting.at3
    tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z y))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_N23_x y y y y))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x x z) y y)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x x (tri x x z) y y)) (Nesting.at1 tie_refl tie_cong (tie_N23_x x x z x)))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y
    x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyz` ties `x` and `y` -/
theorem collapse_yzz_zyz (h : R (tri y z z) (tri z y z)) :
    R x
      y :=
  (tie_pbB_z (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_z x z z z) (tie_N23_z x z z z)) (tie_trans tie_refl tie_meet (tie_F_xzzz z) (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet h)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y z z z z)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z y z z)) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet h)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz
  tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyy` ties `x` and `y` -/
theorem collapse_yzz_zyy (h : R (tri y z z) (tri z y y)) :
    R x
      y :=
  (tie_pbF_y (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x y y
    z z)) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y x z) z))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_zyyy z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y z)) (tie_back tie_refl
    tie_meet (tie_N12_y z y y z)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet h)) (tie_trans tie_refl tie_meet (tie_N12_z y z y z) (tie_N23_z y z y z))))) (tie_N23_z y y (tri z y z)
    z)))) (tie_N23_y z z z z)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong h) (tie_back tie_refl
    tie_meet (tie_F_xzzz y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_z x z z y))) (tie_trans tie_refl tie_meet (tie_N12_y x (tri z z z) x x)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z y x) (tie_N23_z z z y x))))) (tie_trans
    tie_refl tie_meet (tie_N23_z x z (tri z y x) x) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_pbF_y (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y (tri z y x) x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z y z y x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z y z y x)) (Nesting.at1 tie_refl tie_cong h))) (tie_trans tie_refl tie_meet (tie_N12_y z y y x)
    (tie_trans tie_refl tie_meet (tie_N23_y z y y x) (tie_F_zyyy x))))) (tie_N23_y y y (tri y x x) x))))) (tie_back
    tie_refl tie_meet (tie_N23_y x z (tri y x x) x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y z y x x)) (tie_back tie_refl tie_meet (tie_N12_y z y x x))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_trans tie_refl tie_meet (tie_N12_z y z x x)
    (tie_N23_z y z x x))))) (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z x x) x) (Nesting.at3 tie_refl tie_cong
    (tie_pbF_z (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z (tri z x x) x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y
    z z x)) (tie_back tie_refl tie_meet (tie_N12_z y z z x)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong h) (tie_trans tie_refl tie_meet (tie_N12_y z y z x) (tie_N23_y z y z x))))) (tie_N23_y z z (tri y z x)
    x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y (tri
    y z x) x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y
    z x)) (tie_back tie_refl tie_meet (tie_N12_y y y z x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z x (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x y y z))))))) (tie_F_xyyy z)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z z)) (tie_back tie_refl tie_meet (tie_N12_y y y z
    z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yzz ~ xxz` ties `x` and `y` -/
theorem collapse_yzz_xxz (h : R (tri y z z) (tri x x z)) :
    R x
      y :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri x x x) x z z) (tie_N12_x x x
    (tri x x z) z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y x x z z)) (tie_back tie_refl tie_meet (tie_N12_y x x z z))))) (tie_back tie_refl tie_meet
    (tie_N12_z x (tri x x y) z z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x y z) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_zxxx z)) (tie_back tie_refl tie_meet (tie_N23_x z x x z))))) (tie_N12_z z (tri x x x) z z)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x x x z z) (tie_N23_x x x z z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x z)) (tie_back tie_refl tie_meet
    (tie_N12_x y x x z)))))) (tie_back tie_refl tie_meet (tie_N12_x z (tri y x x) z z)))))) (tie_back tie_refl
    tie_meet (tie_N12_x z y x x)))) (tie_pbF_z (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz
    x)) (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z x))) (tie_back tie_refl tie_meet
    (tie_N23_z x (tri x x z) z x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x z)
    z x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N23_x x x z z) (tie_back tie_refl tie_meet (tie_F_yxxx z))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_back tie_refl tie_meet (tie_N23_y y x z z)))))
    (tie_N12_z y (tri x y z) z x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_z (tri x y z) z x x) (tie_N12_z x y (tri z z x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_F_yzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z z z x x)) (tie_back tie_refl tie_meet (tie_N12_z z z x x))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x x (tri z z z) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_z x z z x))))))
    (tie_F_xzzz x))) (tie_back tie_refl tie_meet (tie_N12_z y z (tri z y x) x))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_N12_z x x (tri z y x) x) (tie_N23_z x x (tri z
    y x) x)))))) (tie_N23_y z z x x))))))

include tie_refl tie_meet tie_pbB_z in
/-- the cube law with the pair `yzz ~ xzz` ties `x` and `y` -/
theorem collapse_yzz_xzz (h : R (tri y z z) (tri x z z)) :
    R x
      y :=
  (tie_pbB_z (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xzzz
  tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ yxy` ties `x` and `y`: `collapse_xyx_zzy` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_zzx_yxy (h : R (tri z z x) (tri y x y)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_xyx_zzy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_zxxx tie_F_yzzz tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_y
    tie_pbB_z (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy
  tie_F_yzzz tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxx` ties `x` and `y` -/
theorem collapse_zzx_yxx (h : R (tri z z x) (tri y x x)) :
    R x
      y :=
  (tie_pbF_z (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri z z x) x x x) (tie_N12_x z z (tri x x x) x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_zxxx x) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y x)) (tie_back tie_refl tie_meet (tie_N12_x x x y x)))))
    (tie_back tie_refl tie_meet (tie_N12_y z (tri x x x) x x))))) (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z
    z z (tri x x x) y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x z z x x)) (tie_back tie_refl tie_meet (tie_N12_x z z x x))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x z (tri z z x) x y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_yzzz x)) (tie_back tie_refl tie_meet (tie_N23_z y z z x))))) (tie_N12_x y (tri z z z) x y)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_back
    tie_refl tie_meet (tie_F_yzzz x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_z y z z x))) (tie_N12_x y (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z y z z x)) (tie_back tie_refl tie_meet (tie_N12_z y z z x)))))) (tie_back tie_refl
    tie_meet (tie_N12_z y (tri y z z) x x))))) (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_N12_z y z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_back tie_refl tie_meet
    (tie_N12_x y y x x))))))) (tie_trans tie_refl tie_meet (tie_N23_y y y x z) (tie_back tie_refl tie_meet (tie_F_zyyy
    z)))))) (tie_back tie_refl tie_meet (tie_N12_y y z (tri y y z) y))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y z x x)
    (tie_trans tie_refl tie_meet (tie_N23_y y z x x) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h))))
    (tie_trans tie_refl tie_meet (tie_F_yzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z
    z x x)) (tie_back tie_refl tie_meet (tie_N12_z z z x x))))))) (tie_trans tie_refl tie_meet (tie_N12_z z z (tri y y
    z) y) (tie_N23_z z z (tri y y z) y)))))) (tie_N23_y z y z y))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y z x x) (tie_trans
    tie_refl tie_meet (tie_N23_y y z x x) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)))) (tie_trans
    tie_refl tie_meet (tie_F_yzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_back tie_refl tie_meet (tie_N12_z z z x x))))))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z y z
    z))) (tie_N12_z z (tri y z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y z z x) (tie_trans tie_refl tie_meet (tie_N23_z y z z
    x) (tie_F_yzzz x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_back tie_refl tie_meet (tie_N12_x z y x x)))))) (tie_back
    tie_refl tie_meet (tie_N12_x z (tri z y x) x x))))) (tie_back tie_refl tie_meet (tie_N12_y z z x x)))))))

include tie_pbF_z in
/-- the cube law with the pair `zzx ~ zzy` ties `x` and `y` -/
theorem collapse_zzx_zzy (h : R (tri z z x) (tri z z y)) :
    R x
      y :=
  (tie_pbF_z h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zzx ~ zyy` ties `x` and `y` -/
theorem collapse_zzx_zyy (h : R (tri z z x) (tri z y y)) :
    R x
      y :=
  (tie_pbF_z (tie_trans tie_refl tie_meet h (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y z y y y) (tie_N23_y z y y y)) (tie_trans tie_refl tie_meet (tie_F_zyyy y) (tie_pbF_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_y y y x y))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y x) y))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy x) (tie_pbF_z
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z x))) (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y z)
    x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_zyyy z)) (tie_back tie_refl tie_meet
    (tie_N12_y z y (tri y x z) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet h)) (tie_N12_x z z (tri y x z) x)) (tie_trans tie_refl tie_meet (tie_N23_x z
    z (tri y x z) x) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x x y z x)))))))) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_F_zxxx x)) (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x z (tri
    z z x) x x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_N12_y z y x x) (tie_N23_y z y x x))))
    (tie_N23_y z z (tri y x x) x)))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y
    (tri y x x) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x y x x x) (tie_N23_x y x x x)) (tie_trans tie_refl tie_meet (tie_F_yxxx x) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x z x)) (tie_back tie_refl tie_meet (tie_N12_x x x z x))))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_x y x x z) (tie_F_yxxx z)))))))))) (tie_trans tie_refl tie_meet (tie_N12_z x
    z z x) (tie_N23_z x z z x))))) (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) y) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_back tie_refl tie_meet (tie_N12_y z z
    y y)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz
  tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ xxz` ties `x` and `y` -/
theorem collapse_zzx_xxz (h : R (tri z z x) (tri x x z)) :
    R x
      y :=
  (tie_pbF_x (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x x x y y) (tie_trans tie_refl tie_meet (tie_N23_x x x y y) (tie_back tie_refl tie_meet (tie_F_zxxx y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x x y))
    (tie_back tie_refl tie_meet (tie_N12_x z x x y))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x z z) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_N23_z z z x z))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z y z z z)) (tie_back tie_refl tie_meet (tie_N12_z y z z z))))))) (tie_N12_z y z x y)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x y x z y)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x x) (tie_trans tie_refl tie_meet (tie_N23_x y x x x)
    (tie_F_yxxx x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_back tie_refl tie_meet (tie_N12_z x z
    x x))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z z y) (tie_N23_z x z z y))
    (tie_trans tie_refl tie_meet (tie_F_xzzz y) (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z y y))) (tie_back tie_refl tie_meet (tie_N23_z x (tri x z z) y
    y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z x z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h)
    (tie_N23_x x x z x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))))
    (tie_N12_x y x z y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_N12_z y z x y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y z
    z z) (tie_trans tie_refl tie_meet (tie_N23_z y z z z) (tie_F_yzzz z))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z z z x z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_back
    tie_refl tie_meet (tie_N12_x z x z z))))))) (tie_N12_x z x x y)) (tie_trans tie_refl tie_meet (tie_N23_x z x x y)
    (tie_F_zxxx y))))) (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y y) y) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N12_y x x y y)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zxxx tie_pbF_x tie_pbB_y in
/-- the cube law with the pair `zzx ~ xzx` ties `x` and `y`: `collapse_yzy_zzy` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_zzx_xzx (h : R (tri z z x) (tri x z x)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_yzy_zzy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N23_x tie_F_zxxx tie_pbF_x tie_pbB_y (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy
  tie_F_zyyy tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxz ~ yyx` ties `x` and `y`: `collapse_xxy_zyz` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_zxz_yyx (h : R (tri z x z) (tri y y x)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_xxy_zyz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_pbF_y tie_pbF_z tie_pbB_y
    tie_pbB_x (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- the cube law with the pair `zxz ~ zyz` ties `x` and `y` -/
theorem collapse_zxz_zyz (h : R (tri z x z) (tri z y z)) :
    R x
      y :=
  (tie_pbB_z (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z z z) (tie_trans
    tie_refl tie_meet (tie_N23_z x z z z) (tie_F_xzzz z))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_back tie_refl tie_meet (tie_F_yzzz z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z z z)) (tie_back tie_refl tie_meet
    (tie_N12_z y z z z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy
  tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zxz ~ zyy` ties `x` and `y` -/
theorem collapse_zxz_zyy (h : R (tri z x z) (tri z y y)) :
    R x
      y :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_N12_x x x z z) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri x x z) z x x)
    (tie_N12_z x x (tri z z x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_F_xzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y x)) (tie_back
    tie_refl tie_meet (tie_N12_z z z y x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x
    (tri z z z) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_z x z z y)))))) (tie_trans tie_refl tie_meet (tie_F_xzzz
    y) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_F_yzzz z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z z z))
    (tie_back tie_refl tie_meet (tie_N12_z y z z z))))))) (tie_back tie_refl tie_meet (tie_N12_z x y z z)))))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x y y y) (tie_trans tie_refl
    tie_meet (tie_N23_z x y y y) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x y x z)) (Nesting.at2 tie_refl
    tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_xyyy x)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y y x))) (tie_N12_x x (tri y y y) x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y x
    x) (tie_N23_y y y x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet (tie_N12_y z y y
    x)))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri z y y) x x)))))) (tie_trans tie_refl tie_meet (tie_pbF_z
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z (tri z y y) y)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z z x y y)) (tie_back tie_refl tie_meet (tie_N12_z z x y y))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_N12_y z y y y) (tie_N23_y z y y
    y))))) (tie_N23_y z z (tri y y y) y)))) (tie_N23_y y y y y)))))) (tie_trans tie_refl tie_meet (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_z x (tri y y y) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y z x) (tie_N23_y y y z x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y x y y x)) (tie_back tie_refl tie_meet (tie_N12_y x y y x)))))) (tie_back tie_refl
    tie_meet (tie_N12_y x (tri x y y) x x))))) (tie_back tie_refl tie_meet (tie_N12_y x x y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ xxz` ties `x` and `y` -/
theorem collapse_zxz_xxz (h : R (tri z x z) (tri x x z)) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x x x x)) (tie_back tie_refl tie_meet (tie_N12_x x x x x))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_pbB_z (tie_trans tie_refl tie_meet (tie_N12_x x x z z) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_back tie_refl tie_meet (tie_N12_x x z z
    z)))))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri x z x) x x x)
    (tie_N12_x x z (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_F_zxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y x)) (tie_back
    tie_refl tie_meet (tie_N12_x x x y x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x
    (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x x x x y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_pbF_z tie_pbB_z in
/-- the cube law with the pair `zxz ~ xzz` ties `x` and `y` -/
theorem collapse_zxz_xzz (h : R (tri z x z) (tri x z z)) :
    R x
      y :=
  (tie_pbF_z (tie_pbF_z (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z z x))) (tie_N12_x z (tri z z z) z z)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_z z z x z) (tie_trans tie_refl tie_meet (tie_N23_z z z x z) (Nesting.at3 tie_refl
    tie_cong h))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z z z)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_back tie_refl tie_meet (tie_N12_z z x z z))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_N12_z x
    z z z) (tie_N23_z x z z z))) (tie_trans tie_refl tie_meet (tie_F_xzzz z) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z z z y z)) (tie_back tie_refl tie_meet (tie_N12_z z z y z))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y z (tri z z z) z z)) (Nesting.at1 tie_refl tie_cong (tie_N23_z z z
    z y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz
  tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` ties `x` and `y` -/
theorem collapse_zxx_yyx (h : R (tri z x x) (tri y y x)) :
    R x
      y :=
  (tie_pbF_y (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet h) (tie_pbF_z (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_z z z x x))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z x) x))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_xzzz x) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z z z y x)) (tie_back tie_refl tie_meet (tie_N12_z z z y x))))) (tie_back tie_refl
    tie_meet (tie_N12_y x (tri z z z) x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z z y) (tie_trans tie_refl tie_meet (tie_F_xzzz y)
    (tie_back tie_refl tie_meet (tie_N23_z z z y y))))) (tie_N12_y z (tri z z y) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y z z y x)
    (tie_N23_y z z y x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_F_yzzz x))))) (tie_back tie_refl tie_meet (tie_N12_z z y (tri z z x) x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z (tri z y z) z x
    x) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z
    z y x x) (tie_trans tie_refl tie_meet (tie_N23_z z y x x) (Nesting.at3 tie_refl tie_cong h))) (tie_trans tie_refl
    tie_meet (tie_F_zyyy x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x)) (tie_back
    tie_refl tie_meet (tie_N12_y y y x x)))))))) (tie_trans tie_refl tie_meet (tie_N12_y y y z (tri z x x)) (tie_back
    tie_refl tie_meet (tie_N23_z y (tri y y z) x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z y (tri y y z) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_y y y z z) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_back
    tie_refl tie_meet (tie_N23_y x y y z)))))) (tie_trans tie_refl tie_meet (tie_N12_z x (tri y y y) x x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y z x) (tie_trans
    tie_refl tie_meet (tie_N23_y y y z x) (tie_back tie_refl tie_meet (tie_F_xyyy x))))) (tie_N23_y x x (tri y y x)
    x))))))) (tie_N23_y y y x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_y z y y x))) (tie_N12_x z (tri y y y) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet (tie_N12_y z y y x)))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y z (tri z y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z z
    y y)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ yxx` ties `x` and `y`: `collapse_xyy_zyy` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_zxx_yxx (h : R (tri z x x) (tri y x x)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_xyy_zyy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N23_y tie_F_zyyy tie_pbF_y tie_pbB_y tie_pbB_x (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ zzy` ties `x` and `y`: `collapse_zzx_zyy` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_zxx_zzy (h : R (tri z x x) (tri z z y)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_zzx_zyy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_F_zxxx tie_pbF_y tie_pbF_z
    tie_pbB_y tie_pbB_x (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zxx ~ zyz` ties `x` and `y`: `collapse_zxz_zyy` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_zxx_zyz (h : R (tri z x x) (tri z y z)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_zxz_zyy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_F_xzzz tie_pbF_y tie_pbF_x
    tie_pbF_z tie_pbB_y tie_pbB_x tie_pbB_z (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_pbB_x
  tie_pbB_y in
/-- the cube law with the pair `zxx ~ xzx` ties `x` and `y` -/
theorem collapse_zxx_xzx (h : R (tri z x x) (tri x z x)) :
    R x
      y :=
  (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y y) (tie_trans
    tie_refl tie_meet (tie_N23_y x y y y) (tie_F_xyyy y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y z y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y z y)) (Nesting.at2
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet h (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_x x z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_N23_z x
    x x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong h) (tie_back
    tie_refl tie_meet (tie_F_yxxx x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x x))
    (tie_back tie_refl tie_meet (tie_N12_x y x x x))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz
  tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxx ~ xzz` ties `x` and `y` -/
theorem collapse_zxx_xzz (h : R (tri z x x) (tri x z z)) :
    R x
      y :=
  (tie_pbF_x (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z z) (tie_trans
    tie_refl tie_meet (tie_N23_x x x z z) (tie_back tie_refl tie_meet (tie_F_yxxx z)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x x z))) (tie_trans
    tie_refl tie_meet (tie_N12_z y (tri x x x) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_x x x z x) (tie_N23_x x x z x))))) (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_pbF_z (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x z z (tri x z x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x z x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x z x)) (Nesting.at1 tie_refl tie_cong h))) (tie_trans
    tie_refl tie_meet (tie_N12_z x z z x) (tie_trans tie_refl tie_meet (tie_N23_z x z z x) (tie_F_xzzz x)))))
    (tie_N23_z z z (tri z y x) x))))) (tie_back tie_refl tie_meet (tie_N23_z y x (tri z y x) x))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z y x)) (tie_back tie_refl tie_meet
    (tie_N12_z x z y x))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet h))
    (tie_trans tie_refl tie_meet (tie_N12_x z x y x) (tie_N23_x z x y x))))) (tie_trans tie_refl tie_meet (tie_N23_x y
    z (tri x y x) x) (Nesting.at3 tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x (tri x y x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x x x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x))))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_N12_z x z x x)
    (tie_N23_z x z x x))))) (tie_N23_z x x (tri z x x) x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x x) x)) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x)) (tie_back tie_refl tie_meet (tie_N12_z z z x
    x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y (tri z z z) x x)) (Nesting.at1
    tie_refl tie_cong (tie_N23_z y z z x))))))) (tie_F_yzzz x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong h) (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x x z (tri x z z))) (tie_back tie_refl tie_meet (tie_N23_x x (tri x z z) z z))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_N12_x z x x z)) (tie_trans tie_refl tie_meet (tie_N23_x z x
    x z) (tie_F_zxxx z)))) (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y z) z) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N12_y x x z z))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz
  tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the cube law with `xyz ~ xxx` ties `x` and `y` -/
theorem collapse_xyz_xxx (h : R (tri x y z) (tri x x x)) :
    R x
      y :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (tie_N23_x x x x x) (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet h)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_trans
    tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x x z))) (tie_N12_z z (tri x x x) x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z
    x) (tie_N23_x x x z x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x
    x)))))) (tie_back tie_refl tie_meet (tie_N12_x z (tri y x x) x x))))) (tie_back tie_refl tie_meet (tie_N12_x z y x
    x)))))) (tie_pbF_z (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz x)) (tie_trans tie_refl
    tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z x))) (tie_back tie_refl tie_meet (tie_N23_z x (tri x x z) z
    x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x z) z x)) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_back tie_refl tie_meet (tie_N23_x y x x z)))))
    (tie_N12_z y (tri x x x) z x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_trans
    tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri x y z) z x
    x) (tie_N12_z x y (tri z z x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_F_yzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x)) (tie_back
    tie_refl tie_meet (tie_N12_z z z x x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x
    (tri z z z) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_z x z z x)))))) (tie_F_xzzz x)))) (tie_back tie_refl
    tie_meet (tie_N12_z y z (tri z y x) x))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x z z)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong h) (tie_N23_x x x x z))))) (tie_trans tie_refl tie_meet (tie_N12_z x x (tri z y x)
    x) (tie_N23_z x x (tri z y x) x)))))) (tie_N23_y z z x x))))))

end words

end Tristar3
