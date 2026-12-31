module

prelude
public import NativeCollapseWords

/-!
# Two letters tied from the tie of two words with a letter behind

* `collapse_P_T_<w>`, `collapse_P_T'_<w>`, `collapse_T_T'_<w>`: from `x^6 w ~ xxxyyy w`, `x^6 w ~ yyyxxx w` and
  `xxxyyy w ~ yyyxxx w`, at each letter `w`.
* `collapse_<a>9_<b>9_<p><w>`: from `a^9 p w ~ b^9 p w`, at each two letters `p` and `w`. `nine_behind` leaves
  `xxx p w ~ yyy p w`.
* `collapse_P2_TT_<w>`, `collapse_P2_T'T'_<w>`, `collapse_TT_T'T'_<w>`: the same at words of twelve letters. The law and the
  squares give the two sides six letters or more in common, the pulls take those off, and a pair of seven letters or the
  tie of two cubes is left.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

section contexts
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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz
  tie_pbB_x in
/-- `xxxxxx x ~ xxxyyy x` ties `x` and `y` -/
theorem collapse_P_T_x (h : R (tri x x (tri x x (tri x x x))) (tri x x (tri x y (tri y y x)))) :
    R x
      y :=
  (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x (tri x x x) x x x) (tie_trans tie_refl tie_meet (tie_N12_x x x (tri x x x) x) (tie_N23_x x x
    (tri x x x) x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x x x x x)) (tie_trans
    tie_refl tie_meet h (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x x y (tri y y x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x x x y (tri y y x))) (tie_back tie_refl tie_meet (tie_N23_y (tri x x x) y y x))))) (tie_trans tie_refl
    tie_meet (tie_N12_x (tri x x x) (tri y y y) x x) (tie_N12_x x x (tri (tri y y y) x x) x))) (tie_trans tie_refl
    tie_meet (tie_N23_x x x (tri (tri y y y) x x) x) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x (tri y y y) x
    x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y y x) (tie_trans tie_refl tie_meet
    (tie_F_xyyy x) (tie_back tie_refl tie_meet (tie_N23_y y y z x)))))) (tie_trans tie_refl tie_meet (tie_N12_x y (tri
    y y z) x x) (tie_N23_x y (tri y y z) x x)))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri x x
    x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_xyyy z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x y (tri y z z) (tri x x x))) (tie_N23_z (tri
    x y y) y z (tri x x x)))) (tie_trans tie_refl tie_meet (tie_N12_y x y y (tri z z (tri x x x))) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x x))) (tie_N23_y x y y (tri z
    (tri z x x) x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_F_xyyy (tri z (tri z x x) x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x x) x)) (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z y y (tri z z x) x)) (tie_trans tie_refl tie_meet (tie_N23_z (tri y y z) z x x) (tie_N12_z y y
    z (tri z x x)))))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri z x x))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z y (tri y y (tri y z z)) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_back tie_refl tie_meet
    (tie_N23_y x y y z)))) (tie_N12_z x (tri y y y) z x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_y y y z z) (tie_trans tie_refl tie_meet (tie_N23_y y y z z) (tie_back
    tie_refl tie_meet (tie_F_xyyy z))))) (tie_N23_y x x (tri y y z) x)))) (tie_back tie_refl tie_meet (tie_N12_x y x
    (tri y (tri y y z) x) x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y z x) (tie_back tie_refl tie_meet (tie_F_xyyy x)))) (tie_trans
    tie_refl tie_meet (tie_N12_x y x (tri x y (tri y y x)) x) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet h)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y
    x (tri x x (tri x x x)) x)) (tie_back tie_refl tie_meet (tie_N12_x (tri y x x) x (tri x x x) x))) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x (tri
    y (tri x x x) x) x x x)))))))))))) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zyyy tie_pbF_x tie_pbB_x
  tie_pbB_y in
/-- `xxxxxx y ~ xxxyyy y` ties `x` and `y` -/
theorem collapse_P_T_y (h : R (tri x x (tri x x (tri x x y))) (tri x x (tri x y (tri y y y)))) :
    R x
      y :=
  (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x (tri x x x) x x x) (tie_N12_x x x (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_pbF_x (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x x x (tri x x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x x (tri x x
    x))) (tie_back tie_refl tie_meet (tie_N23_x (tri x x x) x x x))))) (tie_N12_x (tri x x x) (tri x x x) y y))
    (tie_trans tie_refl tie_meet (tie_N12_x x x (tri (tri x x x) x y) y) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x x x y) (tie_N23_x x x x
    y))) h)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x
    (tri x y (tri y y y)) y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x y y y)) (tie_back tie_refl tie_meet (tie_N12_y x y y y))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y (tri x x x) (tri x y y) y y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_x x x (tri x y y) y) (tie_N23_x x x (tri x y y) y))))))))) (tie_pbB_y (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x (tri x (tri x y y) y) y y)
    (tie_trans tie_refl tie_meet (tie_N23_x x (tri x (tri x y y) y) y y) (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N12_y x x y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x
    (tri x x y) y (tri x y y)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y y y))))
    (tie_trans tie_refl tie_meet (tie_N23_x x x y (tri y (tri y x y) y)) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y (tri y x y) y)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy y))) (tie_N23_y x z (tri y y y) y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_yxxx (tri y (tri y y y) y))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x (tri
    y y y) y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y (tri y y y)) y))
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x y x (tri x x (tri x x y)) y)) (tie_back tie_refl tie_meet
    (tie_N12_x (tri y x x) x (tri x x y) y))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_x y
    x x x)) (tie_back tie_refl tie_meet (tie_N12_x (tri y (tri x x x) x) x y y)))))))))) (tie_back tie_refl tie_meet
    (tie_N12_x y x x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbB_y in
/-- `xxxxxx z ~ xxxyyy z` ties `x` and `y` -/
theorem collapse_P_T_z (h : R (tri x x (tri x x (tri x x z))) (tri x x (tri x y (tri y y z)))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri x x (tri x x x)) y y y) (tie_trans tie_refl
    tie_meet (tie_N23_y (tri x x (tri x x x)) y y y) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x x x x x))))) (tie_trans tie_refl tie_meet (tie_N12_x x (tri x x x) y (tri y y y)) (tie_trans tie_refl
    tie_meet (tie_N23_x x (tri x x x) y (tri y y y)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_F_xyyy y) (tie_back tie_refl tie_meet (tie_N23_y y y z y))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N23_x x x x (tri y (tri y y z) y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri
    y y z) y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_xyyy z)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z z)) (tie_back tie_refl tie_meet
    (tie_N12_y y y z z))))) (tie_back tie_refl tie_meet (tie_N12_z x (tri y y y) z y)))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y y z) (tie_trans tie_refl tie_meet
    (tie_F_xyyy z) (tie_back tie_refl tie_meet (tie_N23_y y y z z))))) (tie_trans tie_refl tie_meet (tie_N12_z y (tri
    y y z) z y) (tie_N23_z y (tri y y z) z y))))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri z z
    y))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet h) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x x z)) (tie_back tie_refl tie_meet (tie_N12_x x x x z))))))) (tie_trans tie_refl tie_meet
    (tie_N23_x x (tri x x x) z (tri z z y)) (Nesting.at3 tie_refl tie_cong (tie_F_xzzz y)))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x (tri x
    x x) z (tri z y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x x) z (tri z y
    y))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x x z) (tie_pbF_x (tie_trans
    tie_refl tie_meet h (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x y y z)) (tie_back tie_refl tie_meet (tie_N12_y x y y z)))))))))) (tie_trans tie_refl tie_meet
    (tie_N12_z (tri x y y) y z (tri z y y)) (tie_trans tie_refl tie_meet (tie_N12_y x y (tri y z z) (tri z y y))
    (tie_back tie_refl tie_meet (tie_N23_z x (tri y y (tri y z z)) y y))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_back
    tie_refl tie_meet (tie_N23_y x y y z)))) (tie_N12_z x (tri y y y) z y)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y z z) (tie_trans tie_refl tie_meet (tie_N23_y y y z
    z) (tie_back tie_refl tie_meet (tie_F_xyyy z))))) (tie_N23_y x x (tri y y z) y)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x x x (tri y (tri y y z) y) y)) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_y y y z y) (tie_back tie_refl tie_meet (tie_F_xyyy y)))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri x x x) x (tri y y y) y)) (Nesting.at1
    tie_refl tie_cong (tie_N12_x x x x y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri x
    (tri x x x) y) y y y)) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_N23_x x x x
    y))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz
  tie_pbF_x tie_pbB_x tie_pbB_y in
/-- `xxxxxx y ~ yyyxxx y` ties `x` and `y` -/
theorem collapse_P_T'_y (h : R (tri x x (tri x x (tri x x y))) (tri y y (tri y x (tri x x y)))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_N12_x x (tri x x x)
    y y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x x x x y) (tie_trans tie_refl tie_meet (tie_N23_x x x x y) (tie_pbF_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet h (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_F_yxxx y) (tie_back tie_refl tie_meet (tie_N23_x x x z y))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x z) y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_F_yxxx z) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z z)) (tie_back
    tie_refl tie_meet (tie_N12_x x x z z))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_z y (tri x x x) z y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_x y x x z) (tie_trans tie_refl tie_meet (tie_F_yxxx z) (tie_back tie_refl tie_meet (tie_N23_x x x z
    z)))))) (tie_trans tie_refl tie_meet (tie_N12_z x (tri x x z) z y) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z x x z z) (tie_N23_z x x z z))) (tie_N23_x x x (tri z z
    z) y)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x z z y) (tie_F_xzzz y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y y)) (tie_back tie_refl tie_meet
    (tie_N12_z z z y y)))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri z z z) y y))))) (tie_pbF_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x
    x x (tri z z z) y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x x z z)) (tie_back tie_refl tie_meet (tie_N12_z x x z z))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_z x (tri x x z) z y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_x x x z z) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_back tie_refl
    tie_meet (tie_N23_x y x x z))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y (tri x x
    x) z y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z
    z) (tie_N23_x x x z z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_x y x x z))) (tie_N12_z y (tri x x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z x) (tie_N23_x x x z x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x y (tri y x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x y y
    x x)))))))))) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x x x) y) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_N23_x y x x y)) (tie_back tie_refl tie_meet h)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- `xxxxxx z ~ yyyxxx z` ties `x` and `y` -/
theorem collapse_P_T'_z (h : R (tri x x (tri x x (tri x x z))) (tri y y (tri y x (tri x x z)))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x x))) (tie_N12_x z (tri z x x)
    x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x z x x x) (tie_N23_x z x x x)) (tie_trans tie_refl tie_meet (tie_F_zxxx x) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y x)) (tie_back tie_refl tie_meet (tie_N12_x x x y x))))))
    (tie_back tie_refl tie_meet (tie_N12_y z (tri x x x) x x))))) (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z
    z z (tri x x x) y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x z z x x)) (tie_back tie_refl tie_meet (tie_N12_x z z x x))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x z (tri z z x) x y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_yzzz x)) (tie_back tie_refl tie_meet (tie_N23_z y z z x))))) (tie_N12_x y (tri z z z) x y)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y (tri z z z) x y) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z y z z (tri x x y))) (tie_back tie_refl tie_meet (tie_N23_x (tri y z z) z x
    y)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet
    (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_y x x z z))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x y z) z))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx z))) (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_N23_x x z (tri x x z) z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri
    x (tri x x z) z))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x z) z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x (tri x x (tri
    x x z)) z)) (Nesting.at2 tie_refl tie_cong h)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y
    y y (tri y x (tri x x z)) z)) (Nesting.at2 tie_refl tie_cong (tie_F_yxxx z))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri y y y) x
    (tri x z z) z)) (Nesting.at1 tie_refl tie_cong (tie_N12_y y y x x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_z (tri y (tri y y x) x) x z z)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y (tri y y x) x z) (tie_trans tie_refl tie_meet (tie_N23_x y (tri
    y y x) x z) (tie_N23_y y y x (tri x x z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet h) (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x z)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x (tri x x x) x z)) (tie_back tie_refl tie_meet (tie_N12_x x (tri x x x) x
    z)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri x (tri x x x) x) x z z)
    (tie_N12_x x (tri x x x) (tri x z z) z)) (tie_trans tie_refl tie_meet (tie_N23_x x (tri x x x) (tri x z z) z)
    (tie_N23_x x x x (tri x (tri x z z) z)))))))))) (tie_N23_z x x z z)))) (tie_trans tie_refl tie_meet (tie_N12_z z z
    (tri z x x) y) (tie_N23_z z z (tri z x x) y)))))) (tie_N23_x z z x y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz
  tie_pbF_x tie_pbB_x tie_pbB_y in
/-- `xxxyyy y ~ yyyxxx y` ties `x` and `y` -/
theorem collapse_T_T'_y (h : R (tri x x (tri x y (tri y y y))) (tri y y (tri y x (tri x x y)))) :
    R x
      y :=
  (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y y) (tie_trans
    tie_refl tie_meet (tie_N23_y x y y y) (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet h (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x y)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x y (tri y y x) x y)) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x (tri y y x) x x x) (tie_N12_x y y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_yxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x z x)) (tie_back tie_refl tie_meet (tie_N12_x x x z x))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x y x x z))))))
    (tie_F_yxxx z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z z)) (tie_back tie_refl
    tie_meet (tie_N12_x x x z z))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z y (tri x x x) z y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x
    x z) (tie_trans tie_refl tie_meet (tie_F_yxxx z) (tie_back tie_refl tie_meet (tie_N23_x x x z z)))))) (tie_trans
    tie_refl tie_meet (tie_N12_z x (tri x x z) z y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_z x x z z) (tie_N23_z x x z z))) (tie_N23_x x x (tri z z z) y))))))))
    (tie_trans tie_refl tie_meet (tie_N23_z x z z y) (tie_trans tie_refl tie_meet (tie_F_xzzz y) (tie_pbF_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_z z z y y))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z y) y))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z y))) (tie_back tie_refl tie_meet
    (tie_N23_z x (tri x x z) z y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x z)
    z y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_back tie_refl tie_meet (tie_N23_x y x x z))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y (tri x x x) z y) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_x x x z z) (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_back
    tie_refl tie_meet (tie_F_yxxx z)))))) (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) y) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z y) (tie_back
    tie_refl tie_meet (tie_F_yxxx y)))) (tie_back tie_refl tie_meet h))))))) (tie_trans tie_refl tie_meet (tie_N23_y x
    x (tri y y y) y) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_y y y y y))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy
  tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_z in
/-- `xxxyyy z ~ yyyxxx z` ties `x` and `y` -/
theorem collapse_T_T'_z (h : R (tri x x (tri x y (tri y y z))) (tri y y (tri y x (tri x x z)))) :
    R x
      y :=
  (tie_pbB_z (tie_pbB_z (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_z x z z z)) (tie_back tie_refl
    tie_meet (tie_N23_x x x (tri z z z) z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z z)) (tie_back tie_refl tie_meet (tie_N12_z x x z
    z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x z) z z)) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_F_yxxx z)) (tie_back tie_refl tie_meet (tie_N23_x y x x z)))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z y (tri x x x) z z) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z z) (tie_N23_x x x z z)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x x z))) (tie_N12_z y (tri x x x) x x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x x x z x) (tie_N23_x x x z x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_yxxx x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl
    tie_meet (tie_N12_x y x x x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y (tri y x
    x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x y y x x)))))))))) (tie_trans tie_refl tie_meet (tie_N23_y y y
    (tri x x x) z) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x y x x z)) (tie_back tie_refl
    tie_meet h)))))) (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y y z)))
    (tie_N12_z x (tri y y y) z z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y z z) (tie_N23_y y y z z)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y y z))) (tie_N12_z x (tri y y y) x x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_y y y z x) (tie_N23_y y y z x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y x)) (tie_back tie_refl
    tie_meet (tie_N12_y x y y x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x y
    y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x x y y))))))))) (tie_trans tie_refl tie_meet (tie_N23_x x x
    (tri y y y) z) (Nesting.at3 tie_refl tie_cong (tie_N23_y x y y z))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet h (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x z)))
    (tie_back tie_refl tie_meet (tie_N23_x y (tri y y x) x z)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x (tri y y x) x x x) (tie_N12_x y y (tri x x x) x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_yxxx x) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x z x)) (tie_back tie_refl tie_meet (tie_N12_x x x z x))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_N23_x y x x z)))))) (tie_F_yxxx z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z
    z)) (tie_back tie_refl tie_meet (tie_N12_x x x z z))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z y (tri x x x) z z)) (Nesting.at1 tie_refl tie_cong (tie_N23_x y x x z))))))) (tie_pbF_y (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet h)
    (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y x (tri x x y) y z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_y (tri x x y) y x x) (tie_N12_y x x (tri y y x) x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_xyyy x) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y y y z x)) (tie_back tie_refl tie_meet (tie_N12_y y y z x))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z x (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x y y z))))))
    (tie_F_xyyy z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z z)) (tie_back tie_refl
    tie_meet (tie_N12_y y y z z))))) (tie_back tie_refl tie_meet (tie_N12_z x (tri y y y) z z))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y y
    z) (tie_trans tie_refl tie_meet (tie_F_xyyy z) (tie_back tie_refl tie_meet (tie_N23_y y y z z))))) (tie_N12_z y
    (tri y y z) z z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_z y y z z) (tie_N23_z y y z z))) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z z z) z) (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_z y z z z))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z in
/-- `x^9 a b ~ y^9 a b` gives `xxx a b ~ yyy a b`: the square `yyyyyy ~ xxxxxx` in front, then the pull in front along
`xx` three times -/
theorem nine_behind (a b : Word) (h : R (tri x x (tri x x (tri x x (tri x x (tri x a b)))))
    (tri y y (tri y y (tri y y (tri y y (tri y a b)))))) :
    R (tri x x (tri x a b))
      (tri y y (tri y a b)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet h (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_y y y a b))))) (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y (tri y y a) b)))))))) (tie_N23_y y
    y a b))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz
  tie_pbF_x tie_pbF_z tie_pbB_x in
/-- `x^9 x x ~ y^9 x x` ties `x` and `y`: `nine_behind` at `x` and `x`, then a chain from `xxxxx ~ yyyxx` -/
theorem collapse_x9_y9_xx (h : R (tri x x (tri x x (tri x x (tri x x (tri x x x))))) (tri y y (tri y y (tri y y (tri y y (tri y x x)))))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_N12_x x (tri x x x)
    x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x x x x x) (tie_N23_x x x x x)) (tie_trans tie_refl tie_meet (nine_behind tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z x x h) (tie_back
    tie_refl tie_meet (tie_F_zyyy x))))) (tie_N23_y x z (tri y y x) x))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y x x) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (nine_behind tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z x x h)) (tie_back tie_refl tie_meet (tie_N23_x x x
    x x))))) (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x x) x))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_zxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x y x)) (tie_back tie_refl tie_meet (tie_N12_x x x y x))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y x (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x x x x
    y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz
  tie_pbF_x tie_pbF_y tie_pbB_x in
/-- `x^9 x x ~ z^9 x x` ties `x` and `z`: `collapse_x9_y9_xx` at the letters `x` `z` `y` -/
theorem collapse_x9_z9_xx (h : R (tri x x (tri x x (tri x x (tri x x (tri x x x))))) (tri z z (tri z z (tri z z (tri z z (tri z x x)))))) :
    R x
      z :=
  (collapse_x9_y9_xx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_x h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
  tie_pbF_y tie_pbF_z tie_pbB_y in
/-- `x^9 y y ~ y^9 y y` ties `y` and `x`: `collapse_x9_y9_xx` at the letters `y` `x` `z`, the premise read
backwards -/
theorem collapse_x9_y9_yy (h : R (tri x x (tri x x (tri x x (tri x x (tri x y y))))) (tri y y (tri y y (tri y y (tri y y (tri y y y)))))) :
    R y
      x :=
  (collapse_x9_y9_xx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_y (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbF_y tie_pbB_y in
/-- `y^9 y y ~ z^9 y y` ties `y` and `z`: `collapse_x9_y9_xx` at the letters `y` `z` `x` -/
theorem collapse_y9_z9_yy (h : R (tri y y (tri y y (tri y y (tri y y (tri y y y))))) (tri z z (tri z z (tri z z (tri z z (tri z y y)))))) :
    R y
      z :=
  (collapse_x9_y9_xx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_N23_x tie_F_xyyy tie_F_xzzz tie_F_yxxx tie_pbF_y tie_pbF_x tie_pbB_y h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz
  tie_pbF_y tie_pbF_z tie_pbB_z in
/-- `x^9 z z ~ z^9 z z` ties `z` and `x`: `collapse_x9_y9_xx` at the letters `z` `x` `y`, the premise read
backwards -/
theorem collapse_x9_z9_zz (h : R (tri x x (tri x x (tri x x (tri x x (tri x z z))))) (tri z z (tri z z (tri z z (tri z z (tri z z z)))))) :
    R z
      x :=
  (collapse_x9_y9_xx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_y tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbF_z tie_pbF_y tie_pbB_z (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbF_z tie_pbB_z in
/-- `y^9 z z ~ z^9 z z` ties `z` and `y`: `collapse_x9_y9_xx` at the letters `z` `y` `x`, the premise read
backwards -/
theorem collapse_y9_z9_zz (h : R (tri y y (tri y y (tri y y (tri y y (tri y z z))))) (tri z z (tri z z (tri z z (tri z z (tri z z z)))))) :
    R z
      y :=
  (collapse_x9_y9_xx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_z tie_pbF_x tie_pbB_z (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz
  tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y in
/-- `x^9 x y ~ y^9 x y` ties `x` and `y`: `nine_behind` at `x` and `y`, then a chain from `xxxxy ~ yyyxy` -/
theorem collapse_x9_y9_xy (h : R (tri x x (tri x x (tri x x (tri x x (tri x x y))))) (tri y y (tri y y (tri y y (tri y y (tri y x y)))))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_N12_x x (tri x x x) y y)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_x x x x y) (tie_N23_x x x x y)) (tie_trans tie_refl tie_meet (nine_behind tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z x y h)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x y)) (tie_back tie_refl tie_meet
    (tie_N12_y y y x y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_trans tie_refl tie_meet (tie_pbB_y
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_y z y y x))) (tie_N12_x z (tri y y y) y y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y x y) (tie_N23_y y y x y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (nine_behind tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z x y h)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x x y)) (tie_back tie_refl tie_meet (tie_N12_x x x x y)))))) (tie_back
    tie_refl tie_meet (tie_N12_x z (tri x x x) y y))))) (tie_back tie_refl tie_meet (tie_N12_x z x x x)))))))
    (tie_trans tie_refl tie_meet (tie_N12_x z x x y) (tie_N23_x z x x y))) (tie_trans tie_refl tie_meet (tie_F_zxxx y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y y)) (tie_back tie_refl tie_meet
    (tie_N12_x x x y y))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x x x) y y))
    (Nesting.at1 tie_refl tie_cong (tie_N23_x x x x y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz
  tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_z in
/-- `x^9 x z ~ z^9 x z` ties `x` and `z`: `collapse_x9_y9_xy` at the letters `x` `z` `y` -/
theorem collapse_x9_z9_xz (h : R (tri x x (tri x x (tri x x (tri x x (tri x x z))))) (tri z z (tri z z (tri z z (tri z z (tri z x z)))))) :
    R x
      z :=
  (collapse_x9_y9_xy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_z h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
  tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- `x^9 y x ~ y^9 y x` ties `y` and `x`: `collapse_x9_y9_xy` at the letters `y` `x` `z`, the premise read
backwards -/
theorem collapse_x9_y9_yx (h : R (tri x x (tri x x (tri x x (tri x x (tri x y x))))) (tri y y (tri y y (tri y y (tri y y (tri y y x)))))) :
    R y
      x :=
  (collapse_x9_y9_xy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_y tie_pbB_x (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbF_y tie_pbB_y tie_pbB_z in
/-- `y^9 y z ~ z^9 y z` ties `y` and `z`: `collapse_x9_y9_xy` at the letters `y` `z` `x` -/
theorem collapse_y9_z9_yz (h : R (tri y y (tri y y (tri y y (tri y y (tri y y z))))) (tri z z (tri z z (tri z z (tri z z (tri z y z)))))) :
    R y
      z :=
  (collapse_x9_y9_xy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_N23_x tie_F_xyyy tie_F_xzzz tie_F_yxxx tie_pbF_y tie_pbF_x tie_pbB_y tie_pbB_z h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz
  tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `x^9 z x ~ z^9 z x` ties `z` and `x`: `collapse_x9_y9_xy` at the letters `z` `x` `y`, the premise read
backwards -/
theorem collapse_x9_z9_zx (h : R (tri x x (tri x x (tri x x (tri x x (tri x z x))))) (tri z z (tri z z (tri z z (tri z z (tri z z x)))))) :
    R z
      x :=
  (collapse_x9_y9_xy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_y tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbF_z tie_pbF_y tie_pbB_z tie_pbB_x (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbF_z tie_pbB_y tie_pbB_z in
/-- `y^9 z y ~ z^9 z y` ties `z` and `y`: `collapse_x9_y9_xy` at the letters `z` `y` `x`, the premise read
backwards -/
theorem collapse_y9_z9_zy (h : R (tri y y (tri y y (tri y y (tri y y (tri y z y))))) (tri z z (tri z z (tri z z (tri z z (tri z z y)))))) :
    R z
      y :=
  (collapse_x9_y9_xy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_z tie_pbF_x tie_pbB_z tie_pbB_y (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz
  tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `x^9 x z ~ y^9 x z` ties `x` and `y`: `nine_behind` at `x` and `z`, then a chain from `xxxxz ~ yyyxz` -/
theorem collapse_x9_y9_xz (h : R (tri x x (tri x x (tri x x (tri x x (tri x x z))))) (tri y y (tri y y (tri y y (tri y y (tri y x z)))))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_N12_x x (tri x x x) z z)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_x x x x z) (tie_N23_x x x x z)) (tie_trans tie_refl tie_meet (nine_behind tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z x z h)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x z)) (tie_back tie_refl tie_meet
    (tie_N12_y y y x z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_trans tie_refl tie_meet (tie_pbB_z
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_y z y y x))) (tie_N12_x z (tri y y y) z z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y x z) (tie_N23_y y y x z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (nine_behind tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z x z h)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x x z)) (tie_back tie_refl tie_meet (tie_N12_x x x x z)))))) (tie_back
    tie_refl tie_meet (tie_N12_x z (tri x x x) z z))))) (tie_back tie_refl tie_meet (tie_N12_x z x x x)))))))
    (tie_trans tie_refl tie_meet (tie_N12_x z x x z) (tie_N23_x z x x z))) (tie_trans tie_refl tie_meet (tie_F_zxxx z)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y z)) (tie_back tie_refl tie_meet
    (tie_N12_x x x y z))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x x x) z z))
    (Nesting.at1 tie_refl tie_cong (tie_N23_x x x x y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz
  tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- `x^9 x y ~ z^9 x y` ties `x` and `z`: `collapse_x9_y9_xz` at the letters `x` `z` `y` -/
theorem collapse_x9_z9_xy (h : R (tri x x (tri x x (tri x x (tri x x (tri x x y))))) (tri z z (tri z z (tri z z (tri z z (tri z x y)))))) :
    R x
      z :=
  (collapse_x9_y9_xz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
  tie_pbF_y tie_pbF_z tie_pbB_y tie_pbB_z in
/-- `x^9 y z ~ y^9 y z` ties `y` and `x`: `collapse_x9_y9_xz` at the letters `y` `x` `z`, the premise read
backwards -/
theorem collapse_x9_y9_yz (h : R (tri x x (tri x x (tri x x (tri x x (tri x y z))))) (tri y y (tri y y (tri y y (tri y y (tri y y z)))))) :
    R y
      x :=
  (collapse_x9_y9_xz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_y tie_pbB_z (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- `y^9 y x ~ z^9 y x` ties `y` and `z`: `collapse_x9_y9_xz` at the letters `y` `z` `x` -/
theorem collapse_y9_z9_yx (h : R (tri y y (tri y y (tri y y (tri y y (tri y y x))))) (tri z z (tri z z (tri z z (tri z z (tri z y x)))))) :
    R y
      z :=
  (collapse_x9_y9_xz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_N23_x tie_F_xyyy tie_F_xzzz tie_F_yxxx tie_pbF_y tie_pbF_x tie_pbB_y tie_pbB_x h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz
  tie_pbF_y tie_pbF_z tie_pbB_y tie_pbB_z in
/-- `x^9 z y ~ z^9 z y` ties `z` and `x`: `collapse_x9_y9_xz` at the letters `z` `x` `y`, the premise read
backwards -/
theorem collapse_x9_z9_zy (h : R (tri x x (tri x x (tri x x (tri x x (tri x z y))))) (tri z z (tri z z (tri z z (tri z z (tri z z y)))))) :
    R z
      x :=
  (collapse_x9_y9_xz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_y tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbF_z tie_pbF_y tie_pbB_z tie_pbB_y (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `y^9 z x ~ z^9 z x` ties `z` and `y`: `collapse_x9_y9_xz` at the letters `z` `y` `x`, the premise read
backwards -/
theorem collapse_y9_z9_zx (h : R (tri y y (tri y y (tri y y (tri y y (tri y z x))))) (tri z z (tri z z (tri z z (tri z z (tri z z x)))))) :
    R z
      y :=
  (collapse_x9_y9_xz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_z tie_pbF_x tie_pbB_z tie_pbB_x (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `x^9 z x ~ y^9 z x` ties `x` and `y`: `nine_behind` at `z` and `x`, then a chain from `xxxzx ~ yyyzx` -/
theorem collapse_x9_y9_zx (h : R (tri x x (tri x x (tri x x (tri x x (tri x z x))))) (tri y y (tri y y (tri y y (tri y y (tri y z x)))))) :
    R x
      y :=
  (tie_pbB_x (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z z) (tie_N23_x x x z
    z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_trans tie_refl tie_meet
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x y x x z))) (tie_N12_z y (tri x x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z x) (tie_N23_x x x z
    x)) (tie_trans tie_refl tie_meet (nine_behind tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z z x h) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y z x)) (tie_back tie_refl tie_meet (tie_N12_y y y z x)))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_z y (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong
    (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_y x x y y))) (tie_N12_y x (tri x y y) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y x)
    (tie_trans tie_refl tie_meet (tie_N23_y x y y x) (tie_F_xyyy x))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (nine_behind tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z z x h)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z x))
    (tie_back tie_refl tie_meet (tie_N12_x x x z x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z x (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x x x x z))))))))))))) (tie_back tie_refl
    tie_meet (tie_N12_x y x z z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- `x^9 y x ~ z^9 y x` ties `x` and `z`: `collapse_x9_y9_zx` at the letters `x` `z` `y` -/
theorem collapse_x9_z9_yx (h : R (tri x x (tri x x (tri x x (tri x x (tri x y x))))) (tri z z (tri z z (tri z z (tri z z (tri z y x)))))) :
    R x
      z :=
  (collapse_x9_y9_zx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y
    h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_y tie_pbB_z in
/-- `x^9 z y ~ y^9 z y` ties `y` and `x`: `collapse_x9_y9_zx` at the letters `y` `x` `z`, the premise read
backwards -/
theorem collapse_x9_y9_zy (h : R (tri x x (tri x x (tri x x (tri x x (tri x z y))))) (tri y y (tri y y (tri y y (tri y y (tri y z y)))))) :
    R y
      x :=
  (collapse_x9_y9_zx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_y tie_pbB_z
    (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy
  tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- `y^9 x y ~ z^9 x y` ties `y` and `z`: `collapse_x9_y9_zx` at the letters `y` `z` `x` -/
theorem collapse_y9_z9_xy (h : R (tri y y (tri y y (tri y y (tri y y (tri y x y))))) (tri z z (tri z z (tri z z (tri z z (tri z x y)))))) :
    R y
      z :=
  (collapse_x9_y9_zx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xyyy tie_F_yzzz tie_F_xzzz tie_F_yxxx tie_pbF_y tie_pbF_x tie_pbB_y tie_pbB_x
    h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_y tie_pbB_z in
/-- `x^9 y z ~ z^9 y z` ties `z` and `x`: `collapse_x9_y9_zx` at the letters `z` `x` `y`, the premise read
backwards -/
theorem collapse_x9_z9_yz (h : R (tri x x (tri x x (tri x x (tri x x (tri x y z))))) (tri z z (tri z z (tri z z (tri z z (tri z y z)))))) :
    R z
      x :=
  (collapse_x9_y9_zx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_zxxx tie_F_yxxx tie_F_zyyy tie_pbF_z tie_pbF_y tie_pbB_z tie_pbB_y
    (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `y^9 x z ~ z^9 x z` ties `z` and `y`: `collapse_x9_y9_zx` at the letters `z` `y` `x`, the premise read
backwards -/
theorem collapse_y9_z9_xz (h : R (tri y y (tri y y (tri y y (tri y y (tri y x z))))) (tri z z (tri z z (tri z z (tri z z (tri z x z)))))) :
    R z
      y :=
  (collapse_x9_y9_zx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz tie_F_zyyy tie_F_xyyy tie_F_zxxx tie_pbF_z tie_pbF_x tie_pbB_z tie_pbB_x
    (tie_back tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz
  tie_pbF_x tie_pbF_z tie_pbB_z in
/-- `x^9 z z ~ y^9 z z` ties `x` and `y`: `nine_behind` at `z` and `z`, then a chain from `xxxzz ~ yyyzz` -/
theorem collapse_x9_y9_zz (h : R (tri x x (tri x x (tri x x (tri x x (tri x z z))))) (tri y y (tri y y (tri y y (tri y y (tri y z z)))))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x x x z z) (tie_N23_x x x z z)) (tie_trans tie_refl tie_meet (nine_behind tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z z z h) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z z)) (tie_back tie_refl tie_meet (tie_N12_y y y z
    z))))))) (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x x (tri y y y) z z) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y x z)
    (tie_trans tie_refl tie_meet (tie_N23_y y y x z) (tie_back tie_refl tie_meet (tie_F_zyyy z)))))) (tie_trans
    tie_refl tie_meet (tie_N23_y x z (tri y y z) z) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_y y y z z) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (nine_behind tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z z z h)) (tie_back
    tie_refl tie_meet (tie_N23_x x x z z))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x z (tri x x z) z)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_F_zxxx z) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y z)) (tie_back tie_refl
    tie_meet (tie_N12_x x x y z)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x x
    x) z z)) (Nesting.at1 tie_refl tie_cong (tie_N23_x x x x y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz
  tie_pbF_x tie_pbF_y tie_pbB_y in
/-- `x^9 y y ~ z^9 y y` ties `x` and `z`: `collapse_x9_y9_zz` at the letters `x` `z` `y` -/
theorem collapse_x9_z9_yy (h : R (tri x x (tri x x (tri x x (tri x x (tri x y y))))) (tri z z (tri z z (tri z z (tri z z (tri z y y)))))) :
    R x
      z :=
  (collapse_x9_y9_zz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_y h)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbF_y tie_pbB_x in
/-- `y^9 x x ~ z^9 x x` ties `y` and `z`: `collapse_x9_y9_zz` at the letters `y` `z` `x` -/
theorem collapse_y9_z9_xx (h : R (tri y y (tri y y (tri y y (tri y y (tri y x x))))) (tri z z (tri z z (tri z z (tri z z (tri z x x)))))) :
    R y
      z :=
  (collapse_x9_y9_zz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_N23_x tie_F_xyyy tie_F_xzzz tie_F_yxxx tie_pbF_y tie_pbF_x tie_pbB_x h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy
  tie_pbF_x tie_pbF_y tie_pbB_x in
/-- `xxxxxxxxxxxx x ~ xxxyyyxxxyyy x` ties `y` and `z`: the law brings the two sides to `xxxxxxxxxxxxx` and
`xxxxxxyyyxxxx`, the pulls take off `xx` in front and `xxxx` behind, and `collapse_P_T` does the rest -/
theorem collapse_P2_TT_x (h : R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (tri x x (tri x y (tri y y (tri x x (tri x y (tri y y x))))))) :
    R y
      z :=
  (collapse_P_T tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x
    tie_pbF_y tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_pbF_x (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x x))))) (tie_N12_x
    (tri x (tri x x x) (tri x x x)) x x x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x x (tri x x x) x x))) (tie_N12_x x (tri (tri x x x) x x) (tri x x x) x))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x (tri (tri x x x) x x) (tri x x x) x) (tie_N23_x x (tri
    x x x) x (tri x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_N23_x x x x (tri x x (tri x (tri x x x) x)))
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_N23_x x x x
    x)))))))) (tie_trans tie_refl tie_meet h (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_x x x y (tri y y x)))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x y) (tri y y x))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_yxxx y)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x y x (tri x z y) (tri y y x))) (tie_N23_z (tri y x x) x y (tri y y x))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x (tri z y (tri y y x))) (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y y x)))) (tie_trans tie_refl tie_meet (tie_N23_x y x x (tri z
    (tri y y y) x)) (tie_trans tie_refl tie_meet (tie_F_yxxx (tri z (tri y y y) x)) (tie_back tie_refl tie_meet
    (tie_N23_x x x z (tri z (tri y y y) x)))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x
    x y (tri x x z) (tri z (tri y y y) x))) (Nesting.at3 tie_refl tie_cong (tie_N23_y z y y x)))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_yxxx z)) (tie_back tie_refl tie_meet
    (tie_N12_x x x (tri x z z) (tri z y (tri y y x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z (tri x x x) x z (tri z y (tri y y x)))) (Nesting.at1 tie_refl tie_cong (tie_N12_x x x x z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_F_zyyy x) (tie_back tie_refl tie_meet (tie_N23_y y y x x)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y (tri x (tri x x x) z) z (tri y y x) x)) (tie_N12_z x (tri x x x) (tri z y (tri y y
    x)) x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_F_zyyy x) (tie_back tie_refl tie_meet (tie_N23_y y y x x)))) (tie_back tie_refl tie_meet (tie_N23_y (tri x x
    x) z (tri y y x) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_zyyy x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri x x x) y (tri y x x) x)) (tie_N23_x (tri (tri x x x)
    y y) y x x))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri (tri x x x) y y) (tri x x x) x))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri x (tri (tri x x x) y y) y) x x x)) (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x (tri x x x) y y)
    (tie_N23_x x x x (tri y y y))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz
  tie_pbF_x tie_pbB_y in
/-- `x^12 y ~ (xxxyyy)^2 y` ties `x` and `y`: the law brings the right side to `x^9 zzz y`, the pulls leave `xxx ~ zzz`, and
`letters_of_cubes` at the letters `z` `x` `y` does the rest -/
theorem collapse_P2_TT_y (h : R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x y)))))) (tri x x (tri x y (tri y y (tri x x (tri x y (tri y y y))))))) :
    R x
      y :=
  (tie_pbB_y (letters_of_cubes (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z
    tie_N23_x tie_N23_y tie_F_xzzz tie_pbF_x (tie_pbB_y (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_z z z y y)) (tie_back tie_refl
    tie_meet (tie_N23_z x x (tri z z y) y))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_pbF_x
    (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet h (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x x x y (tri y y y)))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x y) (tri y y
    y)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_yxxx y)) (tie_N23_x y x (tri x z y) (tri y
    y y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_z x x y
    (tri y y y))) (tie_F_yxxx (tri z y (tri y y y)))) (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z y (tri y y
    y))))))) (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x z) (tri z y (tri y y y))))) (Nesting.at2 tie_refl
    tie_cong (tie_F_yxxx z))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_F_zyyy y) (tie_back tie_refl tie_meet (tie_N23_y y y x y)))) (tie_N23_x x x (tri x
    z z) (tri y (tri y y x) y))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x z (tri y
    (tri y y x) y)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) y))
    (Nesting.at2 tie_refl tie_cong (tie_F_zyyy x))) (tie_N23_y z y (tri y x x) y)) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x y y x y)) (tie_F_zyyy (tri x x y)))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_yxxx y) (tie_back tie_refl tie_meet (tie_N23_x x
    x z y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x y y (tri x x z) y)) (Nesting.at2 tie_refl tie_cong (tie_F_yxxx z))) (tie_N23_x y x (tri
    x z z) y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_z x x z y)) (tie_F_yxxx (tri z z
    y))))))))))))))))))) (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x y) y) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N12_x x x y y))))))) y y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y in
/-- `x^12 z ~ (xxxyyy)^2 z` ties `x` and `y`: the law brings the right side to `x^9 zzz z`, the pulls and the squares behind
`xxx` and `zzz` leave `xxx ~ zzz`, and `letters_of_cubes` at the letters `z` `x` `y` does the rest -/
theorem collapse_P2_TT_z (h : R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x z)))))) (tri x x (tri x y (tri y y (tri x x (tri x y (tri y y z))))))) :
    R x
      y :=
  (tie_pbB_x (letters_of_cubes (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z
    tie_N23_x tie_N23_y tie_F_xzzz tie_pbF_x (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_pbF_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_SB_x_z tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y (tri z z z)) (tie_N12_z
    (tri (tri z z z) z z) z z z)) (tie_N12_z (tri z z z) z (tri z z z) z)) (tie_trans tie_refl tie_meet (tie_N23_z (tri
    z z z) z (tri z z z) z) (tie_N12_z z z z (tri z (tri z z z) z))))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri z
    z z) (tri z (tri z z z) z)))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_pbF_x (tie_pbF_x
    (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet h (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_x x x y (tri y y z)))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x y) (tri y y z))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_yxxx y)) (tie_N23_x y x (tri x z y) (tri y y
    z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_z x x y (tri
    y y z))) (tie_F_yxxx (tri z y (tri y y z)))) (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z y (tri y y z)))))))
    (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x z) (tri z y (tri y y z))))) (Nesting.at2 tie_refl tie_cong
    (tie_F_yxxx z))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_F_zyyy z) (tie_back tie_refl tie_meet (tie_N23_y y y x z)))) (tie_N23_x x x (tri x z z) (tri
    y (tri y y x) z))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x z (tri y (tri y y x)
    z)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) z)) (Nesting.at2
    tie_refl tie_cong (tie_F_zyyy x))) (tie_N23_y z y (tri y x x) z)) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x y y x z)) (tie_F_zyyy (tri x x z))) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_F_yxxx z) (tie_back tie_refl tie_meet (tie_N23_x x x z z)))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y
    y (tri x x z) z)) (Nesting.at2 tie_refl tie_cong (tie_F_yxxx z))) (tie_N23_x y x (tri x z z) z)) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_z x x z z)) (tie_F_yxxx (tri z z z))))))))))))))))))) (tie_trans
    tie_refl tie_meet (tie_N23_x x x (tri x x z) (tri z (tri z z z) z)) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x
    x z (tri z (tri z z z) z))) (tie_back tie_refl tie_meet (tie_N23_z (tri x x x) z (tri z z z) z))) (tie_back tie_refl
    tie_meet (tie_N12_z (tri x x x) z (tri z z z) z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z (tri (tri x x x) z z) z z z)) (tie_back tie_refl tie_meet (tie_SB_x_z tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y (tri x x
    x)))))))))))) x x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- `xxxxxxxxxxxx y ~ yyyxxxyyyxxx y` ties `x` and `z`: the law and the squares bring the two sides to `yyyyyyxxxxxxy`
and `yyyyyyzzzxxxy`, the pulls take off `yyyyyy` in front, and `collapse_P_T'_z` at the letters `x` `z` `y` does the
rest -/
theorem collapse_P2_T'T'_y (h : R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x y)))))) (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x y))))))) :
    R x
      z :=
  (collapse_P_T'_z (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x
    tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x (tie_pbF_y (tie_pbF_y
    (tie_pbF_y (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x y)))))
    (tie_trans tie_refl tie_meet h (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x y))))
    (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y x) (tri x x y)))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_F_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x y (tri y z
    x) (tri x x y))) (tie_N23_z (tri x y y) y x (tri x x y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_y x y y (tri z x (tri x x y))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x z x x y)))) (tie_trans tie_refl tie_meet (tie_N23_y x y y (tri z (tri x x x) y)) (tie_trans tie_refl
    tie_meet (tie_F_xyyy (tri z (tri x x x) y)) (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z (tri x x x)
    y)))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y x (tri y y z) (tri z (tri x x x)
    y))) (Nesting.at3 tie_refl tie_cong (tie_N23_x z x x y)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_F_xyyy z)) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri z x (tri x x y)))
    (Nesting.at3 tie_refl tie_cong (tie_N23_z y y z (tri z x (tri x x y))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `xxxxxxxxxxxx z ~ yyyxxxyyyxxx z` ties `x` and `z`: the law and the squares bring the two sides to `xxxxxxxxxxxxz`
and `xxxxxxzzzxxxz`, the pulls take off `xxxxxx` in front, and `collapse_P_T'_y` at the letters `x` `z` `y` does the
rest -/
theorem collapse_P2_T'T'_z (h : R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x z)))))) (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x z))))))) :
    R x
      z :=
  (collapse_P_T'_y (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x
    tie_N23_z tie_N23_y tie_F_zxxx tie_F_xyyy tie_pbF_x tie_pbB_x tie_pbB_z (tie_pbF_x (tie_pbF_x (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet h (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_y y y x (tri x x z)))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y x) (tri x x z)))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y x y (tri y z x) (tri x x z))) (tie_N23_z (tri x y y) y x (tri x x z))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y (tri z x (tri x x z))) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x z x x z)))) (tie_trans tie_refl tie_meet (tie_N23_y x y y (tri z (tri x x
    x) z)) (tie_trans tie_refl tie_meet (tie_F_xyyy (tri z (tri x x x) z)) (tie_back tie_refl tie_meet (tie_N23_y y y
    z (tri z (tri x x x) z)))))))) (tie_back tie_refl tie_meet (tie_N23_y y x (tri y y z) (tri z (tri x x x) z))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_xyyy z)) (tie_trans tie_refl tie_meet
    (tie_N23_y y y (tri y z z) (tri z (tri x x x) z)) (Nesting.at3 tie_refl tie_cong (tie_N23_z y y z (tri z (tri x x
    x) z)))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri z z (tri z (tri x x x) z))))
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (tie_N23_x z x x z)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y in
/-- `xxxyyyxxxyyy y ~ yyyxxxyyyxxx y` ties `x` and `z`: the law and the squares bring the two sides to `xxxxxxxxxzzzy`
and `xxxxxxzzzxxxy`, the pulls take off `xxxxxx` in front, and `collapse_T_T'_z` at the letters `x` `z` `y` does the
rest -/
theorem collapse_TT_T'T'_y (h : R (tri x x (tri x y (tri y y (tri x x (tri x y (tri y y y)))))) (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x y))))))) :
    R x
      z :=
  (collapse_T_T'_z (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x
    tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y (tie_pbF_x (tie_pbF_x (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z y)))) (tie_back tie_refl tie_meet
    (tie_N23_x x x (tri x x z) (tri z z y))))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x (tri x x z)) (tri z
    z y)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z z)) (tie_trans tie_refl tie_meet
    (tie_N23_y x y (tri y y (tri y y z)) (tri z z y)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y (tri y y z)
    (tri z z y))) (tie_back tie_refl tie_meet (tie_N23_z (tri y y y) (tri y y z) z y))) (tie_trans tie_refl tie_meet
    (tie_N12_y y y (tri (tri y y z) z z) y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_z y y z z)) (tie_back
    tie_refl tie_meet (tie_N23_y y y (tri y z z) z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_F_xyyy z))) (tie_N23_y y x (tri y y z) z)))) (tie_back tie_refl tie_meet
    (tie_N12_x y y (tri y (tri y y z) z) y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y z z) (tie_back tie_refl tie_meet (tie_F_xyyy z))))
    (tie_N23_y (tri y y x) x (tri y y z) y)) (tie_trans tie_refl tie_meet (tie_N12_x y y x (tri y (tri y y z) y))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y z y)
    (tie_back tie_refl tie_meet (tie_F_xyyy y)))) (tie_N23_x y y x (tri x y (tri y y y)))))))))))) h) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x y)))) (tie_back
    tie_refl tie_meet (tie_N23_y x x (tri y y x) (tri x x y)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_F_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x y (tri y z x) (tri
    x x y))) (tie_N23_z (tri x y y) y x (tri x x y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y x y y (tri z x (tri x x y))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x
    x y)))) (tie_trans tie_refl tie_meet (tie_N23_y x y y (tri z (tri x x x) y)) (tie_trans tie_refl tie_meet
    (tie_F_xyyy (tri z (tri x x x) y)) (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z (tri x x x) y))))))))
    (tie_back tie_refl tie_meet (tie_N23_y y x (tri y y z) (tri z (tri x x x) y)))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_F_xyyy z)) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri z (tri
    x x x) y)) (Nesting.at3 tie_refl tie_cong (tie_N23_z y y z (tri z (tri x x x) y))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri z z (tri z (tri x x x) y)))) (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_N23_x z x x
    y))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `xxxyyyxxxyyy z ~ yyyxxxyyyxxx z` ties `x` and `z`: the law and the squares bring the two sides to `xxxxxxxxxzzzz`
and `xxxxxxzzzxxxz`, the pulls take off `xxxxxx` in front, and `collapse_T_T'_y` at the letters `x` `z` `y` does the
rest -/
theorem collapse_TT_T'T'_z (h : R (tri x x (tri x y (tri y y (tri x x (tri x y (tri y y z)))))) (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x z))))))) :
    R x
      z :=
  (collapse_T_T'_y (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x
    tie_N23_z tie_N23_y tie_F_zxxx tie_F_xyyy tie_pbF_x tie_pbB_x tie_pbB_z (tie_pbF_x (tie_pbF_x (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z z)))) (tie_back tie_refl tie_meet
    (tie_N23_x x x (tri x x z) (tri z z z))))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x (tri x x z)) (tri z
    z z)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z z)) (tie_trans tie_refl tie_meet
    (tie_N23_y x y (tri y y (tri y y z)) (tri z z z)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y (tri y y z)
    (tri z z z))) (tie_back tie_refl tie_meet (tie_N23_z (tri y y y) (tri y y z) z z))) (tie_trans tie_refl tie_meet
    (tie_N12_y y y (tri (tri y y z) z z) z) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_z y y z z)) (tie_back
    tie_refl tie_meet (tie_N23_y y y (tri y z z) z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_F_xyyy z))) (tie_N23_y y x (tri y y z) z)))) (tie_back tie_refl tie_meet
    (tie_N12_x y y (tri y (tri y y z) z) z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y z z) (tie_back tie_refl tie_meet (tie_F_xyyy z))))
    (tie_N23_y (tri y y x) x (tri y y z) z)) (tie_trans tie_refl tie_meet (tie_N12_x y y x (tri y (tri y y z) z))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y z z)
    (tie_back tie_refl tie_meet (tie_F_xyyy z)))) (tie_N23_x y y x (tri x y (tri y y z)))))))))))) h) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x z)))) (tie_back
    tie_refl tie_meet (tie_N23_y x x (tri y y x) (tri x x z)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_F_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x y (tri y z x) (tri
    x x z))) (tie_N23_z (tri x y y) y x (tri x x z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y x y y (tri z x (tri x x z))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x
    x z)))) (tie_trans tie_refl tie_meet (tie_N23_y x y y (tri z (tri x x x) z)) (tie_trans tie_refl tie_meet
    (tie_F_xyyy (tri z (tri x x x) z)) (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z (tri x x x) z))))))))
    (tie_back tie_refl tie_meet (tie_N23_y y x (tri y y z) (tri z (tri x x x) z)))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_F_xyyy z)) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri z (tri
    x x x) z)) (Nesting.at3 tie_refl tie_cong (tie_N23_z y y z (tri z (tri x x x) z))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri z z (tri z (tri x x x) z)))) (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_N23_x z x x
    z))))))))))))

end contexts

end Tristar3
