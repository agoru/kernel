module

prelude
public import NativeCollapse

/-!
# Separations of the words of three letters in their collapse form, continued

The pairs of `nine_apart` at `yzy`, `yzz`, `zzx`, `zxz`, `zxx` whose alternating sums differ, and `xyz ~ xxx`, as in
`NativeCollapse`: each chain found by the closure of the cube law on strings to the count 7, with the premise
pinned and no copy named, and checked term by term.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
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

/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `yzy ~ yxy` -/
theorem collapse_yzy_yxy_1 (h : R (tri y z y) (tri y x y)) :
    R (tri y z y)
      (tri y x y) :=
  h

include tie_refl tie_meet tie_cong tie_F_xyyy tie_F_zyyy in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `xyyyy ~ zyyyy` -/
theorem collapse_yzy_yxy_2 (h : R (tri y z y) (tri y x y)) :
    R (tri x y (tri y y y))
      (tri z y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_F_xyyy y)
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_yxy_1 h))
    (tie_back tie_refl tie_meet (tie_F_zyyy y))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `xyy ~ zyy` -/
theorem collapse_yzy_yxy_3 (h : R (tri y z y) (tri y x y)) :
    R (tri x y y)
      (tri z y y) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_yxy_2 tie_refl tie_meet tie_cong tie_F_xyyy tie_F_zyyy h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `z ~ x` -/
theorem collapse_yzy_yxy_4 (h : R (tri y z y) (tri y x y)) :
    R z
      x :=
  (tie_back tie_refl tie_meet (tie_pbB_y (collapse_yzy_yxy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `yyxyx ~ yyzyx` -/
theorem collapse_yzy_yxy_5 (h : R (tri y z y) (tri y x y)) :
    R (tri y y (tri x y x))
      (tri y y (tri z y x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_yxy_1 h) (tie_refl x))
    (tie_N23_x y y y x))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `zyx ~ xyx` -/
theorem collapse_yzy_yxy_6 (h : R (tri y z y) (tri y x y)) :
    R (tri z y x)
      (tri x y x) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_yxy_5 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `xyxyy ~ xyzyy` -/
theorem collapse_yzy_yxy_7 (h : R (tri y z y) (tri y x y)) :
    R (tri x y (tri x y y))
      (tri x y (tri z y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x y y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_yxy_1 h) (tie_refl y))
    (tie_N23_x x y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `xyz ~ xyx` -/
theorem collapse_yzy_yxy_8 (h : R (tri y z y) (tri y x y)) :
    R (tri x y z)
      (tri x y x) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_yxy_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `xxxxz ~ xxxyx` -/
theorem collapse_yzy_yxy_9 (h : R (tri y z y) (tri y x y)) :
    R (tri x x (tri x x z))
      (tri x x (tri x y x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_yxy_6 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx z)))
    (tie_push tie_refl tie_cong (collapse_yzy_yxy_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_pbB_y h)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `yyxyz ~ yyzyz` -/
theorem collapse_yzy_yxy_10 (h : R (tri y z y) (tri y x y)) :
    R (tri y y (tri x y z))
      (tri y y (tri z y z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_yxy_1 h) (tie_refl z))
    (tie_N23_x y y y z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_pbF_y tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `zyz ~ xyx` -/
theorem collapse_yzy_yxy_11 (h : R (tri y z y) (tri y x y)) :
    R (tri z y z)
      (tri x y x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_yxy_10 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))
    (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_yxy_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y y)))))))

include tie_refl tie_cong in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `xxyzy ~ xxyxy` -/
theorem collapse_yzy_yxy_12 (h : R (tri y z y) (tri y x y)) :
    R (tri x x (tri y z y))
      (tri x x (tri y x y)) :=
  (tie_push tie_refl tie_cong (collapse_yzy_yxy_1 h))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `zxzxxxx ~ zyzxxxx` -/
theorem collapse_yzy_yxy_13 (h : R (tri y z y) (tri y x y)) :
    R (tri z x (tri z x (tri x x x)))
      (tri z y (tri z x (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x y x))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_yxy_12 tie_refl tie_cong h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x y y x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z y x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx x))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `yzyyz ~ yxyyz` -/
theorem collapse_yzy_yxy_14 (h : R (tri y z y) (tri y x y)) :
    R (tri y z (tri y y z))
      (tri y x (tri y y z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_yxy_1 h) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `zzzxyxx ~ zzzxzxx` -/
theorem collapse_yzy_yxy_15 (h : R (tri y z y) (tri y x y)) :
    R (tri z z (tri z x (tri y x x)))
      (tri z z (tri z x (tri z x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri y x x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri y y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) y z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x y)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) z z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) z z (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z (tri z z (tri x x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_yxy_14 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri z z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z (tri y y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) y z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z y)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) z z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) z z (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri z z (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz x))
    (tie_F_yzzz (tri z x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `xyxxx ~ zxyxx` -/
theorem collapse_yzy_yxy_16 (h : R (tri y z y) (tri y x y)) :
    R (tri x y (tri x x x))
      (tri z x (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_yxy_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_pbF_y tie_pbB_y h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) x x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x x)))
    (tie_trans tie_refl tie_meet (collapse_yzy_yxy_13 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) x x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yzy_yxy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yzy_yxy_17 (h : R (tri y z y) (tri y x y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_yxy_4 (tri := tri) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y h)))
    (tie_pbF_x (collapse_yzy_yxy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_y tie_pbB_x tie_pbB_y h)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)
    (tie_trans tie_refl tie_meet (collapse_yzy_yxy_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x x x)))))
    (tie_cong (collapse_yzy_yxy_4 (tri := tri) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y h) (tie_refl x) (tie_refl y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxy` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzy_yxy (h : R (tri y z y) (tri y x y)) :
    R x
      y :=
  (tie_pbF_x (collapse_yzy_yxy_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `yzy ~ yxx` -/
theorem collapse_yzy_yxx_1 (h : R (tri y z y) (tri y x x)) :
    R (tri y z y)
      (tri y x x) :=
  h

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `yyxxx ~ yyzyx` -/
theorem collapse_yzy_yxx_2 (h : R (tri y z y) (tri y x x)) :
    R (tri y y (tri x x x))
      (tri y y (tri z y x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_yxx_1 h) (tie_refl x))
    (tie_N23_x y y x x))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `zyx ~ xxx` -/
theorem collapse_yzy_yxx_3 (h : R (tri y z y) (tri y x x)) :
    R (tri z y x)
      (tri x x x) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_yxx_2 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `yzyxx ~ xxxzx` -/
theorem collapse_yzy_yxx_4 (h : R (tri y z y) (tri y x x)) :
    R (tri y z (tri y x x))
      (tri x x (tri x z x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_yxx_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x))))

include tie_refl tie_cong in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `xxyzy ~ xxyxx` -/
theorem collapse_yzy_yxx_5 (h : R (tri y z y) (tri y x x)) :
    R (tri x x (tri y z y))
      (tri x x (tri y x x)) :=
  (tie_push tie_refl tie_cong (collapse_yzy_yxx_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `xxxyzxx ~ zxxyxxx` -/
theorem collapse_yzy_yxx_6 (h : R (tri y z y) (tri y x x)) :
    R (tri x x (tri x y (tri z x x)))
      (tri z x (tri x y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z x x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_yxx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) x x (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y z)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y (tri z y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) y x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z y z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x y y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_yxx_5 tie_refl tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x x y x z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x x)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x (tri x y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) y x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y (tri x x (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `yyxxy ~ yyzyy` -/
theorem collapse_yzy_yxx_7 (h : R (tri y z y) (tri y x x)) :
    R (tri y y (tri x x y))
      (tri y y (tri z y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_yxx_1 h) (tie_refl y))
    (tie_N23_x y y x y))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `zyy ~ xxy` -/
theorem collapse_yzy_yxx_8 (h : R (tri y z y) (tri y x x)) :
    R (tri z y y)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_yxx_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `xyyyy ~ zzyyy` -/
theorem collapse_yzy_yxx_9 (h : R (tri y z y) (tri y x x)) :
    R (tri x y (tri y y y))
      (tri z z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy y)
    (tie_push tie_refl tie_cong (collapse_yzy_yxx_1 h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `zzy ~ xyy` -/
theorem collapse_yzy_yxx_10 (h : R (tri y z y) (tri y x x)) :
    R (tri z z y)
      (tri x y y) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_yxx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `xyzyz ~ xyxxz` -/
theorem collapse_yzy_yxx_11 (h : R (tri y z y) (tri y x x)) :
    R (tri x y (tri z y z))
      (tri x y (tri x x z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x y y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_yxx_1 h) (tie_refl z))
    (tie_N23_x x y x z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `zzzyxyy ~ zzzyxzx` -/
theorem collapse_yzy_yxx_12 (h : R (tri y z y) (tri y x x)) :
    R (tri z z (tri z y (tri x y y)))
      (tri z z (tri z y (tri x z x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri x y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x z z y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz y)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z (tri y x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_yxx_11 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri z z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri z y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) y z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y z)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z z x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z z (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z z (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z z x)))))
    (tie_F_xzzz (tri x z x)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `yyxxz ~ yyzyz` -/
theorem collapse_yzy_yxx_13 (h : R (tri y z y) (tri y x x)) :
    R (tri y y (tri x x z))
      (tri y y (tri z y z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_yxx_1 h) (tie_refl z))
    (tie_N23_x y y x z))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `zyz ~ xxz` -/
theorem collapse_yzy_yxx_14 (h : R (tri y z y) (tri y x x)) :
    R (tri z y z)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_yxx_13 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `xxxxyxx ~ xzyzxxx` -/
theorem collapse_yzy_yxx_15 (h : R (tri y z y) (tri y x x)) :
    R (tri x x (tri x x (tri y x x)))
      (tri x z (tri y z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_yxx_5 tie_refl tie_cong h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z y) x x (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z y)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri y z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z y) z x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri x x (tri x x x)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_yzy_yxx_16 (h : R (tri y z y) (tri y x x)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_yxx_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx z)))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z x x)))
    (tie_trans tie_refl tie_meet (collapse_yzy_yxx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_yxx_8 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl x))
    (tie_N23_x z x y x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_yxx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y x x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_yxx_8 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl y))
    (tie_N23_x x x y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_yxx_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_z (collapse_yzy_yxx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_yxx_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_yxx_14 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl x))
    (tie_N23_x x x z x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (collapse_yzy_yxx_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri x x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yzy_yxx_17 (h : R (tri y z y) (tri y x x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_yzy_yxx_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ yxx` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzy_yxx (h : R (tri y z y) (tri y x x)) :
    R x
      y :=
  (tie_pbF_x (collapse_yzy_yxx_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `zzy ~ yzy` -/
theorem collapse_yzy_zzy_1 (h : R (tri y z y) (tri z z y)) :
    R (tri z z y)
      (tri y z y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `yyyxx ~ yyyyx` -/
theorem collapse_yzy_zzy_2 (h : R (tri y z y) (tri z z y)) :
    R (tri y y (tri y x x))
      (tri y y (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zzy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri y x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `yyx ~ yxx` -/
theorem collapse_yzy_zzy_3 (h : R (tri y z y) (tri z z y)) :
    R (tri y y x)
      (tri y x x) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_zzy_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N23_z in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `yyzyy ~ yzzyy` -/
theorem collapse_yzy_zzy_4 (h : R (tri y z y) (tri z z y)) :
    R (tri y y (tri z y y))
      (tri y z (tri z y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_zzy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_z y y y y))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_y in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `yzz ~ yyz` -/
theorem collapse_yzy_zzy_5 (h : R (tri y z y) (tri z z y)) :
    R (tri y z z)
      (tri y y z) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_zzy_4 tie_refl tie_meet tie_cong tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y y))))))

include tie_refl tie_meet tie_cong tie_N23_z in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `zyzyy ~ zzzyy` -/
theorem collapse_yzy_zzy_6 (h : R (tri y z y) (tri z z y)) :
    R (tri z y (tri z y y))
      (tri z z (tri z y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_zzy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_z z y y y))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_y in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `zzz ~ zyz` -/
theorem collapse_yzy_zzy_7 (h : R (tri y z y) (tri z z y)) :
    R (tri z z z)
      (tri z y z) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_zzy_6 tie_refl tie_meet tie_cong tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z y y))))))

include tie_refl tie_meet tie_cong tie_N23_z in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `xyzyy ~ xzzyy` -/
theorem collapse_yzy_zzy_8 (h : R (tri y z y) (tri z z y)) :
    R (tri x y (tri z y y))
      (tri x z (tri z y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_zzy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_z x y y y))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_y in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `xzz ~ xyz` -/
theorem collapse_yzy_zzy_9 (h : R (tri y z y) (tri z z y)) :
    R (tri x z z)
      (tri x y z) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_zzy_8 tie_refl tie_meet tie_cong tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `zzyxx ~ yzyxx` -/
theorem collapse_yzy_zzy_10 (h : R (tri y z y) (tri z z y)) :
    R (tri z z (tri y x x))
      (tri y z (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zzy_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `xxzzy ~ xxyzy` -/
theorem collapse_yzy_zzy_11 (h : R (tri y z y) (tri z z y)) :
    R (tri x x (tri z z y))
      (tri x x (tri y z y)) :=
  (tie_push tie_refl tie_cong (collapse_yzy_zzy_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `xyzzzxx ~ yyzyxxx` -/
theorem collapse_yzy_zzy_12 (h : R (tri y z y) (tri z z y)) :
    R (tri x y (tri z z (tri z x x)))
      (tri y y (tri z y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_trans tie_refl tie_meet (tie_F_xzzz (tri x x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_zzy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z y x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) x x (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y z)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y (tri z y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) y x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y (tri x x (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z y z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_zzy_11 tie_refl tie_meet tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x y y z))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x x (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y z)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri z y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) y x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri x x (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_yzzz in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `zzyzy ~ zzzxy` -/
theorem collapse_yzy_zzy_13 (h : R (tri y z y) (tri z z y)) :
    R (tri z z (tri y z y))
      (tri z z (tri z x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zzy_1 tie_refl tie_meet h) (tie_refl z) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zzy_1 tie_refl tie_meet h)))
    (tie_F_yzzz y)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_yzzz tie_pbF_z in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `zxy ~ yzy` -/
theorem collapse_yzy_zzy_14 (h : R (tri y z y) (tri z z y)) :
    R (tri z x y)
      (tri y z y) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yzy_zzy_13 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_yzzz h)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `xzyzy ~ xxzzz` -/
theorem collapse_yzy_zzy_15 (h : R (tri y z y) (tri z z y)) :
    R (tri x z (tri y z y))
      (tri x x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zzy_1 tie_refl tie_meet h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `yyxxxzy ~ yyyzxyx` -/
theorem collapse_yzy_zzy_16 (h : R (tri y z y) (tri z z y)) :
    R (tri y y (tri x x (tri x z y)))
      (tri y y (tri y z (tri x y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y))))
    (tie_push tie_refl tie_cong (tie_F_xzzz y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zzy_15 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z y y))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y y x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y y (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z y)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri y z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) z y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y y (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y y x))))))
    (tie_F_xyyy (tri x y x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_yzy_zzy_17 (h : R (tri y z y) (tri z z y)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zzy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbF_y tie_pbB_x h) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_zzy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbF_y tie_pbB_x h) (tie_refl z))
    (tie_N23_x y y x z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy z))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zzy_5 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_y h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_zzy_5 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_y h) (tie_refl z))
    (tie_N23_y z y z z))))
    (tie_push tie_refl tie_cong (collapse_yzy_zzy_7 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_y h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_zzy_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_z z y y z))))
    (tie_back tie_refl tie_meet (tie_F_xzzz z)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zzy_9 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_y h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z x x)))
    (tie_trans tie_refl tie_meet (collapse_yzy_zzy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_zzy_14 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_yzzz tie_pbF_z h) (tie_refl x))
    (tie_N23_z y y y x))))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_zzy_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zzy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbF_y tie_pbB_x h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yzy_zzy_18 (h : R (tri y z y) (tri z z y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_yzy_zzy_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ zzy` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzy_zzy (h : R (tri y z y) (tri z z y)) :
    R x
      y :=
  (tie_pbF_x (collapse_yzy_zzy_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `zyy ~ yzy` -/
theorem collapse_yzy_zyy_1 (h : R (tri y z y) (tri z y y)) :
    R (tri z y y)
      (tri y z y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `yyyxy ~ yyyyx` -/
theorem collapse_yzy_zyy_2 (h : R (tri y z y) (tri z y y)) :
    R (tri y y (tri y x y))
      (tri y y (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri y x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `yyyxy ~ yyyzy` -/
theorem collapse_yzy_zyy_3 (h : R (tri y z y) (tri z y y)) :
    R (tri y y (tri y x y))
      (tri y y (tri y z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_z y y y y)))
    (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `xyyyy ~ yzyyy` -/
theorem collapse_yzy_zyy_4 (h : R (tri y z y) (tri z y y)) :
    R (tri x y (tri y y y))
      (tri y z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_F_xyyy y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_z y y y y))))))

include tie_refl tie_meet tie_cong tie_F_xyyy in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `xyyyy ~ yyzyy` -/
theorem collapse_yzy_zyy_5 (h : R (tri y z y) (tri z y y)) :
    R (tri x y (tri y y y))
      (tri y y (tri z y y)) :=
  (tie_trans tie_refl tie_meet (tie_F_xyyy y)
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `yyx ~ yyz` -/
theorem collapse_yzy_zyy_6 (h : R (tri y z y) (tri z y y)) :
    R (tri y y x)
      (tri y y z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_zyy_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h)))
    (tie_pbF_y (collapse_yzy_zyy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_zyy_4 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y))))))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_zyy_5 tie_refl tie_meet tie_cong tie_F_xyyy h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `z ~ x` -/
theorem collapse_yzy_zyy_7 (h : R (tri y z y) (tri z y y)) :
    R z
      x :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_zyy_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x tie_pbB_y h)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `yyyxy ~ xyyyy` -/
theorem collapse_yzy_zyy_8 (h : R (tri y z y) (tri z y y)) :
    R (tri y y (tri y x y))
      (tri x y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_z y y y y)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_F_xyyy y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `yyyyx ~ xyyyy` -/
theorem collapse_yzy_zyy_9 (h : R (tri y z y) (tri z y y)) :
    R (tri y y (tri y y x))
      (tri x y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri y x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_z y y y y))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_F_xyyy y))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `yyzyx ~ yyyxx` -/
theorem collapse_yzy_zyy_10 (h : R (tri y z y) (tri z y y)) :
    R (tri y y (tri z y x))
      (tri y y (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_z y y y x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y x))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `zyyxx ~ yzyxx` -/
theorem collapse_yzy_zyy_11 (h : R (tri y z y) (tri z y y)) :
    R (tri z y (tri y x x))
      (tri y z (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_zyyy in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `yzyyx ~ yyyxx` -/
theorem collapse_yzy_zyy_12 (h : R (tri y z y) (tri z y y)) :
    R (tri y z (tri y y x))
      (tri y y (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y x))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `xxxxzzz ~ xxxzzzz` -/
theorem collapse_yzy_zyy_13 (h : R (tri y z y) (tri z y y)) :
    R (tri x x (tri x x (tri z z z)))
      (tri x x (tri x z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri y x x)))))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y)))
    (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x y y x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y x y)))))
    (tie_push tie_refl tie_cong (collapse_yzy_zyy_8 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_zyy_8 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y y x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y y x)))))
    (tie_push tie_refl tie_cong (collapse_yzy_zyy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri y x x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y y) x x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_8 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy h) (tie_refl x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y x x)))))
    (tie_F_xyyy (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_11 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y h)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_zyy_12 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_zyyy h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x)))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x (tri x x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z z)))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `zyx ~ yxx` -/
theorem collapse_yzy_zyy_14 (h : R (tri y z y) (tri z y y)) :
    R (tri z y x)
      (tri y x x) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (tie_back tie_refl tie_meet (collapse_yzy_zyy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy h))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `yyyxz ~ yyzyz` -/
theorem collapse_yzy_zyy_15 (h : R (tri y z y) (tri z y y)) :
    R (tri y y (tri y x z))
      (tri y y (tri z y z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_z y y y z)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `zyz ~ yxz` -/
theorem collapse_yzy_zyy_16 (h : R (tri y z y) (tri z y y)) :
    R (tri z y z)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_zyy_15 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy h)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `yzzyy ~ zzyyy` -/
theorem collapse_yzy_zyy_17 (h : R (tri y z y) (tri z y y)) :
    R (tri y z (tri z y y))
      (tri z z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl z) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_z z y y y))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `yzzyy ~ zyzyy` -/
theorem collapse_yzy_zyy_18 (h : R (tri y z y) (tri z y y)) :
    R (tri y z (tri z y y))
      (tri z y (tri z y y)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl z) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z y))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y tie_pbB_y in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `zzy ~ yxz` -/
theorem collapse_yzy_zyy_19 (h : R (tri y z y) (tri z y y)) :
    R (tri z z y)
      (tri y x z) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_zyy_17 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y))))))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_zyy_18 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y y)))))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_zyy_15 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy h)))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `xyzyy ~ xzyyy` -/
theorem collapse_yzy_zyy_20 (h : R (tri y z y) (tri z y y)) :
    R (tri x y (tri z y y))
      (tri x z (tri y y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_z x y y y))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_y in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `xzy ~ xyz` -/
theorem collapse_yzy_zyy_21 (h : R (tri y z y) (tri z y y)) :
    R (tri x z y)
      (tri x y z) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_zyy_20 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y))))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `xxzyy ~ xxyzy` -/
theorem collapse_yzy_zyy_22 (h : R (tri y z y) (tri z y y)) :
    R (tri x x (tri z y y))
      (tri x x (tri y z y)) :=
  (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `zzxxxyx ~ zzxxxzy` -/
theorem collapse_yzy_zyy_23 (h : R (tri y z y) (tri z y y)) :
    R (tri z z (tri x x (tri x y x)))
      (tri z z (tri x x (tri x z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y x))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_zyy_22 tie_refl tie_meet tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x y y y)))))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_22 tie_refl tie_meet tie_cong h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `xxxxz ~ xxxyx` -/
theorem collapse_yzy_zyy_24 (h : R (tri y z y) (tri z y y)) :
    R (tri x x (tri x x z))
      (tri x x (tri x y x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_yzy_zyy_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_14 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_zyy_14 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h) (tie_refl z))
    (tie_N23_x z y x z))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_16 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_zyy_19 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y tie_pbB_y h) (tie_refl z))
    (tie_N23_x z y z z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_zyy_16 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h) (tie_refl z))
    (tie_N23_x z y z z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_19 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y tie_pbB_y h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri y x x))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_19 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y tie_pbB_y h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h) (tie_refl x) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_16 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_16 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h) (tie_refl y) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x y z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_16 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_19 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y tie_pbB_y h)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_19 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y tie_pbB_y h) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z y))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_1 tie_refl tie_meet h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz y))
    (tie_push tie_refl tie_cong (collapse_yzy_zyy_19 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y tie_pbB_y h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_16 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_zyy_19 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y tie_pbB_y h) (tie_refl z))
    (tie_N23_x x y z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_zyy_16 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h) (tie_refl z))
    (tie_N23_x x y z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_zyy_21 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_y h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri x x x)))))))
    (tie_F_xzzz x))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_14 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_zyy_14 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_y h) (tie_refl x))
    (tie_N23_x z y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_21 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_y h)))
    (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yzy_zyy_23 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_pbB_x h))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yzy_zyy_25 (h : R (tri y z y) (tri z y y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_7 (tri := tri) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x tie_pbB_y h)))
    (tie_pbF_x (collapse_yzy_zyy_24 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_zyy_7 (tri := tri) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x tie_pbB_y h)))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y y)
    (tie_trans tie_refl tie_meet (collapse_yzy_zyy_20 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)))))
    (tie_cong (tie_refl x) (collapse_yzy_zyy_7 (tri := tri) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x tie_pbB_y h) (tie_refl y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzy ~ zyy` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzy_zyy (h : R (tri y z y) (tri z y y)) :
    R x
      y :=
  (tie_pbF_x (collapse_yzy_zyy_25 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `yzy ~ xxz` -/
theorem collapse_yzy_xxz_1 (h : R (tri y z y) (tri x x z)) :
    R (tri y z y)
      (tri x x z) :=
  h

include tie_refl tie_cong in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `xxyzy ~ xxxxz` -/
theorem collapse_yzy_xxz_2 (h : R (tri y z y) (tri x x z)) :
    R (tri x x (tri y z y))
      (tri x x (tri x x z)) :=
  (tie_push tie_refl tie_cong (collapse_yzy_xxz_1 h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `yzyxx ~ xxzxx` -/
theorem collapse_yzy_xxz_3 (h : R (tri y z y) (tri x x z)) :
    R (tri y z (tri y x x))
      (tri x x (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_xxz_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `xxxxxzz ~ xxxyxxy` -/
theorem collapse_yzy_xxz_4 (h : R (tri y z y) (tri x x z)) :
    R (tri x x (tri x x (tri x z z)))
      (tri x x (tri x y (tri x x y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x y y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_xxz_2 tie_refl tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri z y z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) x x (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y z)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y (tri z y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) y x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y (tri x x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzy_xxz_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x z x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x x)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x (tri x z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) z x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x y)))))))

include tie_refl tie_meet tie_cong tie_F_xyyy in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `yyxxz ~ xyyyy` -/
theorem collapse_yzy_xxz_5 (h : R (tri y z y) (tri x x z)) :
    R (tri y y (tri x x z))
      (tri x y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_xxz_1 h)))
    (tie_back tie_refl tie_meet (tie_F_xyyy y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `xyxxyyy ~ yyzzzyy` -/
theorem collapse_yzy_xxz_6 (h : R (tri y z y) (tri x x z)) :
    R (tri x y (tri x x (tri y y y)))
      (tri y y (tri z z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri y y (tri z x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xyyy z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzy_xxz_5 tie_refl tie_meet tie_cong tie_F_xyyy h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y z z))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z (tri y x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xzzz y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `yyxxx ~ zzzxx` -/
theorem collapse_yzy_xxz_7 (h : R (tri y z y) (tri x x z)) :
    R (tri y y (tri x x x))
      (tri z z (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)))
    (tie_pbF_x (collapse_yzy_xxz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yzy_xxz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z y y)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))
    (tie_F_yzzz x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `yyxxx ~ yyzzz` -/
theorem collapse_yzy_xxz_8 (h : R (tri y z y) (tri x x z)) :
    R (tri y y (tri x x x))
      (tri y y (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))))
    (tie_trans tie_refl tie_meet (tie_pbF_x (collapse_yzy_xxz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yzy_xxz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z y y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `xxxzz ~ yyzzz` -/
theorem collapse_yzy_xxz_9 (h : R (tri y z y) (tri x x z)) :
    R (tri x x (tri x z z))
      (tri y y (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (collapse_yzy_xxz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yzy_xxz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `yyx ~ yyz` -/
theorem collapse_yzy_xxz_10 (h : R (tri y z y) (tri x x z)) :
    R (tri y y x)
      (tri y y z) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)
    (tie_trans tie_refl tie_meet (collapse_yzy_xxz_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z x x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_xxz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y h)))
    (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)
    (tie_trans tie_refl tie_meet (collapse_yzy_xxz_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `z ~ x` -/
theorem collapse_yzy_xxz_11 (h : R (tri y z y) (tri x x z)) :
    R z
      x :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzy_xxz_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `xyzyy ~ xxxzy` -/
theorem collapse_yzy_xxz_12 (h : R (tri y z y) (tri x x z)) :
    R (tri x y (tri z y y))
      (tri x x (tri x z y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x y y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzy_xxz_1 h) (tie_refl y))
    (tie_N23_x x x z y)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `yyzyx ~ yxxzx` -/
theorem collapse_yzy_xxz_13 (h : R (tri y z y) (tri x x z)) :
    R (tri y y (tri z y x))
      (tri y x (tri x z x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_xxz_1 h) (tie_refl x))
    (tie_N23_x y x z x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `xxxzzyy ~ zzxzyyy` -/
theorem collapse_yzy_xxz_14 (h : R (tri y z y) (tri x x z)) :
    R (tri x x (tri x z (tri z y y)))
      (tri z z (tri x z (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri z y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y y z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzy_xxz_12 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y y x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y y (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x y)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri y z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) z y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z (tri y y (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y y x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzy_xxz_13 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h))
    (tie_back tie_refl tie_meet (tie_F_zyyy (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y z x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z (tri y y (tri y x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `zzxzy ~ zzzxx` -/
theorem collapse_yzy_xxz_15 (h : R (tri y z y) (tri x x z)) :
    R (tri z z (tri x z y))
      (tri z z (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z y y)))
    (tie_trans tie_refl tie_meet (collapse_yzy_xxz_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z (tri y y y))))))))
    (tie_pbF_x (collapse_yzy_xxz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yzy_xxz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z y y)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))
    (tie_F_yzzz x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yzy_xxz_16 (h : R (tri y z y) (tri x x z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (collapse_yzy_xxz_11 (tri := tri) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z h) (tie_refl x) (tie_refl x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yzy_xxz_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y h)))
    (tie_cong (tie_refl x) (collapse_yzy_xxz_11 (tri := tri) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z h) (tie_refl y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzy ~ xxz` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzy_xxz (h : R (tri y z y) (tri x x z)) :
    R x
      y :=
  (tie_pbF_x (collapse_yzy_xxz_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yzz ~ yyx` -/
theorem collapse_yzz_yyx_1 (h : R (tri y z z) (tri y y x)) :
    R (tri y z z)
      (tri y y x) :=
  h

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yzzxx ~ xxxzz` -/
theorem collapse_yzz_yyx_2 (h : R (tri y z z) (tri y y x)) :
    R (tri y z (tri z x x))
      (tri x x (tri x z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)))))

include tie_refl tie_cong in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `xxyzz ~ xxyyx` -/
theorem collapse_yzz_yyx_3 (h : R (tri y z z) (tri y y x)) :
    R (tri x x (tri y z z))
      (tri x x (tri y y x)) :=
  (tie_push tie_refl tie_cong (collapse_yzz_yyx_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `xxxzzxx ~ yzyyxxx` -/
theorem collapse_yzz_yyx_4 (h : R (tri y z z) (tri y y x)) :
    R (tri x x (tri x z (tri z x x)))
      (tri y z (tri y y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) x x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x (tri x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx x))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yyx_3 tie_refl tie_cong h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri x x (tri x x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `xxyyy ~ yzyyy` -/
theorem collapse_yzz_yyx_5 (h : R (tri y z z) (tri y y x)) :
    R (tri x x (tri y y y))
      (tri y z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x)))))))
    (tie_F_xyyy z))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yyx_1 h))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri y x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yzy ~ xxy` -/
theorem collapse_yzz_yyx_6 (h : R (tri y z z) (tri y y x)) :
    R (tri y z y)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)
    (tie_trans tie_refl tie_meet (collapse_yzz_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y))))))

include tie_refl tie_cong in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `zzyzz ~ zzyyx` -/
theorem collapse_yzz_yyx_7 (h : R (tri y z z) (tri y y x)) :
    R (tri z z (tri y z z))
      (tri z z (tri y y x)) :=
  (tie_push tie_refl tie_cong (collapse_yzz_yyx_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `xxyyxzz ~ xzzzzzz` -/
theorem collapse_yzz_yyx_8 (h : R (tri y z z) (tri y y x)) :
    R (tri x x (tri y y (tri x z z)))
      (tri x z (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_3 tie_refl tie_cong h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri x z z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z z z x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y z z x z)))))))
    (tie_trans tie_refl tie_meet (tie_F_xzzz (tri y x z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z (tri y z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z z y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_yyx_7 tie_refl tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y z y x z))))))
    (tie_back tie_refl tie_meet (tie_F_xzzz (tri z z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yyxzx ~ yyzzz` -/
theorem collapse_yzz_yyx_9 (h : R (tri y z z) (tri y y x)) :
    R (tri y y (tri x z x))
      (tri y y (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_1 h) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `zzz ~ xzx` -/
theorem collapse_yzz_yyx_10 (h : R (tri y z z) (tri y y x)) :
    R (tri z z z)
      (tri x z x) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzz_yyx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yyxzx ~ yyyxz` -/
theorem collapse_yzz_yyx_11 (h : R (tri y z z) (tri y y x)) :
    R (tri y y (tri x z x))
      (tri y y (tri y x z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_1 h) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_yyx_1 h) (tie_refl z))
    (tie_N23_y y y x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yxz ~ xzx` -/
theorem collapse_yzz_yyx_12 (h : R (tri y z z) (tri y y x)) :
    R (tri y x z)
      (tri x z x) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzz_yyx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yyyxx ~ yyzzx` -/
theorem collapse_yzz_yyx_13 (h : R (tri y z z) (tri y y x)) :
    R (tri y y (tri y x x))
      (tri y y (tri z z x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_yyx_1 h) (tie_refl x))
    (tie_N23_y y y x x))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_y in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `zzx ~ yxx` -/
theorem collapse_yzz_yyx_14 (h : R (tri y z z) (tri y y x)) :
    R (tri z z x)
      (tri y x x) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzz_yyx_13 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yyyxy ~ yyzzy` -/
theorem collapse_yzz_yyx_15 (h : R (tri y z z) (tri y y x)) :
    R (tri y y (tri y x y))
      (tri y y (tri z z y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_yyx_1 h) (tie_refl y))
    (tie_N23_y y y x y))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_y in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `zzy ~ yxy` -/
theorem collapse_yzz_yyx_16 (h : R (tri y z z) (tri y y x)) :
    R (tri z z y)
      (tri y x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzz_yyx_15 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))

include tie_refl tie_cong in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yzyzz ~ yzyyx` -/
theorem collapse_yzz_yyx_17 (h : R (tri y z z) (tri y y x)) :
    R (tri y z (tri y z z))
      (tri y z (tri y y x)) :=
  (tie_push tie_refl tie_cong (collapse_yzz_yyx_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yzzxz ~ yyxxz` -/
theorem collapse_yzz_yyx_18 (h : R (tri y z z) (tri y y x)) :
    R (tri y z (tri z x z))
      (tri y y (tri x x z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_1 h) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)))

include tie_refl tie_cong in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `xyyzz ~ xyyyx` -/
theorem collapse_yzz_yyx_19 (h : R (tri y z z) (tri y y x)) :
    R (tri x y (tri y z z))
      (tri x y (tri y y x)) :=
  (tie_push tie_refl tie_cong (collapse_yzz_yyx_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `zzzxzxx ~ zzzyyxx` -/
theorem collapse_yzz_yyx_20 (h : R (tri y z z) (tri y y x)) :
    R (tri z z (tri z x (tri z x x)))
      (tri z z (tri z y (tri y x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) z z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri z z x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_17 tie_refl tie_cong h) (tie_refl z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y x)) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) y z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri x z x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (collapse_yzz_yyx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yyx_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z h))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y x z))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_yyx_19 tie_refl tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri y y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x y)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z (tri x x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_yzzz x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_F_xzzz (tri y x x))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `xxxyyxx ~ zyyxxxx` -/
theorem collapse_yzz_yyx_21 (h : R (tri y z z) (tri y y x)) :
    R (tri x x (tri x y (tri y x x)))
      (tri z y (tri y x (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_yyx_3 tie_refl tie_cong h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x y x x))))))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri z z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx x)))))

include tie_refl tie_meet tie_cong tie_F_zyyy in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `zyyzz ~ yyyxx` -/
theorem collapse_yzz_yyx_22 (h : R (tri y z z) (tri y y x)) :
    R (tri z y (tri y z z))
      (tri y y (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yyx_1 h))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `xxxyzzz ~ xxzzzzz` -/
theorem collapse_yzz_yyx_23 (h : R (tri y z z) (tri y y x)) :
    R (tri x x (tri x y (tri z z z)))
      (tri x x (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri x x x)))))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yyx_22 tie_refl tie_meet tie_cong tie_F_zyyy h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z z z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y z z z z))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `xyyyyxx ~ yyxzxxx` -/
theorem collapse_yzz_yyx_24 (h : R (tri y z z) (tri y y x)) :
    R (tri x y (tri y y (tri y x x)))
      (tri y y (tri x z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (collapse_yzz_yyx_13 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y z x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x)))))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x (tri x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl x) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z x y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z x y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x x y)))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri x z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) z x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri x x (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_yzz_yyx_25 (h : R (tri y z z) (tri y y x)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (collapse_yzz_yyx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y x)))
    (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri x z z)))
    (tie_trans tie_refl tie_meet (collapse_yzz_yyx_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z z z))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yyx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbF_y tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbF_y tie_pbB_x h) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yyx_14 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_y h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_16 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_y h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yyx_14 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_y h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_yyx_1 h) (tie_refl z))
    (tie_N23_y z y x z)))
    (tie_push tie_refl tie_cong (collapse_yzz_yyx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbF_y tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_yyx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbF_y tie_pbB_x h) (tie_refl x))
    (tie_N23_z z x x x)))
    (tie_pbF_z (collapse_yzz_yyx_20 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (collapse_yzz_yyx_21 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) x x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_14 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_y h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yyx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbF_y tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_yzz_yyx_23 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z z z)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx z))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_yyx_14 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_y h) (tie_refl x))
    (tie_N23_x z y x x))))
    (tie_back tie_refl tie_meet (tie_F_yzzz x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yyx_1 h) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y x x)))
    (tie_trans tie_refl tie_meet (collapse_yzz_yyx_24 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_F_xyyy y)
    (tie_push tie_refl tie_cong (collapse_yzz_yyx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yzz_yyx_26 (h : R (tri y z z) (tri y y x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_yzz_yyx_25 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ yyx` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzz_yyx (h : R (tri y z z) (tri y y x)) :
    R x
      y :=
  (tie_pbF_x (collapse_yzz_yyx_26 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `yzz ~ yxy` -/
theorem collapse_yzz_yxy_1 (h : R (tri y z z) (tri y x y)) :
    R (tri y z z)
      (tri y x y) :=
  h

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `xxyyy ~ zyyyy` -/
theorem collapse_yzz_yxy_2 (h : R (tri y z z) (tri y x y)) :
    R (tri x x (tri y y y))
      (tri z y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x)))))))
    (tie_F_xyyy z))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yxy_1 h))
    (tie_back tie_refl tie_meet (tie_F_zyyy y))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `zyy ~ xxy` -/
theorem collapse_yzz_yxy_3 (h : R (tri y z z) (tri y x y)) :
    R (tri z y y)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)
    (tie_trans tie_refl tie_meet (collapse_yzz_yxy_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `yyxyy ~ yyzzy` -/
theorem collapse_yzz_yxy_4 (h : R (tri y z z) (tri y x y)) :
    R (tri y y (tri x y y))
      (tri y y (tri z z y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_yxy_1 h) (tie_refl y))
    (tie_N23_x y y y y))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `zzy ~ xyy` -/
theorem collapse_yzz_yxy_5 (h : R (tri y z z) (tri y x y)) :
    R (tri z z y)
      (tri x y y) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzz_yxy_4 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `yyxyx ~ yyzzx` -/
theorem collapse_yzz_yxy_6 (h : R (tri y z z) (tri y x y)) :
    R (tri y y (tri x y x))
      (tri y y (tri z z x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_yxy_1 h) (tie_refl x))
    (tie_N23_x y y y x))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `zzx ~ xyx` -/
theorem collapse_yzz_yxy_7 (h : R (tri y z z) (tri y x y)) :
    R (tri z z x)
      (tri x y x) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzz_yxy_6 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))

include tie_refl tie_cong in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `xxyzz ~ xxyxy` -/
theorem collapse_yzz_yxy_8 (h : R (tri y z z) (tri y x y)) :
    R (tri x x (tri y z z))
      (tri x x (tri y x y)) :=
  (tie_push tie_refl tie_cong (collapse_yzz_yxy_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `zxzzxxx ~ zyyzxxx` -/
theorem collapse_yzz_yxy_9 (h : R (tri y z z) (tri y x y)) :
    R (tri z x (tri z z (tri x x x)))
      (tri z y (tri y z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) x x (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x z)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x (tri z z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) z x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x y y))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x y z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_yxy_8 tie_refl tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x y y y))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z z y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) x x (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y y)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y (tri y z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) z x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z (tri x x (tri x x x))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `yyxyz ~ yyzzz` -/
theorem collapse_yzz_yxy_10 (h : R (tri y z z) (tri y x y)) :
    R (tri y y (tri x y z))
      (tri y y (tri z z z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_yxy_1 h) (tie_refl z))
    (tie_N23_x y y y z))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `zzz ~ xyz` -/
theorem collapse_yzz_yxy_11 (h : R (tri y z z) (tri y x y)) :
    R (tri z z z)
      (tri x y z) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzz_yxy_10 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `zyzzx ~ zyxyx` -/
theorem collapse_yzz_yxy_12 (h : R (tri y z z) (tri y x y)) :
    R (tri z y (tri z z x))
      (tri z y (tri x y x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_yxy_1 h) (tie_refl x))
    (tie_N23_x z y y x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `xyxyzzz ~ xzzyzzz` -/
theorem collapse_yzz_yxy_13 (h : R (tri y z z) (tri y x y)) :
    R (tri x y (tri x y (tri z z z)))
      (tri x z (tri z y (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z y x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xzzz (tri x y x))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yxy_12 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri z z x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri z y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) y z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z z)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z z x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z z (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z z (tri x x x)))))))))))))

include tie_refl tie_cong in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `zyyzz ~ zyyxy` -/
theorem collapse_yzz_yxy_14 (h : R (tri y z z) (tri y x y)) :
    R (tri z y (tri y z z))
      (tri z y (tri y x y)) :=
  (tie_push tie_refl tie_cong (collapse_yzz_yxy_1 h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `xxyxzzz ~ xxzzzzz` -/
theorem collapse_yzz_yxy_15 (h : R (tri y z z) (tri y x y)) :
    R (tri x x (tri y x (tri z z z)))
      (tri x x (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri y x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) x z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x y)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z (tri y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y z z x y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xzzz (tri y x y))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yxy_14 tie_refl tie_cong h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z z z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y z z z z)))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `yzzxx ~ yxyxx` -/
theorem collapse_yzz_yxy_16 (h : R (tri y z z) (tri y x y)) :
    R (tri y z (tri z x x))
      (tri y x (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yxy_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `xxxzzxz ~ xxxzzyy` -/
theorem collapse_yzz_yxy_17 (h : R (tri y z z) (tri y x y)) :
    R (tri x x (tri x z (tri z x z)))
      (tri x x (tri x z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x x z))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri x y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) y x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri x x (tri x x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_yxy_16 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x y x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x x (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y z)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri z z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) z x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `xxxyy ~ xxyyy` -/
theorem collapse_yzz_yxy_18 (h : R (tri y z z) (tri y x y)) :
    R (tri x x (tri x y y))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_yxy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h) (tie_refl y))
    (tie_N23_x x x y y))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yxy_5 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_yxy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h) (tie_refl x))
    (tie_N23_x z x y x)))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_yxy_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x x x)))
    (tie_trans tie_refl tie_meet (collapse_yzz_yxy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yxy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_yxy_11 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl x))
    (tie_N23_y x x z x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_yxy_1 h) (tie_refl z))
    (tie_N23_x x y y z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_yzz_yxy_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri z z z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_yxy_5 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl z))
    (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_yxy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri z x x))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_yxy_5 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl y))
    (tie_N23_y z x y y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x))))))))
    (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_yzz_yxy_15 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z z z))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_yxy_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl z))
    (tie_N23_y x x x z))))
    (tie_trans tie_refl tie_meet (tie_pbF_x (collapse_yzz_yxy_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_yxy_5 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_y h) (tie_refl y))
    (tie_N23_y x x y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yzz_yxy_19 (h : R (tri y z z) (tri y x y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)
    (tie_trans tie_refl tie_meet (collapse_yzz_yxy_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ yxy` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzz_yxy (h : R (tri y z z) (tri y x y)) :
    R x
      y :=
  (tie_pbF_x (collapse_yzz_yxy_19 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `yzz ~ zyz` of `nine_apart`: `zyz ~ yzz` -/
theorem collapse_yzz_zyz_1 (h : R (tri y z z) (tri z y z)) :
    R (tri z y z)
      (tri y z z) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ zyz` of `nine_apart`: `zzyzz ~ zzzzx` -/
theorem collapse_yzz_zyz_2 (h : R (tri y z z) (tri z y z)) :
    R (tri z z (tri y z z))
      (tri z z (tri z z x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_zyz_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_z z y z z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri x x x))))))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz in
/-- the cube law with the pair `yzz ~ zyz` of `nine_apart`: `xzzzz ~ yzzzz` -/
theorem collapse_yzz_zyz_3 (h : R (tri y z z) (tri z y z)) :
    R (tri x z (tri z z z))
      (tri y z (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xzzz z)
    (tie_push tie_refl tie_cong (collapse_yzz_zyz_1 tie_refl tie_meet h)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_zyz_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_z z y z z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_zyz_1 tie_refl tie_meet h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z)))))

include tie_refl tie_meet tie_cong tie_F_xzzz in
/-- the cube law with the pair `yzz ~ zyz` of `nine_apart`: `xzzzz ~ zzyzz` -/
theorem collapse_yzz_zyz_4 (h : R (tri y z z) (tri z y z)) :
    R (tri x z (tri z z z))
      (tri z z (tri y z z)) :=
  (tie_trans tie_refl tie_meet (tie_F_xzzz z)
    (tie_push tie_refl tie_cong (collapse_yzz_zyz_1 tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyz` of `nine_apart`: `zzx ~ zzy` -/
theorem collapse_yzz_zyz_5 (h : R (tri y z z) (tri z y z)) :
    R (tri z z x)
      (tri z z y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yzz_zyz_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)
    (tie_trans tie_refl tie_meet (collapse_yzz_zyz_3 tie_refl tie_meet tie_cong tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z))))))
    (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)
    (tie_trans tie_refl tie_meet (collapse_yzz_zyz_4 tie_refl tie_meet tie_cong tie_F_xzzz h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyz` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzz_zyz (h : R (tri y z z) (tri z y z)) :
    R x
      y :=
  (tie_pbF_z (collapse_yzz_zyz_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `zyy ~ yzz` -/
theorem collapse_yzz_zyy_1 (h : R (tri y z z) (tri z y y)) :
    R (tri z y y)
      (tri y z z) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `yyzyy ~ xxyyy` -/
theorem collapse_yzz_zyy_2 (h : R (tri y z z) (tri z y y)) :
    R (tri y y (tri z y y))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_zyy_1 tie_refl tie_meet h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy z))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x))))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `yzyyx ~ yyzzx` -/
theorem collapse_yzz_zyy_3 (h : R (tri y z z) (tri z y y)) :
    R (tri y z (tri y y x))
      (tri y y (tri z z x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_zyy_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_z y y z x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `xxxyyyy ~ yxxzyyy` -/
theorem collapse_yzz_zyy_4 (h : R (tri y z z) (tri z y y)) :
    R (tri x x (tri x y (tri y y y)))
      (tri y x (tri x z (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri z y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y y z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_zyy_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x y y y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri y z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) z y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri y y (tri y x x))))))))))
    (tie_F_xyyy (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_zyy_3 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y z x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri y y (tri y x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `xxzzz ~ zzyzz` -/
theorem collapse_yzz_zyy_5 (h : R (tri y z z) (tri z y y)) :
    R (tri x x (tri z z z))
      (tri z z (tri y z z)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x)))))))
    (tie_trans tie_refl tie_meet (tie_F_xzzz y)
    (tie_push tie_refl tie_cong (collapse_yzz_zyy_1 tie_refl tie_meet h))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `zzy ~ xxz` -/
theorem collapse_yzz_zyy_6 (h : R (tri y z z) (tri z y y)) :
    R (tri z z y)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)
    (tie_trans tie_refl tie_meet (collapse_yzz_zyy_5 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `xxxyy ~ yzzyy` -/
theorem collapse_yzz_zyy_7 (h : R (tri y z z) (tri z y y)) :
    R (tri x x (tri x y y))
      (tri y z (tri z y y)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yzz_zyy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri y y y)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_zyy_6 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x tie_pbB_z h) (tie_refl y))
    (tie_N23_x y x z y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `zzyyz ~ zzzzx` -/
theorem collapse_yzz_zyy_8 (h : R (tri y z z) (tri z y y)) :
    R (tri z z (tri y y z))
      (tri z z (tri z z x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_zyy_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_z z y z z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri x x x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `zzx ~ xxy` -/
theorem collapse_yzz_zyy_9 (h : R (tri y z z) (tri z y y)) :
    R (tri z z x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yzz_zyy_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (collapse_yzz_zyy_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y)))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `yyz ~ xxy` -/
theorem collapse_yzz_zyy_10 (h : R (tri y z z) (tri z y y)) :
    R (tri y y z)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (collapse_yzz_zyy_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `yyyyx ~ yyzzy` -/
theorem collapse_yzz_zyy_11 (h : R (tri y z z) (tri z y y)) :
    R (tri y y (tri y y x))
      (tri y y (tri z z y)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri y x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_z y y z y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `yyx ~ xxz` -/
theorem collapse_yzz_zyy_12 (h : R (tri y z z) (tri z y y)) :
    R (tri y y x)
      (tri x x z) :=
  (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_yzz_zyy_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)
    (tie_trans tie_refl tie_meet (collapse_yzz_zyy_5 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `zzxyy ~ zzyzz` -/
theorem collapse_yzz_zyy_13 (h : R (tri y z z) (tri z y y)) :
    R (tri z z (tri x y y))
      (tri z z (tri y z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_zyy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_zyy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x tie_pbB_y h))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_zyy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_zyy_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_z x y z x))))
    (tie_push tie_refl tie_cong (collapse_yzz_zyy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_zyy_6 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x tie_pbB_z h)))
    (tie_trans tie_refl tie_meet (tie_F_xzzz y)
    (tie_push tie_refl tie_cong (collapse_yzz_zyy_1 tie_refl tie_meet h))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `xxyyy ~ xyyyy` -/
theorem collapse_yzz_zyy_14 (h : R (tri y z z) (tri z y y)) :
    R (tri x x (tri y y y))
      (tri x y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_zyy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x tie_pbB_y h))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_zyy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_zyy_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_z x y z x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_zyy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_zyy_6 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x tie_pbB_z h))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xzzz y)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_zyy_6 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x tie_pbB_z h) (tie_refl y))
    (tie_N23_x z x z y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yzz_zyy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h) (tie_refl y))
    (tie_N23_x z x z y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_zyy_1 tie_refl tie_meet h) (tie_refl x) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_zyy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h) (tie_refl y))
    (tie_N23_x y x y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_zyy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x tie_pbB_y h) (tie_refl y))
    (tie_N23_x y x y y))))
    (tie_back tie_refl tie_meet (tie_F_xyyy y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yzz_zyy_15 (h : R (tri y z z) (tri z y y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)
    (tie_trans tie_refl tie_meet (collapse_yzz_zyy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_y tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yzz_zyy_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h)))
    (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)
    (tie_trans tie_refl tie_meet (collapse_yzz_zyy_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yzz ~ zyy` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzz_zyy (h : R (tri y z z) (tri z y y)) :
    R x
      y :=
  (tie_pbF_x (collapse_yzz_zyy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `yzz ~ xxz` -/
theorem collapse_yzz_xxz_1 (h : R (tri y z z) (tri x x z)) :
    R (tri y z z)
      (tri x x z) :=
  h

include tie_refl tie_cong in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `xxyzz ~ xxxxz` -/
theorem collapse_yzz_xxz_2 (h : R (tri y z z) (tri x x z)) :
    R (tri x x (tri y z z))
      (tri x x (tri x x z)) :=
  (tie_push tie_refl tie_cong (collapse_yzz_xxz_1 h))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `yzzzz ~ xxzzz` -/
theorem collapse_yzz_xxz_3 (h : R (tri y z z) (tri x x z)) :
    R (tri y z (tri z z z))
      (tri x x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_xxz_1 h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `xyzzz ~ xxxzz` -/
theorem collapse_yzz_xxz_4 (h : R (tri y z z) (tri x x z)) :
    R (tri x y (tri z z z))
      (tri x x (tri x z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_xxz_1 h) (tie_refl z))
    (tie_N23_x x x z z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `xxxxxzz ~ xxxzyzz` -/
theorem collapse_yzz_xxz_5 (h : R (tri y z z) (tri x x z)) :
    R (tri x x (tri x x (tri x z z)))
      (tri x x (tri x z (tri y z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yzz_xxz_2 tie_refl tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz x))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z)) (tie_refl y) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) z y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_xxz_3 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl y) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z y x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z z (tri z z (tri x x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_xxz_4 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y z z))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `yyxxxyx ~ yyxxxzy` -/
theorem collapse_yzz_xxz_6 (h : R (tri y z z) (tri x x z)) :
    R (tri y y (tri x x (tri x y x)))
      (tri y y (tri x x (tri x z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl y) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_xxz_4 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl y) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z (tri x x x)))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_xxz_4 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y)))))))))

include tie_refl tie_meet tie_cong tie_F_yxxx in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `xxxzz ~ yxyzz` -/
theorem collapse_yzz_xxz_7 (h : R (tri y z z) (tri x x z)) :
    R (tri x x (tri x z z))
      (tri y x (tri y z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_xxz_1 h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_pbB_z in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `yxy ~ xxx` -/
theorem collapse_yzz_xxz_8 (h : R (tri y z z) (tri x x z)) :
    R (tri y x y)
      (tri x x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)
    (tie_trans tie_refl tie_meet (collapse_yzz_xxz_7 tie_refl tie_meet tie_cong tie_F_yxxx h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z z))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `zzyyyxy ~ zzzxyxy` -/
theorem collapse_yzz_xxz_9 (h : R (tri y z z) (tri x x z)) :
    R (tri z z (tri y y (tri y x y)))
      (tri z z (tri z x (tri y x y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x y y x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y x y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri z z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z y z z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_xxz_4 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))))
    (tie_push tie_refl tie_cong (tie_F_yzzz y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y z z x y)))))
    (tie_F_yzzz (tri y x y)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `yxxzz ~ yyzzz` -/
theorem collapse_yzz_xxz_10 (h : R (tri y z z) (tri x x z)) :
    R (tri y x (tri x z z))
      (tri y y (tri z z z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_xxz_1 h) (tie_refl z))
    (tie_N23_x y x z z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_pbB_z in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `yyz ~ yxx` -/
theorem collapse_yzz_xxz_11 (h : R (tri y z z) (tri x x z)) :
    R (tri y y z)
      (tri y x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)
    (tie_trans tie_refl tie_meet (collapse_yzz_xxz_10 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `xyyyxxx ~ yyzxxxx` -/
theorem collapse_yzz_xxz_12 (h : R (tri y z z) (tri x x z)) :
    R (tri x y (tri y y (tri x x x)))
      (tri y y (tri z x (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_xxz_4 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z (tri x x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl y) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_xxz_4 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl y) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_yzz_xxz_13 (h : R (tri y z z) (tri x x z)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x z z)))
    (tie_trans tie_refl tie_meet (collapse_yzz_xxz_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y z z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yzz_xxz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_F_zxxx x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_xxz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_pbB_z h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yzz_xxz_9 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz h)))
    (tie_push tie_refl tie_cong (collapse_yzz_xxz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_pbB_z h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yzz_xxz_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_pbB_z h) (tie_refl x))
    (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy x))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))
    (tie_trans tie_refl tie_meet (collapse_yzz_xxz_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_xxz_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_pbB_z h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yzz_xxz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_pbB_z h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yzz_xxz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_pbB_z h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yzz_xxz_14 (h : R (tri y z z) (tri x x z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_yzz_xxz_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yzz ~ xxz` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzz_xxz (h : R (tri y z z) (tri x x z)) :
    R x
      y :=
  (tie_pbF_x (collapse_yzz_xxz_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `yzz ~ xzz` of `nine_apart`: `xzz ~ yzz` -/
theorem collapse_yzz_xzz_1 (h : R (tri y z z) (tri x z z)) :
    R (tri x z z)
      (tri y z z) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_pbB_z in
/-- the cube law with the pair `yzz ~ xzz` of `nine_apart` ties `x` and `y` -/
theorem collapse_yzz_xzz (h : R (tri y z z) (tri x z z)) :
    R x
      y :=
  (tie_pbB_z (collapse_yzz_xzz_1 tie_refl tie_meet h))

/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `zzx ~ yxy` -/
theorem collapse_zzx_yxy_1 (h : R (tri z z x) (tri y x y)) :
    R (tri z z x)
      (tri y x y) :=
  h

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `yxyxx ~ xxxyy` -/
theorem collapse_zzx_yxy_2 (h : R (tri z z x) (tri y x y)) :
    R (tri y x (tri y x x))
      (tri x x (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_yxy_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `xxxzzyy ~ zyzzyyy` -/
theorem collapse_zzx_yxy_3 (h : R (tri z z x) (tri y x y)) :
    R (tri x x (tri x z (tri z y y)))
      (tri z y (tri z z (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_yxy_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y z) y y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y (tri z y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y z) y y (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y z)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y (tri z z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y z) z y (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri y y (tri y x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `zyxyx ~ yyzzz` -/
theorem collapse_zzx_yxy_4 (h : R (tri z z x) (tri y x y)) :
    R (tri z y (tri x y x))
      (tri y y (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zzx_yxy_1 h) (tie_refl x))
    (tie_N23_x z y y x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `xzzxz ~ xyxyz` -/
theorem collapse_zzx_yxy_5 (h : R (tri z z x) (tri y x y)) :
    R (tri x z (tri z x z))
      (tri x y (tri x y z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zzx_yxy_1 h) (tie_refl z))
    (tie_N23_x x y y z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `zzyyzzz ~ zzzyzzy` -/
theorem collapse_zzx_yxy_6 (h : R (tri z z x) (tri y x y)) :
    R (tri z z (tri y y (tri z z z)))
      (tri z z (tri z y (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_yxy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_F_xzzz (tri x y x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z y x))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_yxy_5 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z z)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri z x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) x z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z z)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z z y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z z (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z z (tri y x x)))))))))
    (tie_F_xzzz (tri z z y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `yyxxx ~ zzzxx` -/
theorem collapse_zzx_yxy_7 (h : R (tri z z x) (tri y x y)) :
    R (tri y y (tri x x x))
      (tri z z (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z y y)))
    (tie_trans tie_refl tie_meet (collapse_zzx_yxy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri y y y)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zzx_yxy_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))
    (tie_F_yzzz x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `yyxxx ~ yyzzz` -/
theorem collapse_zzx_yxy_8 (h : R (tri z z x) (tri y x y)) :
    R (tri y y (tri x x x))
      (tri y y (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z y y)))
    (tie_trans tie_refl tie_meet (collapse_zzx_yxy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri y y y)))))))
    (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zzx_yxy_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `xxxzz ~ yyzzz` -/
theorem collapse_zzx_yxy_9 (h : R (tri z z x) (tri y x y)) :
    R (tri x x (tri x z z))
      (tri y y (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z y y)))
    (tie_trans tie_refl tie_meet (collapse_zzx_yxy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri y y y)))))))
    (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zzx_yxy_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `yyx ~ yyz` -/
theorem collapse_zzx_yxy_10 (h : R (tri z z x) (tri y x y)) :
    R (tri y y x)
      (tri y y z) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)
    (tie_trans tie_refl tie_meet (collapse_zzx_yxy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z x x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zzx_yxy_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h)))
    (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)
    (tie_trans tie_refl tie_meet (collapse_zzx_yxy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `z ~ x` -/
theorem collapse_zzx_yxy_11 (h : R (tri z z x) (tri y x y)) :
    R z
      x :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zzx_yxy_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `zzxyy ~ yxyyy` -/
theorem collapse_zzx_yxy_12 (h : R (tri z z x) (tri y x y)) :
    R (tri z z (tri x y y))
      (tri y x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_yxy_1 h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `yyxxxzz ~ yyyxyzy` -/
theorem collapse_zzx_yxy_13 (h : R (tri z z x) (tri y x y)) :
    R (tri y y (tri x x (tri x z z)))
      (tri y y (tri y x (tri y z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y z z y y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yzzz (tri y y y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y z x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zzx_yxy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri y y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x y y y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy y))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri y z y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `zzxzy ~ zzzxx` -/
theorem collapse_zzx_yxy_14 (h : R (tri z z x) (tri y x y)) :
    R (tri z z (tri x z y))
      (tri z z (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_yxy_1 h) (tie_refl z) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zzx_yxy_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h)))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z y y)))
    (tie_trans tie_refl tie_meet (collapse_zzx_yxy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri y y y)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zzx_yxy_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))
    (tie_F_yzzz x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zzx_yxy_15 (h : R (tri z z x) (tri y x y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (collapse_zzx_yxy_11 (tri := tri) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h) (tie_refl x) (tie_refl x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zzx_yxy_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h)))
    (tie_cong (tie_refl x) (collapse_zzx_yxy_11 (tri := tri) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h) (tie_refl y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ yxy` of `nine_apart` ties `x` and `y` -/
theorem collapse_zzx_yxy (h : R (tri z z x) (tri y x y)) :
    R x
      y :=
  (tie_pbF_x (collapse_zzx_yxy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `zzx ~ yxx` -/
theorem collapse_zzx_yxx_1 (h : R (tri z z x) (tri y x x)) :
    R (tri z z x)
      (tri y x x) :=
  h

include tie_refl tie_cong in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `xxzzx ~ xxyxx` -/
theorem collapse_zzx_yxx_2 (h : R (tri z z x) (tri y x x)) :
    R (tri x x (tri z z x))
      (tri x x (tri y x x)) :=
  (tie_push tie_refl tie_cong (collapse_zzx_yxx_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `xxxzx ~ xxxyy` -/
theorem collapse_zzx_yxx_3 (h : R (tri z z x) (tri y x x)) :
    R (tri x x (tri x z x))
      (tri x x (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_yxx_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `zzxxy ~ xxxzy` -/
theorem collapse_zzx_yxx_4 (h : R (tri z z x) (tri y x x)) :
    R (tri z z (tri x x y))
      (tri x x (tri x z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_yxx_1 h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `zzxxxxx ~ zzzxxyy` -/
theorem collapse_zzx_yxx_5 (h : R (tri z z x) (tri y x x)) :
    R (tri z z (tri x x (tri x x x)))
      (tri z z (tri z x (tri x y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_yxx_2 tie_refl tie_cong h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x z x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zzx_yxx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `xzx ~ xyy` -/
theorem collapse_zzx_yxx_6 (h : R (tri z z x) (tri y x x)) :
    R (tri x z x)
      (tri x y y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (tie_back tie_refl tie_meet (collapse_zzx_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `xxxyzxx ~ zxxzxxx` -/
theorem collapse_zzx_yxx_7 (h : R (tri z z x) (tri y x x)) :
    R (tri x x (tri x y (tri z x x)))
      (tri z x (tri x z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zzx_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x)))))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zzx_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x y y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z x z x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zzx_yxx_2 tie_refl tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x x y x y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x x)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x (tri x z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) z x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z (tri x x (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `yzyxx ~ xxxyz` -/
theorem collapse_zzx_yxx_8 (h : R (tri z z x) (tri y x x)) :
    R (tri y z (tri y x x))
      (tri x x (tri x y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_yxx_1 h)))
    (tie_F_yzzz x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zzx_yxx_1 h) (tie_refl x))
    (tie_N23_x z y x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `yyxxxxy ~ yyxxxyz` -/
theorem collapse_zzx_yxx_9 (h : R (tri z z x) (tri y x x)) :
    R (tri y y (tri x x (tri x x y)))
      (tri y y (tri x x (tri x y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x x y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zzx_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zzx_yxx_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x z x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x x (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y z)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri z y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) y x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_zzx_yxx_10 (h : R (tri z z x) (tri y x x)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_z (collapse_zzx_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_yxx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z x x)))
    (tie_trans tie_refl tie_meet (collapse_zzx_yxx_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zzx_yxx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbB_x h)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zzx_yxx_11 (h : R (tri z z x) (tri y x x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_zzx_yxx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zzx ~ yxx` of `nine_apart` ties `x` and `y` -/
theorem collapse_zzx_yxx (h : R (tri z z x) (tri y x x)) :
    R x
      y :=
  (tie_pbF_x (collapse_zzx_yxx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x h))

/-- the cube law with the pair `zzx ~ zzy` of `nine_apart`: `zzx ~ zzy` -/
theorem collapse_zzx_zzy_1 (h : R (tri z z x) (tri z z y)) :
    R (tri z z x)
      (tri z z y) :=
  h

include tie_pbF_z in
/-- the cube law with the pair `zzx ~ zzy` of `nine_apart` ties `x` and `y` -/
theorem collapse_zzx_zzy (h : R (tri z z x) (tri z z y)) :
    R x
      y :=
  (tie_pbF_z (collapse_zzx_zzy_1 h))

/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `zzx ~ zyy` -/
theorem collapse_zzx_zyy_1 (h : R (tri z z x) (tri z y y)) :
    R (tri z z x)
      (tri z y y) :=
  h

include tie_refl tie_cong in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `xxzzx ~ xxzyy` -/
theorem collapse_zzx_zyy_2 (h : R (tri z z x) (tri z y y)) :
    R (tri x x (tri z z x))
      (tri x x (tri z y y)) :=
  (tie_push tie_refl tie_cong (collapse_zzx_zyy_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `zyyxx ~ xxxyy` -/
theorem collapse_zzx_zyy_3 (h : R (tri z z x) (tri z y y)) :
    R (tri z y (tri y x x))
      (tri x x (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_zyy_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `xxxzzxx ~ yzyyxxx` -/
theorem collapse_zzx_zyy_4 (h : R (tri z z x) (tri z y y)) :
    R (tri x x (tri x z (tri z x x)))
      (tri y z (tri y y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zzx_zyy_2 tie_refl tie_cong h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x z y x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zzx_zyy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `yzzxy ~ yyyyx` -/
theorem collapse_zzx_zyy_5 (h : R (tri z z x) (tri z y y)) :
    R (tri y z (tri z x y))
      (tri y y (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zzx_zyy_1 h) (tie_refl y))
    (tie_N23_y y z y y)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri y x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `zzxyx ~ yxzzz` -/
theorem collapse_zzx_zyy_6 (h : R (tri z z x) (tri z y y)) :
    R (tri z z (tri x y x))
      (tri y x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_zyy_1 h) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zzx_zyy_1 h) (tie_refl y))
    (tie_N23_y z z y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz y))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri y x x)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `zzxxy ~ zyyxy` -/
theorem collapse_zzx_zyy_7 (h : R (tri z z x) (tri z y y)) :
    R (tri z z (tri x x y))
      (tri z y (tri y x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_zyy_1 h) (tie_refl x) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `xzzyy ~ xyzzz` -/
theorem collapse_zzx_zyy_8 (h : R (tri z z x) (tri z y y)) :
    R (tri x z (tri z y y))
      (tri x y (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_zyy_1 h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `yzzxx ~ yzyyx` -/
theorem collapse_zzx_zyy_9 (h : R (tri z z x) (tri z y y)) :
    R (tri y z (tri z x x))
      (tri y z (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zzx_zyy_1 h) (tie_refl x))
    (tie_N23_y y z y x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `yyyxyxx ~ yyyzyyx` -/
theorem collapse_zzx_zyy_10 (h : R (tri z z x) (tri z y y)) :
    R (tri y y (tri y x (tri y x x)))
      (tri y y (tri y z (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri y x x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zzx_zyy_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_zyy_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y (tri y x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y y) x z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y y)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y y) z z y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y y) z z (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z (tri z z (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x z z x y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_zyy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y h))
    (tie_back tie_refl tie_meet (tie_F_xzzz (tri y x y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y z z x y))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y z z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zzx_zyy_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbB_x h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y x x (tri z z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z y z z y))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) y y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri z y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) y y (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x z)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri z z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) z y (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y (tri y x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x))))))
    (tie_trans tie_refl tie_meet (tie_F_xyyy (tri z x x))
    (tie_push tie_refl tie_cong (collapse_zzx_zyy_9 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `zzxyx ~ zzyyy` -/
theorem collapse_zzx_zyy_11 (h : R (tri z z x) (tri z y y)) :
    R (tri z z (tri x y x))
      (tri z z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_zyy_1 h) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `yyy ~ xyx` -/
theorem collapse_zzx_zyy_12 (h : R (tri z z x) (tri z y y)) :
    R (tri y y y)
      (tri x y x) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zzx_zyy_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h)))

include tie_refl tie_cong in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `yyzzx ~ yyzyy` -/
theorem collapse_zzx_zyy_13 (h : R (tri z z x) (tri z y y)) :
    R (tri y y (tri z z x))
      (tri y y (tri z y y)) :=
  (tie_push tie_refl tie_cong (collapse_zzx_zyy_1 h))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `xxzyyyy ~ xyyyyyy` -/
theorem collapse_zzx_zyy_14 (h : R (tri z z x) (tri z y y)) :
    R (tri x x (tri z y (tri y y y)))
      (tri x y (tri y y (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z y y x y))))))
    (tie_trans tie_refl tie_meet (tie_F_xyyy (tri z x y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z y z x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zzx_zyy_13 tie_refl tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y y z y y)))))
    (tie_back tie_refl tie_meet (tie_F_xyyy (tri y y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `xxzzz ~ zyzzz` -/
theorem collapse_zzx_zyy_15 (h : R (tri z z x) (tri z y y)) :
    R (tri x x (tri z z z))
      (tri z y (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x)))))))
    (tie_F_xzzz y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_zyy_1 h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `zyz ~ xxz` -/
theorem collapse_zzx_zyy_16 (h : R (tri z z x) (tri z y y)) :
    R (tri z y z)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)
    (tie_trans tie_refl tie_meet (collapse_zzx_zyy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `xxxyyxx ~ zyzyyxx` -/
theorem collapse_zzx_zyy_17 (h : R (tri z z x) (tri z y y)) :
    R (tri x x (tri x y (tri y x x)))
      (tri z y (tri z y (tri y x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) x x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_zyy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h) (tie_refl x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx x))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_zyy_2 tie_refl tie_cong h))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_zyy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `zzyyx ~ zzzxx` -/
theorem collapse_zzx_zyy_18 (h : R (tri z z x) (tri z y y)) :
    R (tri z z (tri y y x))
      (tri z z (tri z x x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zzx_zyy_1 h) (tie_refl x))
    (tie_N23_y z z y x))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_z in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `zxx ~ yyx` -/
theorem collapse_zzx_zyy_19 (h : R (tri z z x) (tri z y y)) :
    R (tri z x x)
      (tri y y x) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zzx_zyy_18 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_zzx_zyy_20 (h : R (tri z z x) (tri z y y)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (collapse_zzx_zyy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zzx_zyy_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zzx_zyy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbF_z tie_pbB_x h) (tie_refl x))
    (tie_N23_y y x x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_zyy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbF_z tie_pbB_x h) (tie_refl y) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y x))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_zyy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbF_z tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) y y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_zzx_zyy_14 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y y))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_zyy_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (collapse_zzx_zyy_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y (tri y x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_zyy_19 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_z h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zzx_zyy_21 (h : R (tri z z x) (tri z y y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_zzx_zyy_20 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ zyy` of `nine_apart` ties `x` and `y` -/
theorem collapse_zzx_zyy (h : R (tri z z x) (tri z y y)) :
    R x
      y :=
  (tie_pbF_x (collapse_zzx_zyy_21 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `zzx ~ xxz` of `nine_apart`: `zzx ~ xxz` -/
theorem collapse_zzx_xxz_1 (h : R (tri z z x) (tri x x z)) :
    R (tri z z x)
      (tri x x z) :=
  h

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zzx ~ xxz` of `nine_apart`: `xxxyy ~ xxzxx` -/
theorem collapse_zzx_xxz_2 (h : R (tri z z x) (tri x x z)) :
    R (tri x x (tri x y y))
      (tri x x (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_xxz_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `zzx ~ xxz` of `nine_apart`: `zxx ~ xyy` -/
theorem collapse_zzx_xxz_3 (h : R (tri z z x) (tri x x z)) :
    R (tri z x x)
      (tri x y y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zzx_xxz_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz in
/-- the cube law with the pair `zzx ~ xxz` of `nine_apart`: `yzzzz ~ zxxzz` -/
theorem collapse_zzx_xxz_4 (h : R (tri z z x) (tri x x z)) :
    R (tri y z (tri z z z))
      (tri z x (tri x z z)) :=
  (tie_trans tie_refl tie_meet (tie_F_yzzz z)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zzx_xxz_1 h) (tie_refl z))
    (tie_N23_x z x z z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zzx ~ xxz` of `nine_apart`: `yzz ~ xyy` -/
theorem collapse_zzx_xxz_5 (h : R (tri z z x) (tri x x z)) :
    R (tri y z z)
      (tri x y y) :=
  (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z)
    (tie_trans tie_refl tie_meet (collapse_zzx_xxz_4 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z z)))))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zzx_xxz_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- the cube law with the pair `zzx ~ xxz` of `nine_apart`: `xzzxx ~ yxxxx` -/
theorem collapse_zzx_xxz_6 (h : R (tri z z x) (tri x x z)) :
    R (tri x z (tri z x x))
      (tri y x (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zzx_xxz_1 h) (tie_refl x))
    (tie_N23_x x x z x)))
    (tie_back tie_refl tie_meet (tie_F_yxxx x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x in
/-- the cube law with the pair `zzx ~ xxz` of `nine_apart`: `yxx ~ xzz` -/
theorem collapse_zzx_xxz_7 (h : R (tri z z x) (tri x x z)) :
    R (tri y x x)
      (tri x z z) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x x)
    (tie_trans tie_refl tie_meet (collapse_zzx_xxz_6 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zzx ~ xxz` of `nine_apart`: `xxxyy ~ zzzyy` -/
theorem collapse_zzx_xxz_8 (h : R (tri z z x) (tri x x z)) :
    R (tri x x (tri x y y))
      (tri z z (tri z y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_xxz_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl x) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_xxz_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_z h) (tie_refl x) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zzx_xxz_1 h) (tie_refl y))
    (tie_N23_x y x z y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_xxz_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)))
    (tie_F_xzzz y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zzx ~ xxz` of `nine_apart`: `xxxxy ~ xxzzz` -/
theorem collapse_zzx_xxz_9 (h : R (tri z z x) (tri x x z)) :
    R (tri x x (tri x x y))
      (tri x x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zzx_xxz_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl x))
    (tie_N23_y x x y x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zzx_xxz_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_z h) (tie_refl x))
    (tie_N23_y x x y x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zzx_xxz_1 h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zzx_xxz_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl z))
    (tie_N23_z x x z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ xxz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zzx_xxz_10 (h : R (tri z z x) (tri x x z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)
    (tie_trans tie_refl tie_meet (collapse_zzx_xxz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z y y)))))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zzx_xxz_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_z h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zzx ~ xxz` of `nine_apart` ties `x` and `y` -/
theorem collapse_zzx_xxz (h : R (tri z z x) (tri x x z)) :
    R x
      y :=
  (tie_pbF_x (collapse_zzx_xxz_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `zzx ~ xzx` of `nine_apart`: `zzx ~ xzx` -/
theorem collapse_zzx_xzx_1 (h : R (tri z z x) (tri x z x)) :
    R (tri z z x)
      (tri x z x) :=
  h

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zzx ~ xzx` of `nine_apart`: `xxxyy ~ xxxxy` -/
theorem collapse_zzx_xzx_2 (h : R (tri z z x) (tri x z x)) :
    R (tri x x (tri x y y))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zzx_xzx_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zzx ~ xzx` of `nine_apart`: `xxxxxyy ~ xxxxyyy` -/
theorem collapse_zzx_xzx_3 (h : R (tri z z x) (tri x z x)) :
    R (tri x x (tri x x (tri x y y)))
      (tri x x (tri x x (tri y y y))) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zzx_xzx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zzx ~ xzx` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_zzx_xzx_4 (h : R (tri z z x) (tri x z x)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x y y)))
    (tie_trans tie_refl tie_meet (collapse_zzx_xzx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zzx ~ xzx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zzx_xzx_5 (h : R (tri z z x) (tri x z x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_zzx_xzx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zzx ~ xzx` of `nine_apart` ties `x` and `y` -/
theorem collapse_zzx_xzx (h : R (tri z z x) (tri x z x)) :
    R x
      y :=
  (tie_pbF_x (collapse_zzx_xzx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y h))

/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `zxz ~ yyx` -/
theorem collapse_zxz_yyx_1 (h : R (tri z x z) (tri y y x)) :
    R (tri z x z)
      (tri y y x) :=
  h

include tie_refl tie_cong in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `xxzxz ~ xxyyx` -/
theorem collapse_zxz_yyx_2 (h : R (tri z x z) (tri y y x)) :
    R (tri x x (tri z x z))
      (tri x x (tri y y x)) :=
  (tie_push tie_refl tie_cong (collapse_zxz_yyx_1 h))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `xxxyyxx ~ yxyxxxx` -/
theorem collapse_zxz_yyx_3 (h : R (tri z x z) (tri y y x)) :
    R (tri x x (tri x y (tri y x x)))
      (tri y x (tri y x (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x z z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxz_yyx_2 tie_refl tie_cong h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x y x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x z x)))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `yxyxx ~ zzxxx` -/
theorem collapse_zxz_yyx_4 (h : R (tri z x z) (tri y y x)) :
    R (tri y x (tri y x x))
      (tri z z (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (collapse_zxz_yyx_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) x x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `zxzxx ~ xxxzz` -/
theorem collapse_zxz_yyx_5 (h : R (tri z x z) (tri y y x)) :
    R (tri z x (tri z x x))
      (tri x x (tri x z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxz_yyx_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `xxxyyzz ~ yzyyzzz` -/
theorem collapse_zxz_yyx_6 (h : R (tri z x z) (tri y y x)) :
    R (tri x x (tri x y (tri y z z)))
      (tri y z (tri y y (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y z z)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxz_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z (tri y y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) y z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z y)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) z z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) z z (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri z z (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `yzxzx ~ yyyxx` -/
theorem collapse_zxz_yyx_7 (h : R (tri z x z) (tri y y x)) :
    R (tri y z (tri x z x))
      (tri y y (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxz_yyx_1 h) (tie_refl x))
    (tie_N23_y y y x x)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `xzxzy ~ xyyxy` -/
theorem collapse_zxz_yyx_8 (h : R (tri z x z) (tri y y x)) :
    R (tri x z (tri x z y))
      (tri x y (tri y x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxz_yyx_1 h) (tie_refl y))
    (tie_N23_y x y x y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `yyyyyxx ~ yyyzyyz` -/
theorem collapse_zxz_yyx_9 (h : R (tri z x z) (tri y y x)) :
    R (tri y y (tri y y (tri y x x)))
      (tri y y (tri y z (tri y y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxz_yyx_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))
    (tie_back tie_refl tie_meet (tie_F_xyyy (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y z x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri y y (tri y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxz_yyx_8 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri y x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) x y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y (tri z x x)))))))))
    (tie_F_xyyy (tri y y z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `yxyxx ~ yyyxx` -/
theorem collapse_zxz_yyx_10 (h : R (tri z x z) (tri y y x)) :
    R (tri y x (tri y x x))
      (tri y y (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (collapse_zxz_yyx_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) x x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y z z)))
    (tie_trans tie_refl tie_meet (collapse_zxz_yyx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z z z)))))))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zxz_yyx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `zzxxx ~ zzyyy` -/
theorem collapse_zxz_yyx_11 (h : R (tri z x z) (tri y y x)) :
    R (tri z z (tri x x x))
      (tri z z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)))
    (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y z z)))
    (tie_trans tie_refl tie_meet (collapse_zxz_yyx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z z z)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zxz_yyx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `xxxyy ~ zzyyy` -/
theorem collapse_zxz_yyx_12 (h : R (tri z x z) (tri y y x)) :
    R (tri x x (tri x y y))
      (tri z z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y z z)))
    (tie_trans tie_refl tie_meet (collapse_zxz_yyx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z z z)))))))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zxz_yyx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart`: `zzx ~ zzy` -/
theorem collapse_zxz_yyx_13 (h : R (tri z x z) (tri y y x)) :
    R (tri z z x)
      (tri z z y) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)
    (tie_trans tie_refl tie_meet (collapse_zxz_yyx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)
    (tie_trans tie_refl tie_meet (collapse_zxz_yyx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxz_yyx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_z h)))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)
    (tie_trans tie_refl tie_meet (collapse_zxz_yyx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zxz ~ yyx` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxz_yyx (h : R (tri z x z) (tri y y x)) :
    R x
      y :=
  (tie_pbF_z (collapse_zxz_yyx_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `zxz ~ zyz` of `nine_apart`: `zyz ~ zxz` -/
theorem collapse_zxz_zyz_1 (h : R (tri z x z) (tri z y z)) :
    R (tri z y z)
      (tri z x z) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_F_xzzz tie_F_yzzz in
/-- the cube law with the pair `zxz ~ zyz` of `nine_apart`: `xzzzz ~ yzzzz` -/
theorem collapse_zxz_zyz_2 (h : R (tri z x z) (tri z y z)) :
    R (tri x z (tri z z z))
      (tri y z (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_F_xzzz z)
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxz_zyz_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_F_yzzz z))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- the cube law with the pair `zxz ~ zyz` of `nine_apart`: `xzz ~ yzz` -/
theorem collapse_zxz_zyz_3 (h : R (tri z x z) (tri z y z)) :
    R (tri x z z)
      (tri y z z) :=
  (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)
    (tie_trans tie_refl tie_meet (collapse_zxz_zyz_2 tie_refl tie_meet tie_cong tie_F_xzzz tie_F_yzzz h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z)))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- the cube law with the pair `zxz ~ zyz` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxz_zyz (h : R (tri z x z) (tri z y z)) :
    R x
      y :=
  (tie_pbB_z (collapse_zxz_zyz_3 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `zyy ~ zxz` -/
theorem collapse_zxz_zyy_1 (h : R (tri z x z) (tri z y y)) :
    R (tri z y y)
      (tri z x z) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `xxzzz ~ yzzzz` -/
theorem collapse_zxz_zyy_2 (h : R (tri z x z) (tri z y y)) :
    R (tri x x (tri z z z))
      (tri y z (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x)))))))
    (tie_F_xzzz y))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxz_zyy_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_F_yzzz z))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `yzz ~ xxz` -/
theorem collapse_zxz_zyy_3 (h : R (tri z x z) (tri z y y)) :
    R (tri y z z)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)
    (tie_trans tie_refl tie_meet (collapse_zxz_zyy_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `zzxzz ~ zzyyz` -/
theorem collapse_zxz_zyy_4 (h : R (tri z x z) (tri z y y)) :
    R (tri z z (tri x z z))
      (tri z z (tri y y z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxz_zyy_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_x z z z z))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `yyz ~ xzz` -/
theorem collapse_zxz_zyy_5 (h : R (tri z x z) (tri z y y)) :
    R (tri y y z)
      (tri x z z) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxz_zyy_4 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `zzxzx ~ zzyyx` -/
theorem collapse_zxz_zyy_6 (h : R (tri z x z) (tri z y y)) :
    R (tri z z (tri x z x))
      (tri z z (tri y y x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxz_zyy_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_x z z z x))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `yyx ~ xzx` -/
theorem collapse_zxz_zyy_7 (h : R (tri z x z) (tri z y y)) :
    R (tri y y x)
      (tri x z x) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxz_zyy_6 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `xxzyy ~ xxzxz` -/
theorem collapse_zxz_zyy_8 (h : R (tri z x z) (tri z y y)) :
    R (tri x x (tri z y y))
      (tri x x (tri z x z)) :=
  (tie_push tie_refl tie_cong (collapse_zxz_zyy_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `yxyyxxx ~ yzzyxxx` -/
theorem collapse_zxz_zyy_9 (h : R (tri z x z) (tri z y y)) :
    R (tri y x (tri y y (tri x x x)))
      (tri y z (tri z y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x z z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxz_zyy_8 tie_refl tie_meet tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x z z z))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) x x (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z z)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z (tri z y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) y x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y (tri x x (tri x x x))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `zzxzy ~ zzyyy` -/
theorem collapse_zxz_zyy_10 (h : R (tri z x z) (tri z y y)) :
    R (tri z z (tri x z y))
      (tri z z (tri y y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxz_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x z z z y))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `yyy ~ xzy` -/
theorem collapse_zxz_zyy_11 (h : R (tri z x z) (tri z y y)) :
    R (tri y y y)
      (tri x z y) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxz_zyy_10 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `xzxzy ~ xyyyx` -/
theorem collapse_zxz_zyy_12 (h : R (tri z x z) (tri z y y)) :
    R (tri x z (tri x z y))
      (tri x y (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxz_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x x z z y))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y x x)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `yzyyx ~ yzxzx` -/
theorem collapse_zxz_zyy_13 (h : R (tri z x z) (tri z y y)) :
    R (tri y z (tri y y x))
      (tri y z (tri x z x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxz_zyy_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_x y z z x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `xyyyxyy ~ xyyzyyy` -/
theorem collapse_zxz_zyy_14 (h : R (tri z x z) (tri z y y)) :
    R (tri x y (tri y y (tri x y y)))
      (tri x y (tri y z (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxz_zyy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x y y))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri y y (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y z x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy (tri x z x))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxz_zyy_13 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri y y x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri y z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) z y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri y y (tri y x x))))))))))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `yyzyy ~ yyzxz` -/
theorem collapse_zxz_zyy_15 (h : R (tri z x z) (tri z y y)) :
    R (tri y y (tri z y y))
      (tri y y (tri z x z)) :=
  (tie_push tie_refl tie_cong (collapse_zxz_zyy_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `xxyyyyy ~ xxzxyyy` -/
theorem collapse_zxz_zyy_16 (h : R (tri z x z) (tri z y y)) :
    R (tri x x (tri y y (tri y y y)))
      (tri x x (tri z x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z y y y y)))))
    (tie_push tie_refl tie_cong (collapse_zxz_zyy_15 tie_refl tie_meet tie_cong h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y x z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy z)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) x y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri z x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) x y (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x z)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) y y z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri z y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) y y (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y (tri z x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `xyyxyyy ~ xzxxyyy` -/
theorem collapse_zxz_zyy_17 (h : R (tri z x z) (tri z y y)) :
    R (tri x y (tri y x (tri y y y)))
      (tri x z (tri x x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri y x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) x y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y (tri z x x)))))))))
    (tie_trans tie_refl tie_meet (tie_F_xyyy (tri y y z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y y z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxz_zyy_15 tie_refl tie_meet tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x y z z z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri x z z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x y y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y z z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy z)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y (tri z x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_zxz_zyy_18 (h : R (tri z x z) (tri z y y)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxz_zyy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h) (tie_refl z))
    (tie_N23_x x x z z))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxz_zyy_5 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxz_zyy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h) (tie_refl x))
    (tie_N23_x y x z x)))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxz_zyy_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri x x x)))
    (tie_trans tie_refl tie_meet (collapse_zxz_zyy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxz_zyy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h) (tie_refl y) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxz_zyy_11 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl x))
    (tie_N23_z x x y x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x y y)))
    (tie_trans tie_refl tie_meet (collapse_zxz_zyy_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri y y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxz_zyy_5 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl y))
    (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxz_zyy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri y x x))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxz_zyy_5 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl z))
    (tie_N23_z y x z z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x))))))))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_zxz_zyy_16 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) x y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y y y)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxz_zyy_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl y))
    (tie_N23_z x x x y))))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_zxz_zyy_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri y y y)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxz_zyy_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zxz_zyy_19 (h : R (tri z x z) (tri z y y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_zxz_zyy_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zxz ~ zyy` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxz_zyy (h : R (tri z x z) (tri z y y)) :
    R x
      y :=
  (tie_pbF_x (collapse_zxz_zyy_19 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `zxz ~ xxz` of `nine_apart`: `zxz ~ xxz` -/
theorem collapse_zxz_xxz_1 (h : R (tri z x z) (tri x x z)) :
    R (tri z x z)
      (tri x x z) :=
  h

include tie_refl tie_meet tie_cong tie_N23_x in
/-- the cube law with the pair `zxz ~ xxz` of `nine_apart`: `xxxzz ~ xzxzz` -/
theorem collapse_zxz_xxz_2 (h : R (tri z x z) (tri x x z)) :
    R (tri x x (tri x z z))
      (tri x z (tri x z z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxz_xxz_1 h) (tie_refl z))
    (tie_N23_x x x z z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ xxz` of `nine_apart`: `xzx ~ xxx` -/
theorem collapse_zxz_xxz_3 (h : R (tri z x z) (tri x x z)) :
    R (tri x z x)
      (tri x x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)
    (tie_trans tie_refl tie_meet (collapse_zxz_xxz_2 tie_refl tie_meet tie_cong tie_N23_x h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ xxz` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_zxz_xxz_4 (h : R (tri z x z) (tri x x z)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxz_xxz_3 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_z h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ xxz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zxz_xxz_5 (h : R (tri z x z) (tri x x z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_zxz_xxz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ xxz` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxz_xxz (h : R (tri z x z) (tri x x z)) :
    R x
      y :=
  (tie_pbF_x (collapse_zxz_xxz_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_z h))

/-- the cube law with the pair `zxz ~ xzz` of `nine_apart`: `zxz ~ xzz` -/
theorem collapse_zxz_xzz_1 (h : R (tri z x z) (tri x z z)) :
    R (tri z x z)
      (tri x z z) :=
  h

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_z in
/-- the cube law with the pair `zxz ~ xzz` of `nine_apart`: `xzzzz ~ zzxzz` -/
theorem collapse_zxz_xzz_2 (h : R (tri z x z) (tri x z z)) :
    R (tri x z (tri z z z))
      (tri z z (tri x z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxz_xzz_1 h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxz_xzz_1 h) (tie_refl z))
    (tie_N23_z z x z z)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `zxz ~ xzz` of `nine_apart`: `zzxzz ~ zzzzy` -/
theorem collapse_zxz_xzz_3 (h : R (tri z x z) (tri x z z)) :
    R (tri z z (tri x z z))
      (tri z z (tri z z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxz_xzz_1 h) (tie_refl z))
    (tie_N23_z z x z z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri y x x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ xzz` of `nine_apart`: `zzx ~ zzy` -/
theorem collapse_zxz_xzz_4 (h : R (tri z x z) (tri x z z)) :
    R (tri z z x)
      (tri z z y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)
    (tie_trans tie_refl tie_meet (collapse_zxz_xzz_2 tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z z))))))
    (tie_pbF_z (collapse_zxz_xzz_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxz ~ xzz` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxz_xzz (h : R (tri z x z) (tri x z z)) :
    R x
      y :=
  (tie_pbF_z (collapse_zxz_xzz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_z tie_pbB_x tie_pbB_z h))

/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `zxx ~ yyx` -/
theorem collapse_zxx_yyx_1 (h : R (tri z x x) (tri y y x)) :
    R (tri z x x)
      (tri y y x) :=
  h

include tie_refl tie_cong in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `xxzxx ~ xxyyx` -/
theorem collapse_zxx_yyx_2 (h : R (tri z x x) (tri y y x)) :
    R (tri x x (tri z x x))
      (tri x x (tri y y x)) :=
  (tie_push tie_refl tie_cong (collapse_zxx_yyx_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_zxxx in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `yyxxy ~ xxxyy` -/
theorem collapse_zxx_yyx_3 (h : R (tri z x x) (tri y y x)) :
    R (tri y y (tri x x y))
      (tri x x (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yyx_1 h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `yyxxxxx ~ yyyxxyx` -/
theorem collapse_zxx_yyx_4 (h : R (tri z x x) (tri y y x)) :
    R (tri y y (tri x x (tri x x x)))
      (tri y y (tri y x (tri x y x))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yyx_2 tie_refl tie_cong h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x y x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yyx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_zxxx h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `xxxzz ~ xxxyx` -/
theorem collapse_zxx_yyx_5 (h : R (tri z x x) (tri y y x)) :
    R (tri x x (tri x z z))
      (tri x x (tri x y x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yyx_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `xxxzyxx ~ yxxyxxx` -/
theorem collapse_zxx_yyx_6 (h : R (tri z x x) (tri y y x)) :
    R (tri x x (tri x z (tri y x x)))
      (tri y x (tri x y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y x x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri z z z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x x z)))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y x z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x x z x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_yyx_2 tie_refl tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y x y x z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x x)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri x y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) y x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri x x (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `yyyxx ~ xxxzy` -/
theorem collapse_zxx_yyx_7 (h : R (tri z x x) (tri y y x)) :
    R (tri y y (tri y x x))
      (tri x x (tri x z y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yyx_1 h) (tie_refl x))
    (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `zzxxxxz ~ zzxxxzy` -/
theorem collapse_zxx_yyx_8 (h : R (tri z x x) (tri y y x)) :
    R (tri z z (tri x x (tri x x z)))
      (tri z z (tri x x (tri x z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x x z))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x x z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri x x x)))))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z x))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_push tie_refl tie_cong (collapse_zxx_yyx_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `xxxxxxz ~ xxxzyzz` -/
theorem collapse_zxx_yyx_9 (h : R (tri z x x) (tri y y x)) :
    R (tri x x (tri x x (tri x x z)))
      (tri x x (tri x z (tri y z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x x (tri x x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x x)))
    (tie_push tie_refl tie_cong (collapse_zxx_yyx_2 tie_refl tie_cong h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y z z)))))))

include tie_refl tie_meet tie_cong tie_F_zyyy in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `yyyxx ~ zyzxx` -/
theorem collapse_zxx_yyx_10 (h : R (tri z x x) (tri y y x)) :
    R (tri y y (tri y x x))
      (tri z y (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yyx_1 h))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `zyz ~ yyy` -/
theorem collapse_zxx_yyx_11 (h : R (tri z x x) (tri y y x)) :
    R (tri z y z)
      (tri y y y) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)
    (tie_trans tie_refl tie_meet (collapse_zxx_yyx_10 tie_refl tie_meet tie_cong tie_F_zyyy h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `zyyxx ~ zzxxx` -/
theorem collapse_zxx_yyx_12 (h : R (tri z x x) (tri y y x)) :
    R (tri z y (tri y x x))
      (tri z z (tri x x x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_yyx_1 h) (tie_refl x))
    (tie_N23_y z y x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `zzx ~ zyy` -/
theorem collapse_zxx_yyx_13 (h : R (tri z x x) (tri y y x)) :
    R (tri z z x)
      (tri z y y) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x x)
    (tie_trans tie_refl tie_meet (collapse_zxx_yyx_12 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `xzz ~ xyx` -/
theorem collapse_zxx_yyx_14 (h : R (tri z x x) (tri y y x)) :
    R (tri x z z)
      (tri x y x) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (tie_back tie_refl tie_meet (collapse_zxx_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `xxxxyxz ~ xxxyzyy` -/
theorem collapse_zxx_yyx_15 (h : R (tri z x x) (tri y y x)) :
    R (tri x x (tri x x (tri y x z)))
      (tri x x (tri x y (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x x z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y)))
    (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x y))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yyx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_zxxx h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `xxxxxxy ~ xxxyzzx` -/
theorem collapse_zxx_yyx_16 (h : R (tri z x x) (tri y y x)) :
    R (tri x x (tri x x (tri x x y)))
      (tri x x (tri x y (tri z z x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_yyx_2 tie_refl tie_cong h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x y x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z z x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_zxx_yyx_17 (h : R (tri z x x) (tri y y x)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_zxx_yyx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y x x)))
    (tie_trans tie_refl tie_meet (collapse_zxx_yyx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxx_yyx_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x (collapse_zxx_yyx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_yyx_11 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbB_x h) (tie_refl z))
    (tie_N23_y x y y z))))
    (tie_trans tie_refl tie_meet (tie_F_xyyy z)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yyx_11 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri x x x)))))))
    (tie_push tie_refl tie_cong (collapse_zxx_yyx_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz y))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_yyx_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl z))
    (tie_N23_y x x x z)))
    (tie_pbF_x (collapse_zxx_yyx_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yyx_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zxx_yyx_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zxx_yyx_18 (h : R (tri z x x) (tri y y x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_zxx_yyx_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zxx ~ yyx` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxx_yyx (h : R (tri z x x) (tri y y x)) :
    R x
      y :=
  (tie_pbF_x (collapse_zxx_yyx_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x h))

/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `zxx ~ yxx` -/
theorem collapse_zxx_yxx_1 (h : R (tri z x x) (tri y x x)) :
    R (tri z x x)
      (tri y x x) :=
  h

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `xxxzy ~ xxxyy` -/
theorem collapse_zxx_yxx_2 (h : R (tri z x x) (tri y x x)) :
    R (tri x x (tri x z y))
      (tri x x (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yxx_1 h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `yyxxxyx ~ yyxxxyy` -/
theorem collapse_zxx_yxx_3 (h : R (tri z x x) (tri y x x)) :
    R (tri y y (tri x x (tri x y x)))
      (tri y y (tri x x (tri x y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yxx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yxx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x)))))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yxx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x y y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `yyxxxyx ~ yyyxzzz` -/
theorem collapse_zxx_yxx_4 (h : R (tri z x x) (tri y x x)) :
    R (tri y y (tri x x (tri x y x)))
      (tri y y (tri y x (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yxx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yxx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yxx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y y)))))
    (tie_push tie_refl tie_cong (tie_F_xyyy y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z y y z y)))))
    (tie_trans tie_refl tie_meet (tie_F_xyyy (tri z z y))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri y x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) x z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) z z y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) z z (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z (tri z z (tri y x x))))))))))))))

include tie_refl tie_meet tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `z ~ y` -/
theorem collapse_zxx_yxx_5 (h : R (tri z x x) (tri y x x)) :
    R z
      y :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_back tie_refl tie_meet (collapse_zxx_yxx_1 h))))

include tie_refl tie_meet tie_cong tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `xzz ~ xyy` -/
theorem collapse_zxx_yxx_6 (h : R (tri z x x) (tri y x x)) :
    R (tri x z z)
      (tri x y y) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yxx_5 (tri := tri) tie_refl tie_meet tie_pbB_x h))
    (tie_cong (tie_refl x) (collapse_zxx_yxx_5 (tri := tri) tie_refl tie_meet tie_pbB_x h) (tie_refl y)))

include tie_refl tie_meet tie_cong tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `yyz ~ yyy` -/
theorem collapse_zxx_yxx_7 (h : R (tri z x x) (tri y x x)) :
    R (tri y y z)
      (tri y y y) :=
  (tie_push tie_refl tie_cong (collapse_zxx_yxx_5 (tri := tri) tie_refl tie_meet tie_pbB_x h))

include tie_refl tie_meet tie_cong tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `yzy ~ yyy` -/
theorem collapse_zxx_yxx_8 (h : R (tri z x x) (tri y x x)) :
    R (tri y z y)
      (tri y y y) :=
  (tie_cong (tie_refl y) (collapse_zxx_yxx_5 (tri := tri) tie_refl tie_meet tie_pbB_x h) (tie_refl y))

include tie_refl tie_meet tie_cong tie_N23_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `xzxxy ~ xyxxy` -/
theorem collapse_zxx_yxx_9 (h : R (tri z x x) (tri y x x)) :
    R (tri x z (tri x x y))
      (tri x y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_yxx_1 h) (tie_refl y))
    (tie_N23_x x y x y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `yyyzxzz ~ yyyzyzz` -/
theorem collapse_zxx_yxx_10 (h : R (tri z x x) (tri y x x)) :
    R (tri y y (tri y z (tri x z z)))
      (tri y y (tri y z (tri y z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri x z z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x y y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y z z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy z)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y (tri z x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yxx_9 tie_refl tie_meet tie_cong tie_N23_x h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri y y (tri z x x))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy z))
    (tie_F_xyyy (tri y z z)))))

include tie_refl tie_meet tie_cong tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `zxy ~ yxy` -/
theorem collapse_zxx_yxx_11 (h : R (tri z x x) (tri y x x)) :
    R (tri z x y)
      (tri y x y) :=
  (tie_cong (collapse_zxx_yxx_5 (tri := tri) tie_refl tie_meet tie_pbB_x h) (tie_refl x) (tie_refl y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `yyxxx ~ yyxyy` -/
theorem collapse_zxx_yxx_12 (h : R (tri z x x) (tri y x x)) :
    R (tri y y (tri x x x))
      (tri y y (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yxx_1 h) (tie_refl x))
    (tie_N23_x y y x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yxx_1 h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zxx_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_pbB_x h)))
    (tie_pbF_y (collapse_zxx_yxx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y x z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yxx_6 tie_refl tie_meet tie_cong tie_pbB_x h) (tie_refl z))
    (tie_N23_y y x y z)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yxx_7 tie_refl tie_meet tie_cong tie_pbB_x h))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yxx_7 tie_refl tie_meet tie_cong tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yxx_7 tie_refl tie_meet tie_cong tie_pbB_x h) (tie_refl y))
    (tie_N23_y y y y y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy y))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yxx_7 tie_refl tie_meet tie_cong tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy z)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yxx_8 tie_refl tie_meet tie_cong tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zxx_yxx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yxx_6 tie_refl tie_meet tie_cong tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yxx_11 tie_refl tie_meet tie_cong tie_pbB_x h) (tie_refl y))
    (tie_N23_x y y y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `xxxxz ~ xxxxy` -/
theorem collapse_zxx_yxx_13 (h : R (tri z x x) (tri y x x)) :
    R (tri x x (tri x x z))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_yxx_1 h) (tie_refl x))
    (tie_N23_x x y x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `xxxzz ~ xxxyy` -/
theorem collapse_zxx_yxx_14 (h : R (tri z x x) (tri y x x)) :
    R (tri x x (tri x z z))
      (tri x x (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yxx_1 h) (tie_refl x))
    (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yxx_1 h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `xxxxyyy ~ xxxyyyy` -/
theorem collapse_zxx_yxx_15 (h : R (tri z x x) (tri y x x)) :
    R (tri x x (tri x x (tri y y y)))
      (tri x x (tri x y (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yxx_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yxx_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri y x x)))))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_yxx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_yxx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x y y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_yxx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `xxxxy ~ xxxyy` -/
theorem collapse_zxx_yxx_16 (h : R (tri z x x) (tri y x x)) :
    R (tri x x (tri x x y))
      (tri x x (tri x y y)) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_zxx_yxx_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zxx_yxx_17 (h : R (tri z x x) (tri y x x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_zxx_yxx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zxx_yxx_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_pbB_x tie_pbB_y h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ yxx` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxx_yxx (h : R (tri z x x) (tri y x x)) :
    R x
      y :=
  (tie_pbF_x (collapse_zxx_yxx_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `zzy ~ zxx` -/
theorem collapse_zxx_zzy_1 (h : R (tri z x x) (tri z z y)) :
    R (tri z z y)
      (tri z x x) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `xzzxx ~ xxzzz` -/
theorem collapse_zxx_zzy_2 (h : R (tri z x x) (tri z z y)) :
    R (tri x z (tri z x x))
      (tri x x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_zzy_1 tie_refl tie_meet h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `zxxyy ~ yyyxx` -/
theorem collapse_zxx_zzy_3 (h : R (tri z x x) (tri z z y)) :
    R (tri z x (tri x y y))
      (tri y y (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zzy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `xxxxxyy ~ yyzzzyy` -/
theorem collapse_zxx_zzy_4 (h : R (tri z x x) (tri z z y)) :
    R (tri x x (tri x x (tri x y y)))
      (tri y y (tri z z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x z) x x (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x z)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri z z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x z) z x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri x x (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_zzy_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x z z x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_zzy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri x y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x z z y y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `zzyxx ~ xxxyx` -/
theorem collapse_zxx_zzy_5 (h : R (tri z x x) (tri z z y)) :
    R (tri z z (tri y x x))
      (tri x x (tri x y x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zzy_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `zzyyz ~ zxxyz` -/
theorem collapse_zxx_zzy_6 (h : R (tri z x x) (tri z z y)) :
    R (tri z z (tri y y z))
      (tri z x (tri x y z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zzy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `zzyxxyy ~ zzyyzzz` -/
theorem collapse_zxx_zzy_7 (h : R (tri z x x) (tri z z y)) :
    R (tri z z (tri y x (tri x y y)))
      (tri z z (tri y y (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zzy_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x y y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x y y)))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) x x (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x z)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x (tri z z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) z x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z x (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_zzy_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri z z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x z z x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z (tri z z (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z z y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zzy_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y (tri z z z)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `zzxxy ~ zzzyy` -/
theorem collapse_zxx_zzy_8 (h : R (tri z x x) (tri z z y)) :
    R (tri z z (tri x x y))
      (tri z z (tri z y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_zzy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x z z x y))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_z in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `zyy ~ xxy` -/
theorem collapse_zxx_zzy_9 (h : R (tri z x x) (tri z z y)) :
    R (tri z y y)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxx_zzy_8 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `yzzyx ~ xxxzy` -/
theorem collapse_zxx_zzy_10 (h : R (tri z x x) (tri z z y)) :
    R (tri y z (tri z y x))
      (tri x x (tri x z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_zzy_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_x y z x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `xxxxzzz ~ xxyyyyx` -/
theorem collapse_zxx_zzy_11 (h : R (tri z x x) (tri z z y)) :
    R (tri x x (tri x x (tri z z z)))
      (tri x x (tri y y (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_zzy_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri z y x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y y x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `yyxxxzx ~ yyxxzzz` -/
theorem collapse_zxx_zzy_12 (h : R (tri z x x) (tri z z y)) :
    R (tri y y (tri x x (tri x z x)))
      (tri y y (tri x x (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx x)))
    (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_zzy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri x y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x z z y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz y)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z (tri y x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `zzxxx ~ zzyxy` -/
theorem collapse_zxx_zzy_13 (h : R (tri z x x) (tri z z y)) :
    R (tri z z (tri x x x))
      (tri z z (tri y x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zzy_1 tie_refl tie_meet h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `yxy ~ xxx` -/
theorem collapse_zxx_zzy_14 (h : R (tri z x x) (tri z z y)) :
    R (tri y x y)
      (tri x x x) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxx_zzy_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_zxx_zzy_15 (h : R (tri z x x) (tri z z y)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x y y)))
    (tie_trans tie_refl tie_meet (collapse_zxx_zzy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z y y)))))))
    (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxx_zzy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_zzy_9 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_z h) (tie_refl y))
    (tie_N23_x y x y y))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zxx_zzy_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zxx_zzy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_zzy_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_z tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zzy_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_z tie_pbB_x h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zxx_zzy_16 (h : R (tri z x x) (tri z z y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_zxx_zzy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ zzy` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxx_zzy (h : R (tri z x x) (tri z z y)) :
    R x
      y :=
  (tie_pbF_x (collapse_zxx_zzy_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `zyz ~ zxx` -/
theorem collapse_zxx_zyz_1 (h : R (tri z x x) (tri z y z)) :
    R (tri z y z)
      (tri z x x) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `zzxxx ~ zzyzx` -/
theorem collapse_zxx_zyz_2 (h : R (tri z x x) (tri z y z)) :
    R (tri z z (tri x x x))
      (tri z z (tri y z x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_zyz_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_x z z x x))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `yzx ~ xxx` -/
theorem collapse_zxx_zyz_3 (h : R (tri z x x) (tri z y z)) :
    R (tri y z x)
      (tri x x x) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxx_zyz_2 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_zxxx in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `zyzxx ~ xxxyx` -/
theorem collapse_zxx_zyz_4 (h : R (tri z x x) (tri z y z)) :
    R (tri z y (tri z x x))
      (tri x x (tri x y x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zyz_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx x))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `xxzyz ~ xxzxx` -/
theorem collapse_zxx_zyz_5 (h : R (tri z x x) (tri z y z)) :
    R (tri x x (tri z y z))
      (tri x x (tri z x x)) :=
  (tie_push tie_refl tie_cong (collapse_zxx_zyz_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `xxxzyxx ~ yxxzxxx` -/
theorem collapse_zxx_zyz_6 (h : R (tri z x x) (tri z y z)) :
    R (tri x x (tri x z (tri y x x)))
      (tri y x (tri x z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y x x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_zyz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_zxxx h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) x x (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z y)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z (tri y z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) z x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y z y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x z z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_zyz_5 tie_refl tie_meet tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x x z x y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x x)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri x z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) z x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri x x (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `zzxxz ~ zzyzz` -/
theorem collapse_zxx_zyz_7 (h : R (tri z x x) (tri z y z)) :
    R (tri z z (tri x x z))
      (tri z z (tri y z z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_zyz_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_x z z x z))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `yzz ~ xxz` -/
theorem collapse_zxx_zyz_8 (h : R (tri z x x) (tri z y z)) :
    R (tri y z z)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxx_zyz_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `xzzzz ~ yyzzz` -/
theorem collapse_zxx_zyz_9 (h : R (tri z x x) (tri z y z)) :
    R (tri x z (tri z z z))
      (tri y y (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xzzz z)
    (tie_push tie_refl tie_cong (collapse_zxx_zyz_1 tie_refl tie_meet h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `yyz ~ xzz` -/
theorem collapse_zxx_zyz_10 (h : R (tri z x x) (tri z y z)) :
    R (tri y y z)
      (tri x z z) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)
    (tie_trans tie_refl tie_meet (collapse_zxx_zyz_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `xzyzy ~ xzxxy` -/
theorem collapse_zxx_zyz_11 (h : R (tri z x x) (tri z y z)) :
    R (tri x z (tri y z y))
      (tri x z (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_zyz_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x x z x y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `yyyzxyx ~ yyyzxzz` -/
theorem collapse_zxx_zyz_12 (h : R (tri z x x) (tri z y z)) :
    R (tri y y (tri y z (tri x y x)))
      (tri y y (tri y z (tri x z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri x y x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y y x))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y y x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y y (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z y)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri y z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) z y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y y (tri y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zyz_11 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri y y y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y (tri z x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xyyy z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x y y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y z z))))))
    (tie_F_xyyy (tri x z z)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `zzxxy ~ zzyzy` -/
theorem collapse_zxx_zyz_13 (h : R (tri z x x) (tri z y z)) :
    R (tri z z (tri x x y))
      (tri z z (tri y z y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_zyz_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x z z x y))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `yzy ~ xxy` -/
theorem collapse_zxx_zyz_14 (h : R (tri z x x) (tri z y z)) :
    R (tri y z y)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxx_zyz_13 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `xxxxzxx ~ xyzyxxx` -/
theorem collapse_zxx_zyz_15 (h : R (tri z x x) (tri z y z)) :
    R (tri x x (tri x x (tri z x x)))
      (tri x y (tri z y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_zyz_5 tie_refl tie_meet tie_cong h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y z) x x (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y z)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri z y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y z) y x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y (tri x x (tri x x x)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_zxxx in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `zyzxz ~ xxxyz` -/
theorem collapse_zxx_zyz_16 (h : R (tri z x x) (tri z y z)) :
    R (tri z y (tri z x z))
      (tri x x (tri x y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zyz_1 tie_refl tie_meet h) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx z))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `xzyzz ~ xzxxz` -/
theorem collapse_zxx_zyz_17 (h : R (tri z x x) (tri z y z)) :
    R (tri x z (tri y z z))
      (tri x z (tri x x z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_zyz_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_x x z x z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `xxxxyyy ~ xzzzzyy` -/
theorem collapse_zxx_zyz_18 (h : R (tri z x x) (tri z y z)) :
    R (tri x x (tri x x (tri y y y)))
      (tri x z (tri z z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri z x x)))))))))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_zyz_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_zxxx h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri z x z)))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z y) z z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zyz_17 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z z)))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri z z (tri y x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xzzz y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_zxx_zyz_19 (h : R (tri z x x) (tri z y z)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zyz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y x x)))
    (tie_trans tie_refl tie_meet (collapse_zxx_zyz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_zyz_8 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl x))
    (tie_N23_x y x z x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zyz_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_zyz_8 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl z))
    (tie_N23_x x x z z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zyz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z))))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_zxx_zyz_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zyz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl y) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_zyz_14 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl x))
    (tie_N23_x x x y x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (collapse_zxx_zyz_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_zyz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_zyz_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h) (tie_refl x))
    (tie_N23_z x x z x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_zyz_8 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_z h) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z x))))
    (tie_F_yzzz x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_zyz_1 tie_refl tie_meet h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz z))
    (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_zxx_zyz_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z y y)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zxx_zyz_20 (h : R (tri z x x) (tri z y z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_zxx_zyz_19 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `zxx ~ zyz` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxx_zyz (h : R (tri z x x) (tri z y z)) :
    R x
      y :=
  (tie_pbF_x (collapse_zxx_zyz_20 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `zxx ~ xzx` -/
theorem collapse_zxx_xzx_1 (h : R (tri z x x) (tri x z x)) :
    R (tri z x x)
      (tri x z x) :=
  h

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `xxzxx ~ xzxxx` -/
theorem collapse_zxx_xzx_2 (h : R (tri z x x) (tri x z x)) :
    R (tri x x (tri z x x))
      (tri x z (tri x x x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_xzx_1 h) (tie_refl x))
    (tie_N23_z x x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `xxxxy ~ xxxzx` -/
theorem collapse_zxx_xzx_3 (h : R (tri z x x) (tri x z x)) :
    R (tri x x (tri x x y))
      (tri x x (tri x z x)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_xzx_1 h) (tie_refl x))
    (tie_N23_z x x x x)))
    (tie_push tie_refl tie_cong (collapse_zxx_xzx_1 h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `xxz ~ xxy` -/
theorem collapse_zxx_xzx_4 (h : R (tri z x x) (tri x z x)) :
    R (tri x x z)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)
    (tie_trans tie_refl tie_meet (collapse_zxx_xzx_2 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)))))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zxx_xzx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `xxxxy ~ xxxyx` -/
theorem collapse_zxx_xzx_5 (h : R (tri z x x) (tri x z x)) :
    R (tri x x (tri x x y))
      (tri x x (tri x y x)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_xzx_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `xyx ~ xxy` -/
theorem collapse_zxx_xzx_6 (h : R (tri z x x) (tri x z x)) :
    R (tri x y x)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zxx_xzx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `xxxxyyy ~ xxxzyyy` -/
theorem collapse_zxx_xzx_7 (h : R (tri z x x) (tri x z x)) :
    R (tri x x (tri x x (tri y y y)))
      (tri x x (tri x z (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (collapse_zxx_xzx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y))))))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri x y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (collapse_zxx_xzx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x x y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (collapse_zxx_xzx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y x))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `yyxxxxy ~ yyyyzzz` -/
theorem collapse_zxx_xzx_8 (h : R (tri z x x) (tri x z x)) :
    R (tri y y (tri x x (tri x x y)))
      (tri y y (tri y y (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x x y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (collapse_zxx_xzx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (collapse_zxx_xzx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (collapse_zxx_xzx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y))))))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri x y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (collapse_zxx_xzx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x x y))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (collapse_zxx_xzx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y x))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri y y (tri z x x))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y z z)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `xzx ~ xxy` -/
theorem collapse_zxx_xzx_9 (h : R (tri z x x) (tri x z x)) :
    R (tri x z x)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zxx_xzx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_F_yxxx in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `xxzxx ~ yxxxx` -/
theorem collapse_zxx_xzx_10 (h : R (tri z x x) (tri x z x)) :
    R (tri x x (tri z x x))
      (tri y x (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_xzx_1 h))
    (tie_back tie_refl tie_meet (tie_F_yxxx x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `yxx ~ xxy` -/
theorem collapse_zxx_xzx_11 (h : R (tri z x x) (tri x z x)) :
    R (tri y x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)
    (tie_trans tie_refl tie_meet (collapse_zxx_xzx_10 tie_refl tie_meet tie_cong tie_F_yxxx h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)
    (tie_trans tie_refl tie_meet (collapse_zxx_xzx_2 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)))))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zxx_xzx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_zxx_xzx_12 (h : R (tri z x x) (tri x z x)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_xzx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl z))
    (tie_N23_x x x y z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_xzx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl z))
    (tie_N23_x x x y z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_xzx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl x) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_xzx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_xzx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl x) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_xzx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl y))
    (tie_N23_x x x y y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_xzx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl y))
    (tie_N23_x x x y y))))
    (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_zxx_xzx_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_zxx_xzx_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_F_yzzz x)
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_xzx_1 h))
    (tie_push tie_refl tie_cong (collapse_zxx_xzx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_xzx_1 h) (tie_refl y))
    (tie_N23_z z x x y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z x x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_xzx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl y))
    (tie_N23_x z x y y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_xzx_1 h) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_xzx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_xzx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_xzx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl y))
    (tie_N23_x y x y y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zxx_xzx_13 (h : R (tri z x x) (tri x z x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_zxx_xzx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `zxx ~ xzx` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxx_xzx (h : R (tri z x x) (tri x z x)) :
    R x
      y :=
  (tie_pbF_x (collapse_zxx_xzx_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y h))

/-- the cube law with the pair `zxx ~ xzz` of `nine_apart`: `zxx ~ xzz` -/
theorem collapse_zxx_xzz_1 (h : R (tri z x x) (tri x z z)) :
    R (tri z x x)
      (tri x z z) :=
  h

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzz` of `nine_apart`: `zzxxz ~ zzzzy` -/
theorem collapse_zxx_xzz_2 (h : R (tri z x x) (tri x z z)) :
    R (tri z z (tri x x z))
      (tri z z (tri z z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_zxx_xzz_1 h) (tie_refl z))
    (tie_N23_z z x z z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri y x x))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzz` of `nine_apart`: `zzy ~ xxz` -/
theorem collapse_zxx_xzz_3 (h : R (tri z x x) (tri x z z)) :
    R (tri z z y)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_zxx_xzz_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzz` of `nine_apart`: `xxxxy ~ xxzzx` -/
theorem collapse_zxx_xzz_4 (h : R (tri z x x) (tri x z z)) :
    R (tri x x (tri x x y))
      (tri x x (tri z z x)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_zxx_xzz_1 h) (tie_refl x))
    (tie_N23_z x x z x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzz` of `nine_apart`: `zzx ~ xxy` -/
theorem collapse_zxx_xzz_5 (h : R (tri z x x) (tri x z z)) :
    R (tri z z x)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_zxx_xzz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `zxx ~ xzz` of `nine_apart`: `xxxzz ~ xxyzz` -/
theorem collapse_zxx_xzz_6 (h : R (tri z x x) (tri x z z)) :
    R (tri x x (tri x z z))
      (tri x x (tri y z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_xzz_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_z tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_zxx_xzz_1 h) (tie_refl y))
    (tie_N23_z y x z y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_xzz_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x h)))
    (tie_F_yzzz x))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_zxx_xzz_1 h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_zxx_xzz_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxx ~ xzz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_zxx_xzz_7 (h : R (tri z x x) (tri x z z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)
    (tie_trans tie_refl tie_meet (collapse_zxx_xzz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `zxx ~ xzz` of `nine_apart` ties `x` and `y` -/
theorem collapse_zxx_xzz (h : R (tri z x x) (tri x z z)) :
    R x
      y :=
  (tie_pbF_x (collapse_zxx_xzz_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z h))

/-- the cube law with `xyz ~ xxx`: `xyz ~ xxx` -/
theorem collapse_xyz_xxx_1 (h : R (tri x y z) (tri x x x)) :
    R (tri x y z)
      (tri x x x) :=
  h

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with `xyz ~ xxx`: `xxxxx ~ zyxxx` -/
theorem collapse_xyz_xxx_2 (h : R (tri x y z) (tri x x x)) :
    R (tri x x (tri x x x))
      (tri z y (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyz_xxx_1 h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx z))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with `xyz ~ xxx`: `zyx ~ xxx` -/
theorem collapse_xyz_xxx_3 (h : R (tri x y z) (tri x x x)) :
    R (tri z y x)
      (tri x x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (collapse_xyz_xxx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x))))))

include tie_refl tie_cong in
/-- the cube law with `xyz ~ xxx`: `xxxyz ~ xxxxx` -/
theorem collapse_xyz_xxx_4 (h : R (tri x y z) (tri x x x)) :
    R (tri x x (tri x y z))
      (tri x x (tri x x x)) :=
  (tie_push tie_refl tie_cong (collapse_xyz_xxx_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x in
/-- the cube law with `xyz ~ xxx`: `xzxyz ~ xxxxy` -/
theorem collapse_xyz_xxx_5 (h : R (tri x y z) (tri x x x)) :
    R (tri x z (tri x y z))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyz_xxx_1 h))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with `xyz ~ xxx`: `zzxxxzx ~ zzzyzyx` -/
theorem collapse_xyz_xxx_6 (h : R (tri x y z) (tri x x x)) :
    R (tri z z (tri x x (tri x z x)))
      (tri z z (tri z y (tri z y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyz_xxx_4 tie_refl tie_cong h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x x (tri x x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyz_xxx_4 tie_refl tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x x z))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyz_xxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y z z)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri z z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz x))
    (tie_F_xzzz (tri z y x))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx in
/-- the cube law with `xyz ~ xxx`: `xxxzz ~ yxyzz` -/
theorem collapse_xyz_xxx_7 (h : R (tri x y z) (tri x x x)) :
    R (tri x x (tri x z z))
      (tri y x (tri y z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y x z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyz_xxx_1 h) (tie_refl z))
    (tie_N23_x y x x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_pbB_z in
/-- the cube law with `xyz ~ xxx`: `yxy ~ xxx` -/
theorem collapse_xyz_xxx_8 (h : R (tri x y z) (tri x x x)) :
    R (tri y x y)
      (tri x x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)
    (tie_trans tie_refl tie_meet (collapse_xyz_xxx_7 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with `xyz ~ xxx`: `xxxxx ~ xxxxy` -/
theorem collapse_xyz_xxx_9 (h : R (tri x y z) (tri x x x)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyz_xxx_1 h)))
    (tie_back tie_refl tie_meet (tie_F_zxxx z)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyz_xxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_xyz_xxx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_F_yxxx x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyz_xxx_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_pbB_z h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyz_xxx_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_pbB_z h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with `xyz ~ xxx`: `xxx ~ xxy` -/
theorem collapse_xyz_xxx_10 (h : R (tri x y z) (tri x x x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_xyz_xxx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with `xyz ~ xxx` ties `x` and `y` -/
theorem collapse_xyz_xxx (h : R (tri x y z) (tri x x x)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyz_xxx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_z h))

end words

end Tristar3
