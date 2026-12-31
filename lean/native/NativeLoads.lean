module

prelude
public import NativeSteps

/-!
# Two loads tied tie the third; (D) from (D') at words the lap passes

Three letters tied from two ties, and the pull-back in front from the one behind.

* `loads_tied_third_<a><b>`: from `a ~ b`, `c ~ a`, `c` the third letter of the frame. The cube clause of `a` at `c`,
  read at the word `a`, `c.a.aaa ~ aaa.b.a`; the premise read back into its inner act gives `c.a^4 ~ a^5`, and the
  pull-back along the doubled `a` behind, twice, gives `c ~ a`. The clauses, the nesting at `a` and that pull-back
  alone.
* `cancel_front_of_back_<c>`: from `c c u ~ c c v`, `u ~ v`, with the pull-back behind alone, at words that the lap
  `c^6` passes. The lap passes each letter (`lap_passes_<a><b>`) and an act whose three parts it passes
  (`lap_passes_act`), so this is a step: one closed chain at each written pair, its closure at every word not stated.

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

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_zxxx tie_pbB_x in
/-- from `x ~ y`, `z ~ x`: the clause `z.xxx ~ xxx.y` at the word `x`, the premise carried into its inner act, then the pull-back along the doubled `x` behind, twice -/
theorem loads_tied_third_xy (h : R x y) :
    R z x :=
  (tie_pbB_x (u := z) (v := x) (tie_pbB_x (u := (tri z x x)) (v := (tri x x x)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_zxxx x)
    (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet h) (tie_refl x))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_pbB_x in
/-- from `x ~ z`, `y ~ x`: the clause `y.xxx ~ xxx.z` at the word `x`, the premise carried into its inner act, then the pull-back along the doubled `x` behind, twice -/
theorem loads_tied_third_xz (h : R x z) :
    R y x :=
  (tie_pbB_x (u := y) (v := x) (tie_pbB_x (u := (tri y x x)) (v := (tri x x x)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yxxx x)
    (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet h) (tie_refl x))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y in
/-- from `y ~ x`, `z ~ y`: the clause `z.yyy ~ yyy.x` at the word `y`, the premise carried into its inner act, then the pull-back along the doubled `y` behind, twice -/
theorem loads_tied_third_yx (h : R y x) :
    R z y :=
  (tie_pbB_y (u := z) (v := y) (tie_pbB_y (u := (tri z y y)) (v := (tri y y y)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y y)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_zyyy y)
    (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet h) (tie_refl y))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y y))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_xyyy tie_pbB_y in
/-- from `y ~ z`, `x ~ y`: the clause `x.yyy ~ yyy.z` at the word `y`, the premise carried into its inner act, then the pull-back along the doubled `y` behind, twice -/
theorem loads_tied_third_yz (h : R y z) :
    R x y :=
  (tie_pbB_y (u := x) (v := y) (tie_pbB_y (u := (tri x y y)) (v := (tri y y y)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x y y y)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy y)
    (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet h) (tie_refl y))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y y))))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_F_yzzz tie_pbB_z in
/-- from `z ~ x`, `y ~ z`: the clause `y.zzz ~ zzz.x` at the word `z`, the premise carried into its inner act, then the pull-back along the doubled `z` behind, twice -/
theorem loads_tied_third_zx (h : R z x) :
    R y z :=
  (tie_pbB_z (u := y) (v := z) (tie_pbB_z (u := (tri y z z)) (v := (tri z z z)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y z z z)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yzzz z)
    (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet h) (tie_refl z))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z z))))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_F_xzzz tie_pbB_z in
/-- from `z ~ y`, `x ~ z`: the clause `x.zzz ~ zzz.y` at the word `z`, the premise carried into its inner act, then the pull-back along the doubled `z` behind, twice -/
theorem loads_tied_third_zy (h : R z y) :
    R x z :=
  (tie_pbB_z (u := x) (v := z) (tie_pbB_z (u := (tri x z z)) (v := (tri z z z)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x z z z)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xzzz z)
    (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet h) (tie_refl z))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z z))))))

include tie_refl tie_meet tie_cong tie_pbB_x in
/-- (D) at the doubled `x` from (D') alone, at words the lap `x^6` passes: the congruence puts `x^4` in front and `x x` behind, the lap passes `u` and `v`, and the pull-back behind takes off the doubled `x` four times -/
theorem cancel_front_of_back_x {u v : Word} (hu : R (tri x x (tri x x (tri x x u))) (tri (tri (tri u x x) x x) x x)) (hv : R (tri x x (tri x x (tri x x v))) (tri (tri (tri v x x) x x) x x))
    (h : R (tri x x u) (tri x x v)) :
    R u v :=
  (tie_pbB_x (u := u) (v := v) (tie_pbB_x (u := (tri u x x)) (v := (tri v x x)) (tie_pbB_x (u := (tri (tri u x x) x x)) (v := (tri (tri v x x) x x)) (tie_pbB_x (u := (tri (tri (tri u x x) x x) x x)) (v := (tri (tri (tri v x x) x x) x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong hu (tie_refl x) (tie_refl x)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong h)) (tie_refl x) (tie_refl x))
    (tie_cong hv (tie_refl x) (tie_refl x))))))))

include tie_refl tie_meet tie_cong tie_pbB_y in
/-- (D) at the doubled `y` from (D') alone, at words the lap `y^6` passes: the congruence puts `y^4` in front and `y y` behind, the lap passes `u` and `v`, and the pull-back behind takes off the doubled `y` four times -/
theorem cancel_front_of_back_y {u v : Word} (hu : R (tri y y (tri y y (tri y y u))) (tri (tri (tri u y y) y y) y y)) (hv : R (tri y y (tri y y (tri y y v))) (tri (tri (tri v y y) y y) y y))
    (h : R (tri y y u) (tri y y v)) :
    R u v :=
  (tie_pbB_y (u := u) (v := v) (tie_pbB_y (u := (tri u y y)) (v := (tri v y y)) (tie_pbB_y (u := (tri (tri u y y) y y)) (v := (tri (tri v y y) y y)) (tie_pbB_y (u := (tri (tri (tri u y y) y y) y y)) (v := (tri (tri (tri v y y) y y) y y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong hu (tie_refl y) (tie_refl y)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong h)) (tie_refl y) (tie_refl y))
    (tie_cong hv (tie_refl y) (tie_refl y))))))))

include tie_refl tie_meet tie_cong tie_pbB_z in
/-- (D) at the doubled `z` from (D') alone, at words the lap `z^6` passes: the congruence puts `z^4` in front and `z z` behind, the lap passes `u` and `v`, and the pull-back behind takes off the doubled `z` four times -/
theorem cancel_front_of_back_z {u v : Word} (hu : R (tri z z (tri z z (tri z z u))) (tri (tri (tri u z z) z z) z z)) (hv : R (tri z z (tri z z (tri z z v))) (tri (tri (tri v z z) z z) z z))
    (h : R (tri z z u) (tri z z v)) :
    R u v :=
  (tie_pbB_z (u := u) (v := v) (tie_pbB_z (u := (tri u z z)) (v := (tri v z z)) (tie_pbB_z (u := (tri (tri u z z) z z)) (v := (tri (tri v z z) z z)) (tie_pbB_z (u := (tri (tri (tri u z z) z z) z z)) (v := (tri (tri (tri v z z) z z) z z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong hu (tie_refl z) (tie_refl z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong h)) (tie_refl z) (tie_refl z))
    (tie_cong hv (tie_refl z) (tie_refl z))))))))

end

end Tristar3
