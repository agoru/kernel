module

prelude
public import NativeScale

/-!
# The frame `a -> a^7`: a reading multiplies the count, the lap's step adds 6

Each clause and each pull-back of the law at the frame `(x^7, y^7, z^7)`, six of each, is one application of the
lap's step at the frame of the letters (`frame7_F_*`, `frame7_pbF_*`, `frame7_pbB_*`). The nesting there comes from the
lift, inside `read49_F_yx` and `step13_F_yx`. So the law's 21 rules hold at that frame, and a theorem of the law
read there reads the count times seven (`NativeSelfSim`); the lap's step adds six.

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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the clause `y.xxx ~ xxx.z` at the frame `a -> a^7`: `lapstep_F` at the letters, relabelled -/
theorem frame7_F_yxxx (w : Word) :
    R (tri (tri y y (tri y y (tri y y y))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) w))
      (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri z z (tri z z (tri z z z))) w)) :=
  (lapstep_F (x := x) (y := y) (z := z) (X := x) (Y := y) (Z := z) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_N23_x tie_N23_y (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) (lap_passes_xx tie_refl tie_meet tie_N12_x tie_N23_x) (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x) (lap_passes_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x) tie_F_yxxx w)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the clause `z.xxx ~ xxx.y` at the frame `a -> a^7`: `lapstep_F` at the letters, relabelled -/
theorem frame7_F_zxxx (w : Word) :
    R (tri (tri z z (tri z z (tri z z z))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) w))
      (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri y y (tri y y (tri y y y))) w)) :=
  (lapstep_F (x := x) (y := z) (z := y) (X := x) (Y := z) (Z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_N23_y tie_N23_x tie_N23_z (tie_SF_x_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y) (tie_SB_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y) (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) (lap_passes_xx tie_refl tie_meet tie_N12_x tie_N23_x) (lap_passes_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x) (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x) tie_F_zxxx w)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_y tie_pbB_z in
/-- the clause `x.yyy ~ yyy.z` at the frame `a -> a^7`: `lapstep_F` at the letters, relabelled -/
theorem frame7_F_xyyy (w : Word) :
    R (tri (tri x x (tri x x (tri x x x))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) w))
      (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri z z (tri z z (tri z z z))) w)) :=
  (lapstep_F (x := y) (y := x) (z := z) (X := y) (Y := x) (Z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_z tie_N23_y tie_N23_x (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) (tie_SB_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y) (lap_passes_yy tie_refl tie_meet tie_N12_y tie_N23_y) (lap_passes_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y) (lap_passes_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y) tie_F_xyyy w)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the clause `z.yyy ~ yyy.x` at the frame `a -> a^7`: `lapstep_F` at the letters, relabelled -/
theorem frame7_F_zyyy (w : Word) :
    R (tri (tri z z (tri z z (tri z z z))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) w))
      (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri x x (tri x x (tri x x x))) w)) :=
  (lapstep_F (x := y) (y := z) (z := x) (X := y) (Y := z) (Z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_N23_x tie_N23_y tie_N23_z (tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x) (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y) (lap_passes_yy tie_refl tie_meet tie_N12_y tie_N23_y) (lap_passes_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y) (lap_passes_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y) tie_F_zyyy w)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_y tie_pbB_z in
/-- the clause `x.zzz ~ zzz.y` at the frame `a -> a^7`: `lapstep_F` at the letters, relabelled -/
theorem frame7_F_xzzz (w : Word) :
    R (tri (tri x x (tri x x (tri x x x))) (tri z z (tri z z (tri z z z))) (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) w))
      (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) (tri (tri z z (tri z z (tri z z z))) (tri y y (tri y y (tri y y y))) w)) :=
  (lapstep_F (x := z) (y := x) (z := y) (X := z) (Y := x) (Z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_y tie_N23_z tie_N23_x (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y) (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y) (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) (lap_passes_zz tie_refl tie_meet tie_N12_z tie_N23_z) (lap_passes_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z) (lap_passes_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z) tie_F_xzzz w)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_z in
/-- the clause `y.zzz ~ zzz.x` at the frame `a -> a^7`: `lapstep_F` at the letters, relabelled -/
theorem frame7_F_yzzz (w : Word) :
    R (tri (tri y y (tri y y (tri y y y))) (tri z z (tri z z (tri z z z))) (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) w))
      (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) (tri (tri z z (tri z z (tri z z z))) (tri x x (tri x x (tri x x x))) w)) :=
  (lapstep_F (x := z) (y := y) (z := x) (X := z) (Y := y) (Z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N12_z tie_N12_y tie_N23_z tie_N23_y tie_N23_x tie_N23_z tie_N23_y (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x) (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) (lap_passes_zz tie_refl tie_meet tie_N12_z tie_N23_z) (lap_passes_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z) (lap_passes_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z) tie_F_yzzz w)

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x in
/-- the pull-back along the doubled `x^7` in front: `lapstep_pbF` at the letters -/
theorem frame7_pbF_x {u v : Word} (h : R (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) u) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) v)) :
    R u v :=
  (lapstep_pbF (x := x) (X := x) tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x (lap_passes_xx tie_refl tie_meet tie_N12_x tie_N23_x) tie_pbF_x tie_pbF_x h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_x in
/-- the pull-back along the doubled `x^7` behind: `lapstep_pbB` at the letters -/
theorem frame7_pbB_x {u v : Word} (h : R (tri u (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))) (tri v (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))))) :
    R u v :=
  (lapstep_pbB (x := x) (X := x) tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x (lap_passes_xx tie_refl tie_meet tie_N12_x tie_N23_x) tie_pbB_x tie_pbB_x h)

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y in
/-- the pull-back along the doubled `y^7` in front: `lapstep_pbF` at the letters -/
theorem frame7_pbF_y {u v : Word} (h : R (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) u) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) v)) :
    R u v :=
  (lapstep_pbF (x := y) (X := y) tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y (lap_passes_yy tie_refl tie_meet tie_N12_y tie_N23_y) tie_pbF_y tie_pbF_y h)

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_y in
/-- the pull-back along the doubled `y^7` behind: `lapstep_pbB` at the letters -/
theorem frame7_pbB_y {u v : Word} (h : R (tri u (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y)))) (tri v (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))))) :
    R u v :=
  (lapstep_pbB (x := y) (X := y) tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y (lap_passes_yy tie_refl tie_meet tie_N12_y tie_N23_y) tie_pbB_y tie_pbB_y h)

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z in
/-- the pull-back along the doubled `z^7` in front: `lapstep_pbF` at the letters -/
theorem frame7_pbF_z {u v : Word} (h : R (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) u) (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) v)) :
    R u v :=
  (lapstep_pbF (x := z) (X := z) tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z (lap_passes_zz tie_refl tie_meet tie_N12_z tie_N23_z) tie_pbF_z tie_pbF_z h)

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_z in
/-- the pull-back along the doubled `z^7` behind: `lapstep_pbB` at the letters -/
theorem frame7_pbB_z {u v : Word} (h : R (tri u (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z)))) (tri v (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))))) :
    R u v :=
  (lapstep_pbB (x := z) (X := z) tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z (lap_passes_zz tie_refl tie_meet tie_N12_z tie_N23_z) tie_pbB_z tie_pbB_z h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- `scale7_F_yx` read at the frame `a -> a^7`, one instantiation: the clause at the frame `(x^49, y^49, z^49)`; a reading multiplies the count -/
theorem read49_F_yx (w : Word) :
    R (tri (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y)))))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) (tri (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) w))
      (tri (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) (tri (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))))) (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) (tri (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z))) (tri z z (tri z z (tri z z z)))))) w)) :=
  (scale7_F_yx (x := (tri x x (tri x x (tri x x x)))) (y := (tri y y (tri y y (tri y y y)))) (z := (tri z z (tri z z (tri z z z)))) tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z))) (frame7_F_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z) (frame7_F_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_y) (frame7_F_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_y tie_pbB_z) (frame7_F_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y) (frame7_F_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_y tie_pbB_z) (frame7_F_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_z) (frame7_pbF_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (frame7_pbB_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_x) (frame7_pbB_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbB_z) w)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `lapstep_F` at the frame `(x^7, y^7, z^7)`, a second application: the clause at the frame `(x^13, y^13, z^13)` -/
theorem step13_F_yx (w : Word) :
    R (tri (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y y)))))) (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (tri (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) w))
      (tri (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (tri (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z z)))))) w)) :=
  (lapstep_F (X := (tri x x (tri x x (tri x x x)))) (Y := (tri y y (tri y y (tri y y y)))) (Z := (tri z z (tri z z (tri z z z)))) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) tie_N23_x tie_N23_y tie_N23_z (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri (tri x x (tri x x (tri x x x))) x x) x x x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x x (tri x x x))) x x (tri x x x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x (tri x x x)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_x tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_x tie_N23_y)) x x y (tri y y (tri y y y)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_x tie_N23_y) x x y (tri y y (tri y y y)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y y (tri y y y))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))) (tie_refl y) (tie_refl (tri y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) y x y (tri y y (tri y y y)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x y (tri y y (tri y y y)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri y y y)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x (tri x x y)) (tri y y (tri y y y)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x y) (tri y y (tri y y y)))
    (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y (tri y y y))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_trans tie_refl tie_meet (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))) (tie_refl (tri y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x (tri x x x)) (tri y y (tri y y y)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x) (tri y y (tri y y y)))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri y y (tri y y y)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_x tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_x tie_N23_y)) x x y (tri y y y))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_x tie_N23_y) x x y (tri y y y))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y y y)))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))) (tie_refl y) (tie_refl (tri y y y)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) y x y (tri y y y))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x y (tri y y y))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y y)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x (tri x x y)) (tri y y y))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x y) (tri y y y))
    (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y y)))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_trans tie_refl tie_meet (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))) (tie_refl (tri y y y)))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x (tri x x x)) (tri y y y))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x) (tri y y y))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri y y y)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_x tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_x tie_N23_y)) x x y y)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_x tie_N23_y) x x y y)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x x y y))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) y x y y)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x y y)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x (tri x x y)) y)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_trans tie_refl tie_meet (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x (tri x x x)) y)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x x y)))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri (tri y y (tri y y (tri y y y))) x x) x x x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri y y (tri y y y))) x x (tri x x x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) y y x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) y y x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x x (tri x x x))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_x tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_x tie_N23_z)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_x tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_x tie_N23_z)) x x z (tri z z (tri z z z)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_x tie_N23_z) (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_x tie_N23_z) x x z (tri z z (tri z z z)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z z (tri z z z))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (lap_passes_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x)))) (tie_refl z) (tie_refl (tri z z (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) z x z (tri z z (tri z z z)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x z (tri z z (tri z z z)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri z z z)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x x (tri x x z)) (tri z z (tri z z z)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x z) (tri z z (tri z z z)))
    (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z (tri z z z))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_trans tie_refl tie_meet (lap_passes_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x)))) (tie_refl (tri z z (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x (tri x x x)) (tri z z (tri z z z)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x) (tri z z (tri z z z)))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri z z (tri z z z)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_x tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_x tie_N23_z)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_x tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_x tie_N23_z)) x x z (tri z z z))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_x tie_N23_z) (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_x tie_N23_z) x x z (tri z z z))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z z z)))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (lap_passes_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x)))) (tie_refl z) (tie_refl (tri z z z)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) z x z (tri z z z))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x z (tri z z z))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z z)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x x (tri x x z)) (tri z z z))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x z) (tri z z z))
    (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z z)))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_trans tie_refl tie_meet (lap_passes_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x)))) (tie_refl (tri z z z)))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x (tri x x x)) (tri z z z))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x) (tri z z z))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri z z z)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_x tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_x tie_N23_z)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_x tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_x tie_N23_z)) x x z z)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_x tie_N23_z) (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_x tie_N23_z) x x z z)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z z))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (lap_passes_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x)))) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) z x z z)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x z z)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x x (tri x x z)) z)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_trans tie_refl tie_meet (lap_passes_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x)))) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x (tri x x x)) z)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x x z)))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (lap_passes_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x)))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri (tri z z (tri z z (tri z z z))) x x) x x x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z (tri z z (tri z z z))) x x (tri x x x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) z z x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z) z z x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x (tri x x (tri x x x))))))))))) (scale7_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z) w)

end

section passlap
variable {x X : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (n12_x : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 x) k3 k4) (tri k1 (tri k2 x k3) k4))
  (n12_X : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 X) k3 k4) (tri k1 (tri k2 X k3) k4))
  (n23_x : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 x k3) k4) (tri k1 k2 (tri x k3 k4)))
  (n23_X : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 X k3) k4) (tri k1 k2 (tri X k3 k4)))
  (pass_X : R (tri x x (tri x x (tri x x X))) (tri (tri (tri X x x) x x) x x))

include tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_X pass_X in
/-- the lap passes `x^6 X` when it passes `X`: with `nest12_tri`, `nest23_tri` at `x^6 X`, the hypotheses of
`lapstep_*` at the frame behind the lap are met from those at the frame -/
theorem pass_lapped :
    R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x X))))))
      (tri (tri (tri (tri x x (tri x x (tri x x X))) x x) x x) x x) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet pass_X
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri X x x) x x x)
    (tie_lift_x tie_refl tie_meet n12_x n23_x X x x (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri (tri x x (tri x x (tri x x X))) x x) x x x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri x x (tri x x (tri x x X))) x x (tri x x x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x n23_X)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x n23_X)) x x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x n23_X) x x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet n12_X n23_X x x x (tri x x (tri x x x)))))))))))

end passlap

end Tristar3
