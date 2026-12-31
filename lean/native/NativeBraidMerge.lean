module

prelude
public import NativeBraidLaw
public import Q6Quot

/-!
# The ties of the law of M carried to the merged frame

Each of M's ties at its own law (`NativeBraidLaw`), read at the merged frame `(X, Y, Z) = (xxz, yyx, zzy)` by one
application: its rules there are the kernel's theorems at that frame (`Q6Quot`): the form is the kernel's own, the
nesting at `X`, `Y`, `Z` is `mq_N12_*`, `mq_N23_*`, and M's four clauses are `mq_F1`, `mq_F2`, `mq_B1`, `mq_B2`.
So each of M's ties of the TriStar at its frame with words alone, but those of the nesting at every word, is a
theorem of the kernel's law at the merged frame, its name that of the tie after `merge_`. A clause behind M's, where a
chain uses one, reaches the kernel's pull-back behind through `mq_B1` and `mq_B2`.

Beside them, the theorems `kernel_*` are ties that the kernel's law derives at the frame itself, with no merge.

This is one direction: a tie of M holds at the merged frame. That the merged frame ties no two words that M keeps
apart is not stated here.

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

include tie_refl in
/-- `Braid.Centre3_srefl` at the merged frame -/
theorem merge_Centre3_srefl (a : Word) :
    R a
      a :=
  Braid.Centre3_srefl
    tie_refl a

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.Centre3_sF_xz_yx` at the merged frame -/
theorem merge_Centre3_sF_xz_yx (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri y y x) (tri x x z) w) :=
  Braid.Centre3_sF_xz_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.Centre3_sF_yx_zy` at the merged frame -/
theorem merge_Centre3_sF_yx_zy (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Centre3_sF_yx_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Centre3_sB_xz_yx` at the merged frame -/
theorem merge_Centre3_sB_xz_yx (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.Centre3_sB_xz_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Centre3_sB_yx_zy` at the merged frame -/
theorem merge_Centre3_sB_yx_zy (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri z z y) (tri y y x)) :=
  Braid.Centre3_sB_yx_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Centre3_sF_xz_zy` at the merged frame -/
theorem merge_Centre3_sF_xz_zy (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Centre3_sF_xz_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.Centre3_sF_yx_xz` at the merged frame -/
theorem merge_Centre3_sF_yx_xz (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Centre3_sF_yx_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.Centre3_sF_zy_yx` at the merged frame -/
theorem merge_Centre3_sF_zy_yx (w : Word) :
    R (tri (tri z z y) (tri y y x) w)
      (tri (tri y y x) (tri x x z) w) :=
  Braid.Centre3_sF_zy_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Centre3_sF_zy_xz` at the merged frame -/
theorem merge_Centre3_sF_zy_xz (w : Word) :
    R (tri (tri z z y) (tri y y x) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Centre3_sF_zy_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Centre3_sB_xz_zy` at the merged frame -/
theorem merge_Centre3_sB_xz_zy (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri z z y) (tri y y x)) :=
  Braid.Centre3_sB_xz_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Centre3_sB_yx_xz` at the merged frame -/
theorem merge_Centre3_sB_yx_xz (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Centre3_sB_yx_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Centre3_sB_zy_yx` at the merged frame -/
theorem merge_Centre3_sB_zy_yx (w : Word) :
    R (tri w (tri z z y) (tri y y x))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.Centre3_sB_zy_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Centre3_sB_zy_xz` at the merged frame -/
theorem merge_Centre3_sB_zy_xz (w : Word) :
    R (tri w (tri z z y) (tri y y x))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Centre3_sB_zy_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Centre3_atom_left` at the merged frame -/
theorem merge_Centre3_atom_left :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri y y x) (tri x x z)) :=
  Braid.Centre3_atom_left (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Centre3_atom_right` at the merged frame -/
theorem merge_Centre3_atom_right :
    R (tri (tri z z y) (tri x x z) (tri z z y))
      (tri (tri z z y) (tri y y x) (tri x x z)) :=
  Braid.Centre3_atom_right (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.Centre3_meet_duals` at the merged frame -/
theorem merge_Centre3_meet_duals :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  Braid.Centre3_meet_duals (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Centre3_meet_left` at the merged frame -/
theorem merge_Centre3_meet_left :
    R (tri (tri x x z) (tri y y x) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.Centre3_meet_left (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Centre3_meet_right` at the merged frame -/
theorem merge_Centre3_meet_right :
    R (tri (tri y y x) (tri z z y) (tri y y x))
      (tri (tri z z y) (tri y y x) (tri z z y)) :=
  Braid.Centre3_meet_right (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.Centre3_cross_x` at the merged frame -/
theorem merge_Centre3_cross_x :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  Braid.Centre3_cross_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.Centre3_cross_z` at the merged frame -/
theorem merge_Centre3_cross_z :
    R (tri (tri x x z) (tri z z y) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.Centre3_cross_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Centre3_cross_y` at the merged frame -/
theorem merge_Centre3_cross_y :
    R (tri (tri x x z) (tri z z y) (tri y y x))
      (tri (tri x x z) (tri x x z) (tri z z y)) :=
  Braid.Centre3_cross_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Centre3_lap_x` at the merged frame -/
theorem merge_Centre3_lap_x :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri x x z))))
      (tri (tri (tri (tri x x z) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Centre3_lap_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Centre3_lap_z` at the merged frame -/
theorem merge_Centre3_lap_z :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri z z y))))
      (tri (tri (tri (tri z z y) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Centre3_lap_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Centre3_lap_y` at the merged frame -/
theorem merge_Centre3_lap_y :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri y y x))))
      (tri (tri (tri (tri y y x) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Centre3_lap_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Centre3_xz3_zx3_front` at the merged frame -/
theorem merge_Centre3_xz3_zx3_front (w : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w)))
      (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) w))) :=
  Braid.Centre3_xz3_zx3_front (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Centre3_zx3_xz3_behind` at the merged frame -/
theorem merge_Centre3_zx3_xz3_behind (w : Word) :
    R (tri (tri (tri w (tri z z y) (tri x x z)) (tri z z y) (tri x x z)) (tri z z y) (tri x x z))
      (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Centre3_zx3_xz3_behind (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Cube3_cube_row_x` at the merged frame -/
theorem merge_Cube3_cube_row_x (W : Word) :
    R (tri (tri x x z) (tri x x z) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri y y x) W)))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Cube3_cube_row_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Cube3_row_cube_x` at the merged frame -/
theorem merge_Cube3_row_cube_x (W : Word) :
    R (tri (tri z z y) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W)))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Cube3_row_cube_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Cube3_cube_row_y` at the merged frame -/
theorem merge_Cube3_cube_row_y (W : Word) :
    R (tri (tri y y x) (tri y y x) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W)))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Cube3_cube_row_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Cube3_row_cube_y` at the merged frame -/
theorem merge_Cube3_row_cube_y (W : Word) :
    R (tri (tri x x z) (tri y y x) (tri (tri z z y) (tri y y x) (tri (tri y y x) (tri y y x) W)))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Cube3_row_cube_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Cube3_cube_row_z` at the merged frame -/
theorem merge_Cube3_cube_row_z (W : Word) :
    R (tri (tri z z y) (tri z z y) (tri (tri z z y) (tri y y x) (tri (tri z z y) (tri x x z) W)))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Cube3_cube_row_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Cube3_row_cube_z` at the merged frame -/
theorem merge_Cube3_row_cube_z (W : Word) :
    R (tri (tri y y x) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri z z y) (tri z z y) W)))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Cube3_row_cube_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Cube3_six_rows_x` at the merged frame -/
theorem merge_Cube3_six_rows_x (W : Word) :
    R (tri (tri x x z) (tri x x z) (tri (tri x x z) (tri x x z) (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri (tri y y x) (tri z z y) (tri (tri x x z) (tri y y x) W))))))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)))))) :=
  Braid.Cube3_six_rows_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Cube3_six_rows_y` at the merged frame -/
theorem merge_Cube3_six_rows_y (W : Word) :
    R (tri (tri y y x) (tri y y x) (tri (tri y y x) (tri y y x) (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri (tri z z y) (tri x x z) (tri (tri y y x) (tri z z y) W))))))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)))))) :=
  Braid.Cube3_six_rows_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Cube3_six_rows_z` at the merged frame -/
theorem merge_Cube3_six_rows_z (W : Word) :
    R (tri (tri z z y) (tri z z y) (tri (tri z z y) (tri z z y) (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri (tri x x z) (tri y y x) (tri (tri z z y) (tri x x z) W))))))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)))))) :=
  Braid.Cube3_six_rows_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl in
/-- `Braid.Letters3_erefl` at the merged frame -/
theorem merge_Letters3_erefl :
    R (tri x x z)
      (tri x x z) :=
  Braid.Letters3_erefl (x := (tri x x z))
    tie_refl

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_pturn_y` at the merged frame -/
theorem merge_Levels3_pturn_y :
    R (tri (tri y y x) (tri x x z) (tri y y x))
      (tri (tri x x z) (tri y y x) (tri x x z)) :=
  Braid.Levels3_pturn_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.Levels3_pturn_x` at the merged frame -/
theorem merge_Levels3_pturn_x :
    R (tri (tri y y x) (tri x x z) (tri x x z))
      (tri (tri z z y) (tri y y x) (tri x x z)) :=
  Braid.Levels3_pturn_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Levels3_pturn_z` at the merged frame -/
theorem merge_Levels3_pturn_z :
    R (tri (tri y y x) (tri x x z) (tri z z y))
      (tri (tri y y x) (tri y y x) (tri x x z)) :=
  Braid.Levels3_pturn_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_xy_f1` at the merged frame -/
theorem merge_Levels3_plvl_xy_f1 (w : Word) :
    R (tri (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) w)
      (tri (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) w) :=
  Braid.Levels3_plvl_xy_f1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_xy_f2` at the merged frame -/
theorem merge_Levels3_plvl_xy_f2 (w : Word) :
    R (tri (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) w)
      (tri (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) w) :=
  Braid.Levels3_plvl_xy_f2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_xy_b1` at the merged frame -/
theorem merge_Levels3_plvl_xy_b1 (w : Word) :
    R (tri w (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))))
      (tri w (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z)))) :=
  Braid.Levels3_plvl_xy_b1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_xy_b2` at the merged frame -/
theorem merge_Levels3_plvl_xy_b2 (w : Word) :
    R (tri w (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))))
      (tri w (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z)))) :=
  Braid.Levels3_plvl_xy_b2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_xz_f1` at the merged frame -/
theorem merge_Levels3_plvl_xz_f1 (w : Word) :
    R (tri (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) w)
      (tri (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) w) :=
  Braid.Levels3_plvl_xz_f1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_xz_f2` at the merged frame -/
theorem merge_Levels3_plvl_xz_f2 (w : Word) :
    R (tri (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) w)
      (tri (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) w) :=
  Braid.Levels3_plvl_xz_f2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_xz_b1` at the merged frame -/
theorem merge_Levels3_plvl_xz_b1 (w : Word) :
    R (tri w (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))))
      (tri w (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x)))) :=
  Braid.Levels3_plvl_xz_b1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_xz_b2` at the merged frame -/
theorem merge_Levels3_plvl_xz_b2 (w : Word) :
    R (tri w (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))))
      (tri w (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x)))) :=
  Braid.Levels3_plvl_xz_b2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_yz_f1` at the merged frame -/
theorem merge_Levels3_plvl_yz_f1 (w : Word) :
    R (tri (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) w)
      (tri (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) w) :=
  Braid.Levels3_plvl_yz_f1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_yz_f2` at the merged frame -/
theorem merge_Levels3_plvl_yz_f2 (w : Word) :
    R (tri (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) w)
      (tri (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) w) :=
  Braid.Levels3_plvl_yz_f2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_yz_b1` at the merged frame -/
theorem merge_Levels3_plvl_yz_b1 (w : Word) :
    R (tri w (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))))
      (tri w (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y)))) :=
  Braid.Levels3_plvl_yz_b1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plvl_yz_b2` at the merged frame -/
theorem merge_Levels3_plvl_yz_b2 (w : Word) :
    R (tri w (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))))
      (tri w (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y)))) :=
  Braid.Levels3_plvl_yz_b2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plap_x` at the merged frame -/
theorem merge_Levels3_plap_x :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri x x z))))
      (tri (tri (tri (tri x x z) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Levels3_plap_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plap_y` at the merged frame -/
theorem merge_Levels3_plap_y :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri y y x))))
      (tri (tri (tri (tri y y x) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Levels3_plap_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Levels3_plap_z` at the merged frame -/
theorem merge_Levels3_plap_z :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri z z y))))
      (tri (tri (tri (tri z z y) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Levels3_plap_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_pass_xz` at the merged frame -/
theorem merge_NF3_pass_xz (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)) :=
  Braid.NF3_pass_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.NF3_pass_xy` at the merged frame -/
theorem merge_NF3_pass_xy (W : Word) :
    R (tri (tri x x z) (tri y y x) (tri (tri y y x) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W)) :=
  Braid.NF3_pass_xy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.NF3_pass_xx` at the merged frame -/
theorem merge_NF3_pass_xx (W : Word) :
    R (tri (tri x x z) (tri x x z) (tri (tri y y x) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri y y x) W)) :=
  Braid.NF3_pass_xx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.NF3_pass_yz` at the merged frame -/
theorem merge_NF3_pass_yz (W : Word) :
    R (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) W)) :=
  Braid.NF3_pass_yz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.NF3_pass_yy` at the merged frame -/
theorem merge_NF3_pass_yy (W : Word) :
    R (tri (tri y y x) (tri y y x) (tri (tri y y x) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri z z y) W)) :=
  Braid.NF3_pass_yy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_pass_yx` at the merged frame -/
theorem merge_NF3_pass_yx (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri y y x) W)) :=
  Braid.NF3_pass_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.NF3_pass_zz` at the merged frame -/
theorem merge_NF3_pass_zz (W : Word) :
    R (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W)) :=
  Braid.NF3_pass_zz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_pass_zy` at the merged frame -/
theorem merge_NF3_pass_zy (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri y y x) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri z z y) W)) :=
  Braid.NF3_pass_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.NF3_pass_zx` at the merged frame -/
theorem merge_NF3_pass_zx (W : Word) :
    R (tri (tri z z y) (tri x x z) (tri (tri y y x) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri y y x) W)) :=
  Braid.NF3_pass_zx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_base4_xzxx` at the merged frame -/
theorem merge_NF3_base4_xzxx (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W)) :=
  Braid.NF3_base4_xzxx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_base4_xzxy` at the merged frame -/
theorem merge_NF3_base4_xzxy (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri y y x) W)) :=
  Braid.NF3_base4_xzxy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_base4_xzyy` at the merged frame -/
theorem merge_NF3_base4_xzyy (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri y y x) W)) :=
  Braid.NF3_base4_xzyy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_base4_xzyz` at the merged frame -/
theorem merge_NF3_base4_xzyz (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W)) :=
  Braid.NF3_base4_xzyz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_base4_xzzz` at the merged frame -/
theorem merge_NF3_base4_xzzz (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri z z y) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri z z y) W)) :=
  Braid.NF3_base4_xzzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_base4_xzzx` at the merged frame -/
theorem merge_NF3_base4_xzzx (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri z z y) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) W)) :=
  Braid.NF3_base4_xzzx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.NF3_base4_xyxx` at the merged frame -/
theorem merge_NF3_base4_xyxx (W : Word) :
    R (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)) :=
  Braid.NF3_base4_xyxx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.NF3_base4_xyxy` at the merged frame -/
theorem merge_NF3_base4_xyxy (W : Word) :
    R (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri y y x) W)) :=
  Braid.NF3_base4_xyxy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.NF3_base4_xxzz` at the merged frame -/
theorem merge_NF3_base4_xxzz (W : Word) :
    R (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W)) :=
  Braid.NF3_base4_xxzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.NF3_base4_xxzx` at the merged frame -/
theorem merge_NF3_base4_xxzx (W : Word) :
    R (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)) :=
  Braid.NF3_base4_xxzx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.NF3_base4_yzyy` at the merged frame -/
theorem merge_NF3_base4_yzyy (W : Word) :
    R (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)) :=
  Braid.NF3_base4_yzyy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.NF3_base4_yzyz` at the merged frame -/
theorem merge_NF3_base4_yzyz (W : Word) :
    R (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri z z y) W)) :=
  Braid.NF3_base4_yzyz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.NF3_base4_yyxx` at the merged frame -/
theorem merge_NF3_base4_yyxx (W : Word) :
    R (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) W)) :=
  Braid.NF3_base4_yyxx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.NF3_base4_yyxy` at the merged frame -/
theorem merge_NF3_base4_yyxy (W : Word) :
    R (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)) :=
  Braid.NF3_base4_yyxy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) W

include tie_refl in
/-- `Braid.NF3_base4_yxxx` at the merged frame -/
theorem merge_NF3_base4_yxxx (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W)) :=
  Braid.NF3_base4_yxxx (x := (tri x x z)) (y := (tri y y x))
    tie_refl W

include tie_refl in
/-- `Braid.NF3_base4_yxxy` at the merged frame -/
theorem merge_NF3_base4_yxxy (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri y y x) W)) :=
  Braid.NF3_base4_yxxy (x := (tri x x z)) (y := (tri y y x))
    tie_refl W

include tie_refl in
/-- `Braid.NF3_base4_yxyy` at the merged frame -/
theorem merge_NF3_base4_yxyy (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri y y x) W)) :=
  Braid.NF3_base4_yxyy (x := (tri x x z)) (y := (tri y y x))
    tie_refl W

include tie_refl in
/-- `Braid.NF3_base4_yxyz` at the merged frame -/
theorem merge_NF3_base4_yxyz (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W)) :=
  Braid.NF3_base4_yxyz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl W

include tie_refl in
/-- `Braid.NF3_base4_yxzz` at the merged frame -/
theorem merge_NF3_base4_yxzz (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri z z y) W)) :=
  Braid.NF3_base4_yxzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl W

include tie_refl in
/-- `Braid.NF3_base4_yxzx` at the merged frame -/
theorem merge_NF3_base4_yxzx (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) W)) :=
  Braid.NF3_base4_yxzx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.NF3_base4_zzyy` at the merged frame -/
theorem merge_NF3_base4_zzyy (W : Word) :
    R (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri y y x) W)) :=
  Braid.NF3_base4_zzyy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.NF3_base4_zzyz` at the merged frame -/
theorem merge_NF3_base4_zzyz (W : Word) :
    R (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)) :=
  Braid.NF3_base4_zzyz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_base4_zyxx` at the merged frame -/
theorem merge_NF3_base4_zyxx (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W)) :=
  Braid.NF3_base4_zyxx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_base4_zyxy` at the merged frame -/
theorem merge_NF3_base4_zyxy (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri y y x) W)) :=
  Braid.NF3_base4_zyxy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_base4_zyyy` at the merged frame -/
theorem merge_NF3_base4_zyyy (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri y y x) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri y y x) W)) :=
  Braid.NF3_base4_zyyy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_base4_zyyz` at the merged frame -/
theorem merge_NF3_base4_zyyz (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri y y x) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W)) :=
  Braid.NF3_base4_zyyz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_base4_zyzz` at the merged frame -/
theorem merge_NF3_base4_zyzz (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri z z y) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri z z y) W)) :=
  Braid.NF3_base4_zyzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_base4_zyzx` at the merged frame -/
theorem merge_NF3_base4_zyzx (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri z z y) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) W)) :=
  Braid.NF3_base4_zyzx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.NF3_base4_zxzz` at the merged frame -/
theorem merge_NF3_base4_zxzz (W : Word) :
    R (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)) :=
  Braid.NF3_base4_zxzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.NF3_base4_zxzx` at the merged frame -/
theorem merge_NF3_base4_zxzx (W : Word) :
    R (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W)) :=
  Braid.NF3_base4_zxzx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_base3_xzx` at the merged frame -/
theorem merge_NF3_base3_xzx :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri x x z)) :=
  Braid.NF3_base3_xzx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_base3_xzy` at the merged frame -/
theorem merge_NF3_base3_xzy :
    R (tri (tri x x z) (tri z z y) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.NF3_base3_xzy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_base3_xzz` at the merged frame -/
theorem merge_NF3_base3_xzz :
    R (tri (tri x x z) (tri z z y) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.NF3_base3_xzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.NF3_base3_xyx` at the merged frame -/
theorem merge_NF3_base3_xyx :
    R (tri (tri x x z) (tri y y x) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.NF3_base3_xyx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.NF3_base3_xxz` at the merged frame -/
theorem merge_NF3_base3_xxz :
    R (tri (tri x x z) (tri x x z) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.NF3_base3_xxz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.NF3_base3_yzy` at the merged frame -/
theorem merge_NF3_base3_yzy :
    R (tri (tri y y x) (tri z z y) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.NF3_base3_yzy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.NF3_base3_yyx` at the merged frame -/
theorem merge_NF3_base3_yyx :
    R (tri (tri y y x) (tri y y x) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.NF3_base3_yyx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl in
/-- `Braid.NF3_base3_yxx` at the merged frame -/
theorem merge_NF3_base3_yxx :
    R (tri (tri y y x) (tri x x z) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri x x z)) :=
  Braid.NF3_base3_yxx (x := (tri x x z)) (y := (tri y y x))
    tie_refl

include tie_refl in
/-- `Braid.NF3_base3_yxy` at the merged frame -/
theorem merge_NF3_base3_yxy :
    R (tri (tri y y x) (tri x x z) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.NF3_base3_yxy (x := (tri x x z)) (y := (tri y y x))
    tie_refl

include tie_refl in
/-- `Braid.NF3_base3_yxz` at the merged frame -/
theorem merge_NF3_base3_yxz :
    R (tri (tri y y x) (tri x x z) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.NF3_base3_yxz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.NF3_base3_zzy` at the merged frame -/
theorem merge_NF3_base3_zzy :
    R (tri (tri z z y) (tri z z y) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri x x z)) :=
  Braid.NF3_base3_zzy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_base3_zyx` at the merged frame -/
theorem merge_NF3_base3_zyx :
    R (tri (tri z z y) (tri y y x) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri x x z)) :=
  Braid.NF3_base3_zyx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_base3_zyy` at the merged frame -/
theorem merge_NF3_base3_zyy :
    R (tri (tri z z y) (tri y y x) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.NF3_base3_zyy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.NF3_base3_zyz` at the merged frame -/
theorem merge_NF3_base3_zyz :
    R (tri (tri z z y) (tri y y x) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.NF3_base3_zyz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.NF3_base3_zxz` at the merged frame -/
theorem merge_NF3_base3_zxz :
    R (tri (tri z z y) (tri x x z) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri x x z)) :=
  Braid.NF3_base3_zxz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_centre_meets_front` at the merged frame -/
theorem merge_NF3_centre_meets_front (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri y y x) (tri x x z) w) :=
  Braid.NF3_centre_meets_front (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.NF3_centre_meets_back` at the merged frame -/
theorem merge_NF3_centre_meets_back (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.NF3_centre_meets_back (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.NF3_centre_turns_A` at the merged frame -/
theorem merge_NF3_centre_turns_A (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri x x z) P W))
      (tri (tri z z y) (tri z z y) (tri (tri y y x) P W)) :=
  Braid.NF3_centre_turns_A (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.NF3_centre_turns_B` at the merged frame -/
theorem merge_NF3_centre_turns_B (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri z z y) P W))
      (tri (tri y y x) (tri z z y) (tri (tri y y x) P W)) :=
  Braid.NF3_centre_turns_B (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.NF3_centre_turns_C` at the merged frame -/
theorem merge_NF3_centre_turns_C (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) P W))
      (tri (tri x x z) (tri z z y) (tri (tri y y x) P W)) :=
  Braid.NF3_centre_turns_C (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) P W

include tie_refl in
/-- `Braid.Nest3_ltrefl` at the merged frame -/
theorem merge_Nest3_ltrefl (a : Word) :
    R a
      a :=
  Braid.Nest3_ltrefl
    tie_refl a

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.Nest3_ltF1` at the merged frame -/
theorem merge_Nest3_ltF1 (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Nest3_ltF1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Nest3_ltF2` at the merged frame -/
theorem merge_Nest3_ltF2 (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Nest3_ltF2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Nest3_ltB1` at the merged frame -/
theorem merge_Nest3_ltB1 (w : Word) :
    R (tri w (tri z z y) (tri y y x))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Nest3_ltB1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Nest3_ltB2` at the merged frame -/
theorem merge_Nest3_ltB2 (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.Nest3_ltB2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z in
/-- `Braid.Rung3_step_in` at the merged frame -/
theorem merge_Rung3_step_in (u : Word) (c : Word) (v : Word) :
    R (tri u (tri (tri x x z) (tri z z y) c) v)
      (tri (tri u (tri x x z) (tri z z y)) c v) :=
  Braid.Rung3_step_in (x := (tri x x z)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) u c v

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Rung3_half_l1` at the merged frame -/
theorem merge_Rung3_half_l1 (w : Word) :
    R (tri (tri (tri x x z) (tri x x z) (tri z z y)) (tri (tri x x z) (tri z z y) (tri y y x)) w)
      (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w))) :=
  Braid.Rung3_half_l1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.Rung3_half_l2` at the merged frame -/
theorem merge_Rung3_half_l2 (w : Word) :
    R (tri (tri (tri y y x) (tri x x z) (tri z z y)) (tri (tri x x z) (tri z z y) (tri z z y)) w)
      (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w))) :=
  Braid.Rung3_half_l2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Rung3_half_l3` at the merged frame -/
theorem merge_Rung3_half_l3 (w : Word) :
    R (tri (tri (tri z z y) (tri x x z) (tri z z y)) (tri (tri x x z) (tri z z y) (tri x x z)) w)
      (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w))) :=
  Braid.Rung3_half_l3 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Rung3_half_r1` at the merged frame -/
theorem merge_Rung3_half_r1 (w : Word) :
    R (tri w (tri (tri x x z) (tri z z y) (tri y y x)) (tri (tri x x z) (tri x x z) (tri z z y)))
      (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Rung3_half_r1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Rung3_half_r2` at the merged frame -/
theorem merge_Rung3_half_r2 (w : Word) :
    R (tri w (tri (tri x x z) (tri z z y) (tri z z y)) (tri (tri y y x) (tri x x z) (tri z z y)))
      (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Rung3_half_r2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl tie_meet tie_cong (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y) (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z) (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y) (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z in
/-- `Braid.Rung3_half_r3` at the merged frame -/
theorem merge_Rung3_half_r3 (w : Word) :
    R (tri w (tri (tri x x z) (tri z z y) (tri x x z)) (tri (tri z z y) (tri x x z) (tri z z y)))
      (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Rung3_half_r3 (x := (tri x x z)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Rung3_turn_l1` at the merged frame -/
theorem merge_Rung3_turn_l1 (w : Word) :
    R (tri (tri (tri (tri y y x) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri y y x))) w)
      (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w))))) :=
  Braid.Rung3_turn_l1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Rung3_turn_l2` at the merged frame -/
theorem merge_Rung3_turn_l2 (w : Word) :
    R (tri (tri (tri (tri x x z) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri x x z))) w)
      (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w))))) :=
  Braid.Rung3_turn_l2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Rung3_turn_l3` at the merged frame -/
theorem merge_Rung3_turn_l3 (w : Word) :
    R (tri (tri (tri (tri z z y) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri z z y))) w)
      (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w))))) :=
  Braid.Rung3_turn_l3 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z in
/-- `Braid.Rung3_turn_r1` at the merged frame -/
theorem merge_Rung3_turn_r1 (w : Word) :
    R (tri w (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri x x z))) (tri (tri (tri z z y) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)))
      (tri (tri (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Rung3_turn_r1 (x := (tri x x z)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Rung3_turn_r2` at the merged frame -/
theorem merge_Rung3_turn_r2 (w : Word) :
    R (tri w (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri z z y))) (tri (tri (tri y y x) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)))
      (tri (tri (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Rung3_turn_r2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl tie_meet tie_cong (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y) (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z) (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y) (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Rung3_turn_r3` at the merged frame -/
theorem merge_Rung3_turn_r3 (w : Word) :
    R (tri w (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri y y x))) (tri (tri (tri x x z) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)))
      (tri (tri (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Rung3_turn_r3 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Rung3_pure1` at the merged frame -/
theorem merge_Rung3_pure1 (w : Word) :
    R (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri x x z) w)))
      (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w))) :=
  Braid.Rung3_pure1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.Rung3_pure2` at the merged frame -/
theorem merge_Rung3_pure2 (w : Word) :
    R (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri z z y) w)))
      (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w))) :=
  Braid.Rung3_pure2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Rung3_pure3` at the merged frame -/
theorem merge_Rung3_pure3 (w : Word) :
    R (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri y y x) w)))
      (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w))) :=
  Braid.Rung3_pure3 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl in
/-- `Braid.Tri3_erefl` at the merged frame -/
theorem merge_Tri3_erefl (w : Word) :
    R w
      w :=
  Braid.Tri3_erefl
    tie_refl w

include tie_refl in
/-- `Braid.Tri3_trefl` at the merged frame -/
theorem merge_Tri3_trefl (w : Word) :
    R w
      w :=
  Braid.Tri3_trefl
    tie_refl w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.Tri3_tF1` at the merged frame -/
theorem merge_Tri3_tF1 (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Tri3_tF1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Tri3_tF2` at the merged frame -/
theorem merge_Tri3_tF2 (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Tri3_tF2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Tri3_tB1` at the merged frame -/
theorem merge_Tri3_tB1 (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Tri3_tB1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_tB2` at the merged frame -/
theorem merge_Tri3_tB2 (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri z z y) (tri y y x)) :=
  Braid.Tri3_tB2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.Tri3_tF_yx_xz` at the merged frame -/
theorem merge_Tri3_tF_yx_xz (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Tri3_tF_yx_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.Tri3_tF_yx_zy` at the merged frame -/
theorem merge_Tri3_tF_yx_zy (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Tri3_tF_yx_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.Tri3_tF_xz_yx` at the merged frame -/
theorem merge_Tri3_tF_xz_yx (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri y y x) (tri x x z) w) :=
  Braid.Tri3_tF_xz_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Tri3_tF_xz_zy` at the merged frame -/
theorem merge_Tri3_tF_xz_zy (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Tri3_tF_xz_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `Braid.Tri3_tF_zy_yx` at the merged frame -/
theorem merge_Tri3_tF_zy_yx (w : Word) :
    R (tri (tri z z y) (tri y y x) w)
      (tri (tri y y x) (tri x x z) w) :=
  Braid.Tri3_tF_zy_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Tri3_tF_zy_xz` at the merged frame -/
theorem merge_Tri3_tF_zy_xz (w : Word) :
    R (tri (tri z z y) (tri y y x) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Tri3_tF_zy_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Tri3_tB_yx_xz` at the merged frame -/
theorem merge_Tri3_tB_yx_xz (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Tri3_tB_yx_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_tB_yx_zy` at the merged frame -/
theorem merge_Tri3_tB_yx_zy (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri z z y) (tri y y x)) :=
  Braid.Tri3_tB_yx_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Tri3_tB_xz_yx` at the merged frame -/
theorem merge_Tri3_tB_xz_yx (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.Tri3_tB_xz_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_tB_xz_zy` at the merged frame -/
theorem merge_Tri3_tB_xz_zy (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri z z y) (tri y y x)) :=
  Braid.Tri3_tB_xz_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_tB_zy_yx` at the merged frame -/
theorem merge_Tri3_tB_zy_yx (w : Word) :
    R (tri w (tri z z y) (tri y y x))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.Tri3_tB_zy_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_tB_zy_xz` at the merged frame -/
theorem merge_Tri3_tB_zy_xz (w : Word) :
    R (tri w (tri z z y) (tri y y x))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Tri3_tB_zy_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.Tri3_meet_xz` at the merged frame -/
theorem merge_Tri3_meet_xz :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  Braid.Tri3_meet_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_meet_xy` at the merged frame -/
theorem merge_Tri3_meet_xy :
    R (tri (tri x x z) (tri y y x) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.Tri3_meet_xy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_meet_yz` at the merged frame -/
theorem merge_Tri3_meet_yz :
    R (tri (tri y y x) (tri z z y) (tri y y x))
      (tri (tri z z y) (tri y y x) (tri z z y)) :=
  Braid.Tri3_meet_yz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Tri3_tristar_xz` at the merged frame -/
theorem merge_Tri3_tristar_xz :
    R (tri (tri z z y) (tri y y x) (tri x x z))
      (tri (tri x x z) (tri z z y) (tri x x z)) :=
  Braid.Tri3_tristar_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Tri3_tristar_zz` at the merged frame -/
theorem merge_Tri3_tristar_zz :
    R (tri (tri z z y) (tri y y x) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  Braid.Tri3_tristar_zz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_turn_x` at the merged frame -/
theorem merge_Tri3_turn_x (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri x x z) P W))
      (tri (tri z z y) (tri z z y) (tri (tri y y x) P W)) :=
  Braid.Tri3_turn_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_turn_z` at the merged frame -/
theorem merge_Tri3_turn_z (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri z z y) P W))
      (tri (tri y y x) (tri z z y) (tri (tri y y x) P W)) :=
  Braid.Tri3_turn_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.Tri3_turn_y` at the merged frame -/
theorem merge_Tri3_turn_y (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) P W))
      (tri (tri x x z) (tri z z y) (tri (tri y y x) P W)) :=
  Braid.Tri3_turn_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_lap_xz_comb` at the merged frame -/
theorem merge_Tri3_lap_xz_comb (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) W)))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Tri3_lap_xz_comb (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_lap_xy_comb` at the merged frame -/
theorem merge_Tri3_lap_xy_comb (W : Word) :
    R (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri x x z) (tri (tri y y x) (tri x x z) W)))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Tri3_lap_xy_comb (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_lap_yz_comb` at the merged frame -/
theorem merge_Tri3_lap_yz_comb (W : Word) :
    R (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri y y x) (tri (tri z z y) (tri y y x) W)))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Tri3_lap_yz_comb (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_lap_central_x` at the merged frame -/
theorem merge_Tri3_lap_central_x (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri x x z) P W))))
      (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri (tri z z y) P W)))) :=
  Braid.Tri3_lap_central_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_lap_central_y` at the merged frame -/
theorem merge_Tri3_lap_central_y (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) P W))))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri (tri z z y) P W)))) :=
  Braid.Tri3_lap_central_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_lap_central_z` at the merged frame -/
theorem merge_Tri3_lap_central_z (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri z z y) P W))))
      (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri (tri z z y) P W)))) :=
  Braid.Tri3_lap_central_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_lap_xz` at the merged frame -/
theorem merge_Tri3_lap_xz (W : Word) :
    R (tri (tri (tri x x z) (tri z z y) (tri x x z)) (tri (tri x x z) (tri z z y) (tri x x z)) W)
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Tri3_lap_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_lap_xy` at the merged frame -/
theorem merge_Tri3_lap_xy (W : Word) :
    R (tri (tri (tri x x z) (tri y y x) (tri x x z)) (tri (tri x x z) (tri y y x) (tri x x z)) W)
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Tri3_lap_xy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_lap_yz` at the merged frame -/
theorem merge_Tri3_lap_yz (W : Word) :
    R (tri (tri (tri y y x) (tri z z y) (tri y y x)) (tri (tri y y x) (tri z z y) (tri y y x)) W)
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Tri3_lap_yz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_one_lap` at the merged frame -/
theorem merge_Tri3_one_lap (W : Word) :
    R (tri (tri (tri x x z) (tri z z y) (tri x x z)) (tri (tri x x z) (tri z z y) (tri x x z)) W)
      (tri (tri (tri x x z) (tri y y x) (tri x x z)) (tri (tri x x z) (tri y y x) (tri x x z)) W) :=
  Braid.Tri3_one_lap (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `Braid.Tri3_meet_turn_xz` at the merged frame -/
theorem merge_Tri3_meet_turn_xz :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri x x z)) :=
  Braid.Tri3_meet_turn_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_meet_turn_xz'` at the merged frame -/
theorem merge_Tri3_meet_turn_xz' :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri z z y) (tri y y x)) :=
  Braid.Tri3_meet_turn_xz' (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `Braid.Tri3_meet_turn_xy` at the merged frame -/
theorem merge_Tri3_meet_turn_xy :
    R (tri (tri x x z) (tri y y x) (tri x x z))
      (tri (tri x x z) (tri z z y) (tri y y x)) :=
  Braid.Tri3_meet_turn_xy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_meet_turn_yz` at the merged frame -/
theorem merge_Tri3_meet_turn_yz :
    R (tri (tri y y x) (tri z z y) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.Tri3_meet_turn_yz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Tri3_count3_zyy` at the merged frame -/
theorem merge_Tri3_count3_zyy :
    R (tri (tri z z y) (tri y y x) (tri y y x))
      (tri (tri x x z) (tri z z y) (tri y y x)) :=
  Braid.Tri3_count3_zyy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_count3_xxz` at the merged frame -/
theorem merge_Tri3_count3_xxz :
    R (tri (tri x x z) (tri x x z) (tri z z y))
      (tri (tri x x z) (tri z z y) (tri y y x)) :=
  Braid.Tri3_count3_xxz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Tri3_count3_xzz` at the merged frame -/
theorem merge_Tri3_count3_xzz :
    R (tri (tri x x z) (tri z z y) (tri z z y))
      (tri (tri z z y) (tri y y x) (tri z z y)) :=
  Braid.Tri3_count3_xzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `Braid.Tri3_count3_yyx` at the merged frame -/
theorem merge_Tri3_count3_yyx :
    R (tri (tri y y x) (tri y y x) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.Tri3_count3_yyx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `Braid.Tri3_ABC_meet` at the merged frame -/
theorem merge_Tri3_ABC_meet :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  Braid.Tri3_ABC_meet (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `Braid.Tri3_ABC_tristar` at the merged frame -/
theorem merge_Tri3_ABC_tristar :
    R (tri (tri z z y) (tri y y x) (tri x x z))
      (tri (tri x x z) (tri z z y) (tri x x z)) :=
  Braid.Tri3_ABC_tristar (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `Braid.Tri3_ABC_lap` at the merged frame -/
theorem merge_Tri3_ABC_lap (W : Word) :
    R (tri (tri (tri x x z) (tri z z y) (tri x x z)) (tri (tri x x z) (tri z z y) (tri x x z)) W)
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W))) :=
  Braid.Tri3_ABC_lap (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z in
/-- `Braid.Twelve3_wclose_comb_x` at the merged frame -/
theorem merge_Twelve3_wclose_comb_x (w' : Word) :
    R (tri (tri (tri w' (tri y y x) (tri z z y)) (tri x x z) (tri y y x)) (tri z z y) (tri x x z))
      (tri w' (tri y y x) (tri (tri z z y) (tri x x z) (tri (tri y y x) (tri z z y) (tri x x z)))) :=
  Braid.Twelve3_wclose_comb_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) w'

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z in
/-- `Braid.Twelve3_wclose_comb_x'` at the merged frame -/
theorem merge_Twelve3_wclose_comb_x' (w' : Word) :
    R (tri (tri (tri w' (tri z z y) (tri z z y)) (tri z z y) (tri z z y)) (tri z z y) (tri z z y))
      (tri w' (tri z z y) (tri (tri z z y) (tri z z y) (tri (tri z z y) (tri z z y) (tri z z y)))) :=
  Braid.Twelve3_wclose_comb_x' (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) w'

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y in
/-- `Braid.Twelve3_wclose_comb_y` at the merged frame -/
theorem merge_Twelve3_wclose_comb_y (w' : Word) :
    R (tri (tri (tri w' (tri x x z) (tri y y x)) (tri z z y) (tri x x z)) (tri y y x) (tri z z y))
      (tri w' (tri x x z) (tri (tri y y x) (tri z z y) (tri (tri x x z) (tri y y x) (tri z z y)))) :=
  Braid.Twelve3_wclose_comb_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y) w'

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y in
/-- `Braid.Twelve3_wclose_comb_y'` at the merged frame -/
theorem merge_Twelve3_wclose_comb_y' (w' : Word) :
    R (tri (tri (tri w' (tri y y x) (tri y y x)) (tri y y x) (tri y y x)) (tri y y x) (tri y y x))
      (tri w' (tri y y x) (tri (tri y y x) (tri y y x) (tri (tri y y x) (tri y y x) (tri y y x)))) :=
  Braid.Twelve3_wclose_comb_y' (y := (tri y y x))
    tie_refl
    tie_meet
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y) w'

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z in
/-- `Braid.Twelve3_wclose_comb_z` at the merged frame -/
theorem merge_Twelve3_wclose_comb_z (w' : Word) :
    R (tri (tri (tri w' (tri z z y) (tri x x z)) (tri y y x) (tri z z y)) (tri x x z) (tri y y x))
      (tri w' (tri z z y) (tri (tri x x z) (tri y y x) (tri (tri z z y) (tri x x z) (tri y y x)))) :=
  Braid.Twelve3_wclose_comb_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) w'

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x in
/-- `Braid.Twelve3_wclose_comb_z'` at the merged frame -/
theorem merge_Twelve3_wclose_comb_z' (w' : Word) :
    R (tri (tri (tri w' (tri x x z) (tri x x z)) (tri x x z) (tri x x z)) (tri x x z) (tri x x z))
      (tri w' (tri x x z) (tri (tri x x z) (tri x x z) (tri (tri x x z) (tri x x z) (tri x x z)))) :=
  Braid.Twelve3_wclose_comb_z' (x := (tri x x z))
    tie_refl
    tie_meet
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x) w'

include tie_refl in
theorem kernel_Rules3_qrefl (w : Word) :
    R w
      w :=
  (tie_refl w)

include tie_refl tie_meet tie_F_zxxx in
theorem kernel_Rules3_qF_xy (w : Word) :
    R (tri x x (tri x y w))
      (tri z x (tri x x w)) :=
  (tie_back tie_refl tie_meet (tie_F_zxxx w))

include tie_refl tie_meet tie_F_yxxx in
theorem kernel_Rules3_qF_xz (w : Word) :
    R (tri x x (tri x z w))
      (tri y x (tri x x w)) :=
  (tie_back tie_refl tie_meet (tie_F_yxxx w))

include tie_refl tie_meet tie_F_zyyy in
theorem kernel_Rules3_qF_yx (w : Word) :
    R (tri y y (tri y x w))
      (tri z y (tri y y w)) :=
  (tie_back tie_refl tie_meet (tie_F_zyyy w))

include tie_refl tie_meet tie_F_xyyy in
theorem kernel_Rules3_qF_yz (w : Word) :
    R (tri y y (tri y z w))
      (tri x y (tri y y w)) :=
  (tie_back tie_refl tie_meet (tie_F_xyyy w))

include tie_refl tie_meet tie_F_yzzz in
theorem kernel_Rules3_qF_zx (w : Word) :
    R (tri z z (tri z x w))
      (tri y z (tri z z w)) :=
  (tie_back tie_refl tie_meet (tie_F_yzzz w))

include tie_refl tie_meet tie_F_xzzz in
theorem kernel_Rules3_qF_zy (w : Word) :
    R (tri z z (tri z y w))
      (tri x z (tri z z w)) :=
  (tie_back tie_refl tie_meet (tie_F_xzzz w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zxxx tie_pbB_x in
theorem kernel_Rules3_qB_xy (w : Word) :
    R (tri (tri w x x) x y)
      (tri (tri w z x) x x) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w x x y)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w x x y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w z x x)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_pbB_x in
theorem kernel_Rules3_qB_xz (w : Word) :
    R (tri (tri w x x) x z)
      (tri (tri w y x) x x) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w x x z)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w x x z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x) w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x x)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y in
theorem kernel_Rules3_qB_yx (w : Word) :
    R (tri (tri w y y) y x)
      (tri (tri w z y) y y) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w y y x)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w y y x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y) w))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w z y y)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w z y y))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_F_xyyy tie_pbB_y in
theorem kernel_Rules3_qB_yz (w : Word) :
    R (tri (tri w y y) y z)
      (tri (tri w x y) y y) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w y y z)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w y y z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_xyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y) w))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w x y y)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_z tie_F_yzzz tie_pbB_z in
theorem kernel_Rules3_qB_zx (w : Word) :
    R (tri (tri w z z) z x)
      (tri (tri w y z) z z) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w z z x)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w z z x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yzzz tie_pbB_z) w))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w y z z)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w y z z))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z tie_F_xzzz tie_pbB_z in
theorem kernel_Rules3_qB_zy (w : Word) :
    R (tri (tri w z z) z y)
      (tri (tri w x z) z z) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w z z y)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w z z y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) w))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x z z)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x z z))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
theorem kernel_Twist3_square_xy (W : Word) :
    R (tri x x (tri x x (tri x x W)))
      (tri y y (tri y y (tri y y W))) :=
  ((tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
theorem kernel_Twist3_square_xy_back (W : Word) :
    R (tri (tri (tri W z z) z z) z z)
      (tri (tri (tri W y y) y y) y y) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri W z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z W z z (tri z z z)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri W z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z W z z (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) W))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri W y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y W y y (tri y y y)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri W y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y W y y (tri y y y))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
theorem kernel_Twist3_square_yz (W : Word) :
    R (tri y y (tri y y (tri y y W)))
      (tri z z (tri z z (tri z z W))) :=
  ((tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
theorem kernel_Twist3_square_yz_back (W : Word) :
    R (tri (tri (tri W y y) y y) y y)
      (tri (tri (tri W x x) x x) x x) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri W y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y W y y (tri y y y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri W y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y W y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) W))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri W x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x W x x (tri x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri W x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x W x x (tri x x x))))))

end

end Tristar3
