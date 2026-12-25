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
theorem of the kernel's law at the merged frame, `merge_<module>_<name>`. A clause behind M's, where a chain uses
one, reaches the kernel's pull-back behind through `mq_B1` and `mq_B2`.

Beside them, the ties of `QTie` (`braid/Posits3`, the kernel's cube clauses at the frame with the nesting at every
word and the read-back at every pair): each of its ties at its frame with words alone whose chain needs neither is a
theorem of the kernel's law at the same frame, with no merge, `kernel_<module>_<name>`. Its ties of the nesting at
every word (`qN12` of `Posits3`, `qN23` of `Posits3`, `qlift` of `Twist3`) are not written.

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
/-- `srefl` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_srefl` -/
theorem merge_Centre3_srefl (a : Word) :
    R a
      a :=
  Braid.Centre3_srefl
    tie_refl a

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `sF_xz_yx` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sF_xz_yx` -/
theorem merge_Centre3_sF_xz_yx (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri y y x) (tri x x z) w) :=
  Braid.Centre3_sF_xz_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `sF_yx_zy` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sF_yx_zy` -/
theorem merge_Centre3_sF_yx_zy (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Centre3_sF_yx_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `sB_xz_yx` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sB_xz_yx` -/
theorem merge_Centre3_sB_xz_yx (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.Centre3_sB_xz_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `sB_yx_zy` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sB_yx_zy` -/
theorem merge_Centre3_sB_yx_zy (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri z z y) (tri y y x)) :=
  Braid.Centre3_sB_yx_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `sF_xz_zy` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sF_xz_zy` -/
theorem merge_Centre3_sF_xz_zy (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Centre3_sF_xz_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `sF_yx_xz` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sF_yx_xz` -/
theorem merge_Centre3_sF_yx_xz (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Centre3_sF_yx_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `sF_zy_yx` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sF_zy_yx` -/
theorem merge_Centre3_sF_zy_yx (w : Word) :
    R (tri (tri z z y) (tri y y x) w)
      (tri (tri y y x) (tri x x z) w) :=
  Braid.Centre3_sF_zy_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `sF_zy_xz` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sF_zy_xz` -/
theorem merge_Centre3_sF_zy_xz (w : Word) :
    R (tri (tri z z y) (tri y y x) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Centre3_sF_zy_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `sB_xz_zy` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sB_xz_zy` -/
theorem merge_Centre3_sB_xz_zy (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri z z y) (tri y y x)) :=
  Braid.Centre3_sB_xz_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `sB_yx_xz` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sB_yx_xz` -/
theorem merge_Centre3_sB_yx_xz (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Centre3_sB_yx_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `sB_zy_yx` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sB_zy_yx` -/
theorem merge_Centre3_sB_zy_yx (w : Word) :
    R (tri w (tri z z y) (tri y y x))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.Centre3_sB_zy_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `sB_zy_xz` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_sB_zy_xz` -/
theorem merge_Centre3_sB_zy_xz (w : Word) :
    R (tri w (tri z z y) (tri y y x))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Centre3_sB_zy_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `atom_left` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_atom_left` -/
theorem merge_Centre3_atom_left :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri y y x) (tri x x z)) :=
  Braid.Centre3_atom_left (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `atom_right` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_atom_right` -/
theorem merge_Centre3_atom_right :
    R (tri (tri z z y) (tri x x z) (tri z z y))
      (tri (tri z z y) (tri y y x) (tri x x z)) :=
  Braid.Centre3_atom_right (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `meet_duals` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_meet_duals` -/
theorem merge_Centre3_meet_duals :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  Braid.Centre3_meet_duals (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `meet_left` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_meet_left` -/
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
/-- `meet_right` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_meet_right` -/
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
/-- `cross_x` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_cross_x` -/
theorem merge_Centre3_cross_x :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  Braid.Centre3_cross_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `cross_z` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_cross_z` -/
theorem merge_Centre3_cross_z :
    R (tri (tri x x z) (tri z z y) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.Centre3_cross_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `cross_y` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_cross_y` -/
theorem merge_Centre3_cross_y :
    R (tri (tri x x z) (tri z z y) (tri y y x))
      (tri (tri x x z) (tri x x z) (tri z z y)) :=
  Braid.Centre3_cross_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `lap_x` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_lap_x` -/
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
/-- `lap_z` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_lap_z` -/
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
/-- `lap_y` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_lap_y` -/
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
/-- `undo3_meet` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_undo3_meet` -/
theorem merge_Centre3_undo3_meet (w : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) w)))
      (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) w))) :=
  Braid.Centre3_undo3_meet (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `odnu3_meet` of `braid/Centre3` at the merged frame, by one application of `Braid.Centre3_odnu3_meet` -/
theorem merge_Centre3_odnu3_meet (w : Word) :
    R (tri (tri (tri w (tri z z y) (tri x x z)) (tri z z y) (tri x x z)) (tri z z y) (tri x x z))
      (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Centre3_odnu3_meet (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `cube_row_x` of `braid/Cube3` at the merged frame, by one application of `Braid.Cube3_cube_row_x` -/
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
/-- `row_cube_x` of `braid/Cube3` at the merged frame, by one application of `Braid.Cube3_row_cube_x` -/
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
/-- `cube_row_y` of `braid/Cube3` at the merged frame, by one application of `Braid.Cube3_cube_row_y` -/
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
/-- `row_cube_y` of `braid/Cube3` at the merged frame, by one application of `Braid.Cube3_row_cube_y` -/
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
/-- `cube_row_z` of `braid/Cube3` at the merged frame, by one application of `Braid.Cube3_cube_row_z` -/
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
/-- `row_cube_z` of `braid/Cube3` at the merged frame, by one application of `Braid.Cube3_row_cube_z` -/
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
/-- `six_rows_x` of `braid/Cube3` at the merged frame, by one application of `Braid.Cube3_six_rows_x` -/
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
/-- `six_rows_y` of `braid/Cube3` at the merged frame, by one application of `Braid.Cube3_six_rows_y` -/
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
/-- `six_rows_z` of `braid/Cube3` at the merged frame, by one application of `Braid.Cube3_six_rows_z` -/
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
/-- `erefl` of `braid/Letters3` at the merged frame, by one application of `Braid.Letters3_erefl` -/
theorem merge_Letters3_erefl :
    R (tri x x z)
      (tri x x z) :=
  Braid.Letters3_erefl (x := (tri x x z))
    tie_refl

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `pturn_y` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_pturn_y` -/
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
/-- `pturn_x` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_pturn_x` -/
theorem merge_Levels3_pturn_x :
    R (tri (tri y y x) (tri x x z) (tri x x z))
      (tri (tri z z y) (tri y y x) (tri x x z)) :=
  Braid.Levels3_pturn_x (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `pturn_z` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_pturn_z` -/
theorem merge_Levels3_pturn_z :
    R (tri (tri y y x) (tri x x z) (tri z z y))
      (tri (tri y y x) (tri y y x) (tri x x z)) :=
  Braid.Levels3_pturn_z (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `plvl_xy_f1` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_xy_f1` -/
theorem merge_Levels3_plvl_xy_f1 (w : Word) :
    R (tri (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) w)
      (tri (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) w) :=
  Braid.Levels3_plvl_xy_f1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_xy_f2` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_xy_f2` -/
theorem merge_Levels3_plvl_xy_f2 (w : Word) :
    R (tri (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) w)
      (tri (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) w) :=
  Braid.Levels3_plvl_xy_f2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_xy_b1` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_xy_b1` -/
theorem merge_Levels3_plvl_xy_b1 (w : Word) :
    R (tri w (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))))
      (tri w (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z)))) :=
  Braid.Levels3_plvl_xy_b1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_xy_b2` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_xy_b2` -/
theorem merge_Levels3_plvl_xy_b2 (w : Word) :
    R (tri w (tri (tri y y x) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))))
      (tri w (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z))) (tri (tri x x z) (tri y y x) (tri (tri x x z) (tri y y x) (tri x x z)))) :=
  Braid.Levels3_plvl_xy_b2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_xz_f1` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_xz_f1` -/
theorem merge_Levels3_plvl_xz_f1 (w : Word) :
    R (tri (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) w)
      (tri (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) w) :=
  Braid.Levels3_plvl_xz_f1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_xz_f2` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_xz_f2` -/
theorem merge_Levels3_plvl_xz_f2 (w : Word) :
    R (tri (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) w)
      (tri (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) w) :=
  Braid.Levels3_plvl_xz_f2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_xz_b1` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_xz_b1` -/
theorem merge_Levels3_plvl_xz_b1 (w : Word) :
    R (tri w (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))))
      (tri w (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x)))) :=
  Braid.Levels3_plvl_xz_b1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_xz_b2` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_xz_b2` -/
theorem merge_Levels3_plvl_xz_b2 (w : Word) :
    R (tri w (tri (tri z z y) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))))
      (tri w (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x))) (tri (tri y y x) (tri z z y) (tri (tri y y x) (tri z z y) (tri y y x)))) :=
  Braid.Levels3_plvl_xz_b2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_yz_f1` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_yz_f1` -/
theorem merge_Levels3_plvl_yz_f1 (w : Word) :
    R (tri (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) w)
      (tri (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) w) :=
  Braid.Levels3_plvl_yz_f1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_yz_f2` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_yz_f2` -/
theorem merge_Levels3_plvl_yz_f2 (w : Word) :
    R (tri (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) w)
      (tri (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) w) :=
  Braid.Levels3_plvl_yz_f2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_yz_b1` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_yz_b1` -/
theorem merge_Levels3_plvl_yz_b1 (w : Word) :
    R (tri w (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))))
      (tri w (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y)))) :=
  Braid.Levels3_plvl_yz_b1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plvl_yz_b2` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plvl_yz_b2` -/
theorem merge_Levels3_plvl_yz_b2 (w : Word) :
    R (tri w (tri (tri x x z) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))))
      (tri w (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y))) (tri (tri z z y) (tri x x z) (tri (tri z z y) (tri x x z) (tri z z y)))) :=
  Braid.Levels3_plvl_yz_b2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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
/-- `plap_x` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plap_x` -/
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
/-- `plap_y` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plap_y` -/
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
/-- `plap_z` of `braid/Levels3` at the merged frame, by one application of `Braid.Levels3_plap_z` -/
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
/-- `pass_xz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_pass_xz` -/
theorem merge_NF3_pass_xz (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri x x z) W)) :=
  Braid.NF3_pass_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `pass_xy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_pass_xy` -/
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
/-- `pass_xx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_pass_xx` -/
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
/-- `pass_yz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_pass_yz` -/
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
/-- `pass_yy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_pass_yy` -/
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
/-- `pass_yx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_pass_yx` -/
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
/-- `pass_zz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_pass_zz` -/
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
/-- `pass_zy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_pass_zy` -/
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
/-- `pass_zx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_pass_zx` -/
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
/-- `base4_xzxx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_xzxx` -/
theorem merge_NF3_base4_xzxx (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W)) :=
  Braid.NF3_base4_xzxx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `base4_xzxy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_xzxy` -/
theorem merge_NF3_base4_xzxy (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri y y x) W)) :=
  Braid.NF3_base4_xzxy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `base4_xzyy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_xzyy` -/
theorem merge_NF3_base4_xzyy (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri y y x) W)) :=
  Braid.NF3_base4_xzyy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `base4_xzyz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_xzyz` -/
theorem merge_NF3_base4_xzyz (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri y y x) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W)) :=
  Braid.NF3_base4_xzyz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `base4_xzzz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_xzzz` -/
theorem merge_NF3_base4_xzzz (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri z z y) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri z z y) W)) :=
  Braid.NF3_base4_xzzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `base4_xzzx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_xzzx` -/
theorem merge_NF3_base4_xzzx (W : Word) :
    R (tri (tri x x z) (tri z z y) (tri (tri z z y) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) W)) :=
  Braid.NF3_base4_xzzx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `base4_xyxx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_xyxx` -/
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
/-- `base4_xyxy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_xyxy` -/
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
/-- `base4_xxzz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_xxzz` -/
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
/-- `base4_xxzx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_xxzx` -/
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
/-- `base4_yzyy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_yzyy` -/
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
/-- `base4_yzyz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_yzyz` -/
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
/-- `base4_yyxx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_yyxx` -/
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
/-- `base4_yyxy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_yyxy` -/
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
/-- `base4_yxxx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_yxxx` -/
theorem merge_NF3_base4_yxxx (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W)) :=
  Braid.NF3_base4_yxxx (x := (tri x x z)) (y := (tri y y x))
    tie_refl W

include tie_refl in
/-- `base4_yxxy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_yxxy` -/
theorem merge_NF3_base4_yxxy (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri y y x) W)) :=
  Braid.NF3_base4_yxxy (x := (tri x x z)) (y := (tri y y x))
    tie_refl W

include tie_refl in
/-- `base4_yxyy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_yxyy` -/
theorem merge_NF3_base4_yxyy (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri y y x) W)) :=
  Braid.NF3_base4_yxyy (x := (tri x x z)) (y := (tri y y x))
    tie_refl W

include tie_refl in
/-- `base4_yxyz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_yxyz` -/
theorem merge_NF3_base4_yxyz (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W)) :=
  Braid.NF3_base4_yxyz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl W

include tie_refl in
/-- `base4_yxzz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_yxzz` -/
theorem merge_NF3_base4_yxzz (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri z z y) W)) :=
  Braid.NF3_base4_yxzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl W

include tie_refl in
/-- `base4_yxzx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_yxzx` -/
theorem merge_NF3_base4_yxzx (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) W)) :=
  Braid.NF3_base4_yxzx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `base4_zzyy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_zzyy` -/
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
/-- `base4_zzyz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_zzyz` -/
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
/-- `base4_zyxx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_zyxx` -/
theorem merge_NF3_base4_zyxx (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri x x z) W)) :=
  Braid.NF3_base4_zyxx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `base4_zyxy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_zyxy` -/
theorem merge_NF3_base4_zyxy (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri x x z) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri x x z) (tri y y x) W)) :=
  Braid.NF3_base4_zyxy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `base4_zyyy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_zyyy` -/
theorem merge_NF3_base4_zyyy (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri y y x) (tri y y x) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri y y x) W)) :=
  Braid.NF3_base4_zyyy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `base4_zyyz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_zyyz` -/
theorem merge_NF3_base4_zyyz (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri y y x) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri y y x) (tri z z y) W)) :=
  Braid.NF3_base4_zyyz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `base4_zyzz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_zyzz` -/
theorem merge_NF3_base4_zyzz (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri z z y) (tri z z y) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri z z y) W)) :=
  Braid.NF3_base4_zyzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `base4_zyzx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_zyzx` -/
theorem merge_NF3_base4_zyzx (W : Word) :
    R (tri (tri z z y) (tri y y x) (tri (tri z z y) (tri x x z) W))
      (tri (tri y y x) (tri x x z) (tri (tri z z y) (tri x x z) W)) :=
  Braid.NF3_base4_zyzx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `base4_zxzz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_zxzz` -/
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
/-- `base4_zxzx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base4_zxzx` -/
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
/-- `base3_xzx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_xzx` -/
theorem merge_NF3_base3_xzx :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri x x z)) :=
  Braid.NF3_base3_xzx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `base3_xzy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_xzy` -/
theorem merge_NF3_base3_xzy :
    R (tri (tri x x z) (tri z z y) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.NF3_base3_xzy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `base3_xzz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_xzz` -/
theorem merge_NF3_base3_xzz :
    R (tri (tri x x z) (tri z z y) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.NF3_base3_xzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `base3_xyx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_xyx` -/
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
/-- `base3_xxz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_xxz` -/
theorem merge_NF3_base3_xxz :
    R (tri (tri x x z) (tri x x z) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.NF3_base3_xxz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `base3_yzy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_yzy` -/
theorem merge_NF3_base3_yzy :
    R (tri (tri y y x) (tri z z y) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.NF3_base3_yzy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `base3_yyx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_yyx` -/
theorem merge_NF3_base3_yyx :
    R (tri (tri y y x) (tri y y x) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.NF3_base3_yyx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl in
/-- `base3_yxx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_yxx` -/
theorem merge_NF3_base3_yxx :
    R (tri (tri y y x) (tri x x z) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri x x z)) :=
  Braid.NF3_base3_yxx (x := (tri x x z)) (y := (tri y y x))
    tie_refl

include tie_refl in
/-- `base3_yxy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_yxy` -/
theorem merge_NF3_base3_yxy :
    R (tri (tri y y x) (tri x x z) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.NF3_base3_yxy (x := (tri x x z)) (y := (tri y y x))
    tie_refl

include tie_refl in
/-- `base3_yxz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_yxz` -/
theorem merge_NF3_base3_yxz :
    R (tri (tri y y x) (tri x x z) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.NF3_base3_yxz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `base3_zzy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_zzy` -/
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
/-- `base3_zyx` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_zyx` -/
theorem merge_NF3_base3_zyx :
    R (tri (tri z z y) (tri y y x) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri x x z)) :=
  Braid.NF3_base3_zyx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `base3_zyy` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_zyy` -/
theorem merge_NF3_base3_zyy :
    R (tri (tri z z y) (tri y y x) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  Braid.NF3_base3_zyy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `base3_zyz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_zyz` -/
theorem merge_NF3_base3_zyz :
    R (tri (tri z z y) (tri y y x) (tri z z y))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.NF3_base3_zyz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `base3_zxz` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_base3_zxz` -/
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
/-- `centre_meets_front` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_centre_meets_front` -/
theorem merge_NF3_centre_meets_front (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri y y x) (tri x x z) w) :=
  Braid.NF3_centre_meets_front (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `centre_meets_back` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_centre_meets_back` -/
theorem merge_NF3_centre_meets_back (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.NF3_centre_meets_back (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `centre_turns_A` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_centre_turns_A` -/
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
/-- `centre_turns_B` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_centre_turns_B` -/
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
/-- `centre_turns_C` of `braid/NF3` at the merged frame, by one application of `Braid.NF3_centre_turns_C` -/
theorem merge_NF3_centre_turns_C (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) P W))
      (tri (tri x x z) (tri z z y) (tri (tri y y x) P W)) :=
  Braid.NF3_centre_turns_C (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) P W

include tie_refl in
/-- `ltrefl` of `braid/Nest3` at the merged frame, by one application of `Braid.Nest3_ltrefl` -/
theorem merge_Nest3_ltrefl (a : Word) :
    R a
      a :=
  Braid.Nest3_ltrefl
    tie_refl a

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `ltF1` of `braid/Nest3` at the merged frame, by one application of `Braid.Nest3_ltF1` -/
theorem merge_Nest3_ltF1 (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Nest3_ltF1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `ltF2` of `braid/Nest3` at the merged frame, by one application of `Braid.Nest3_ltF2` -/
theorem merge_Nest3_ltF2 (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Nest3_ltF2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `ltB1` of `braid/Nest3` at the merged frame, by one application of `Braid.Nest3_ltB1` -/
theorem merge_Nest3_ltB1 (w : Word) :
    R (tri w (tri z z y) (tri y y x))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Nest3_ltB1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `ltB2` of `braid/Nest3` at the merged frame, by one application of `Braid.Nest3_ltB2` -/
theorem merge_Nest3_ltB2 (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.Nest3_ltB2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z in
/-- `step_in` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_step_in` -/
theorem merge_Rung3_step_in (u : Word) (c : Word) (v : Word) :
    R (tri u (tri (tri x x z) (tri z z y) c) v)
      (tri (tri u (tri x x z) (tri z z y)) c v) :=
  Braid.Rung3_step_in (x := (tri x x z)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) u c v

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `half_l1` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_half_l1` -/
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
/-- `half_l2` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_half_l2` -/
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
/-- `half_l3` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_half_l3` -/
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
/-- `half_r1` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_half_r1` -/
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
/-- `half_r2` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_half_r2` -/
theorem merge_Rung3_half_r2 (w : Word) :
    R (tri w (tri (tri x x z) (tri z z y) (tri z z y)) (tri (tri y y x) (tri x x z) (tri z z y)))
      (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Rung3_half_r2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z in
/-- `half_r3` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_half_r3` -/
theorem merge_Rung3_half_r3 (w : Word) :
    R (tri w (tri (tri x x z) (tri z z y) (tri x x z)) (tri (tri z z y) (tri x x z) (tri z z y)))
      (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Rung3_half_r3 (x := (tri x x z)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `turn_l1` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_turn_l1` -/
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
/-- `turn_l2` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_turn_l2` -/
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
/-- `turn_l3` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_turn_l3` -/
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
/-- `turn_r1` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_turn_r1` -/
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
/-- `turn_r2` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_turn_r2` -/
theorem merge_Rung3_turn_r2 (w : Word) :
    R (tri w (tri (tri x x z) (tri z z y) (tri (tri x x z) (tri z z y) (tri z z y))) (tri (tri (tri y y x) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)))
      (tri (tri (tri (tri (tri w (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) (tri x x z) (tri z z y)) :=
  Braid.Rung3_turn_r2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    tie_cong
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `turn_r3` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_turn_r3` -/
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
/-- `pure1` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_pure1` -/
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
/-- `pure2` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_pure2` -/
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
/-- `pure3` of `braid/Rung3` at the merged frame, by one application of `Braid.Rung3_pure3` -/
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
/-- `erefl` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_erefl` -/
theorem merge_Tri3_erefl (w : Word) :
    R w
      w :=
  Braid.Tri3_erefl
    tie_refl w

include tie_refl in
/-- `trefl` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_trefl` -/
theorem merge_Tri3_trefl (w : Word) :
    R w
      w :=
  Braid.Tri3_trefl
    tie_refl w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `tF1` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tF1` -/
theorem merge_Tri3_tF1 (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Tri3_tF1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `tF2` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tF2` -/
theorem merge_Tri3_tF2 (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Tri3_tF2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `tB1` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tB1` -/
theorem merge_Tri3_tB1 (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Tri3_tB1 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `tB2` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tB2` -/
theorem merge_Tri3_tB2 (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri z z y) (tri y y x)) :=
  Braid.Tri3_tB2 (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `tF_yx_xz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tF_yx_xz` -/
theorem merge_Tri3_tF_yx_xz (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Tri3_tF_yx_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `tF_yx_zy` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tF_yx_zy` -/
theorem merge_Tri3_tF_yx_zy (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Tri3_tF_yx_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `tF_xz_yx` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tF_xz_yx` -/
theorem merge_Tri3_tF_xz_yx (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri y y x) (tri x x z) w) :=
  Braid.Tri3_tF_xz_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `tF_xz_zy` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tF_xz_zy` -/
theorem merge_Tri3_tF_xz_zy (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri z z y) (tri y y x) w) :=
  Braid.Tri3_tF_xz_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz in
/-- `tF_zy_yx` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tF_zy_yx` -/
theorem merge_Tri3_tF_zy_yx (w : Word) :
    R (tri (tri z z y) (tri y y x) w)
      (tri (tri y y x) (tri x x z) w) :=
  Braid.Tri3_tF_zy_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `tF_zy_xz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tF_zy_xz` -/
theorem merge_Tri3_tF_zy_xz (w : Word) :
    R (tri (tri z z y) (tri y y x) w)
      (tri (tri x x z) (tri z z y) w) :=
  Braid.Tri3_tF_zy_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `tB_yx_xz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tB_yx_xz` -/
theorem merge_Tri3_tB_yx_xz (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Tri3_tB_yx_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `tB_yx_zy` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tB_yx_zy` -/
theorem merge_Tri3_tB_yx_zy (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri z z y) (tri y y x)) :=
  Braid.Tri3_tB_yx_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `tB_xz_yx` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tB_xz_yx` -/
theorem merge_Tri3_tB_xz_yx (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.Tri3_tB_xz_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `tB_xz_zy` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tB_xz_zy` -/
theorem merge_Tri3_tB_xz_zy (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri z z y) (tri y y x)) :=
  Braid.Tri3_tB_xz_zy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `tB_zy_yx` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tB_zy_yx` -/
theorem merge_Tri3_tB_zy_yx (w : Word) :
    R (tri w (tri z z y) (tri y y x))
      (tri w (tri y y x) (tri x x z)) :=
  Braid.Tri3_tB_zy_yx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `tB_zy_xz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tB_zy_xz` -/
theorem merge_Tri3_tB_zy_xz (w : Word) :
    R (tri w (tri z z y) (tri y y x))
      (tri w (tri x x z) (tri z z y)) :=
  Braid.Tri3_tB_zy_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `meet_xz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_meet_xz` -/
theorem merge_Tri3_meet_xz :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  Braid.Tri3_meet_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `meet_xy` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_meet_xy` -/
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
/-- `meet_yz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_meet_yz` -/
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
/-- `tristar_xz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tristar_xz` -/
theorem merge_Tri3_tristar_xz :
    R (tri (tri z z y) (tri y y x) (tri x x z))
      (tri (tri x x z) (tri z z y) (tri x x z)) :=
  Braid.Tri3_tristar_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `tristar_zz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_tristar_zz` -/
theorem merge_Tri3_tristar_zz :
    R (tri (tri z z y) (tri y y x) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  Braid.Tri3_tristar_zz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `turn_x` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_turn_x` -/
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
/-- `turn_z` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_turn_z` -/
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
/-- `turn_y` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_turn_y` -/
theorem merge_Tri3_turn_y (P : Word) (W : Word) :
    R (tri (tri y y x) (tri x x z) (tri (tri y y x) P W))
      (tri (tri x x z) (tri z z y) (tri (tri y y x) P W)) :=
  Braid.Tri3_turn_y (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz) P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `lap_xz_comb` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_lap_xz_comb` -/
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
/-- `lap_xy_comb` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_lap_xy_comb` -/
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
/-- `lap_yz_comb` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_lap_yz_comb` -/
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
/-- `lap_central_x` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_lap_central_x` -/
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
/-- `lap_central_y` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_lap_central_y` -/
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
/-- `lap_central_z` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_lap_central_z` -/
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
/-- `lap_xz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_lap_xz` -/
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
/-- `lap_xy` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_lap_xy` -/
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
/-- `lap_yz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_lap_yz` -/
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
/-- `one_lap` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_one_lap` -/
theorem merge_Tri3_one_lap (W : Word) :
    R (tri (tri (tri x x z) (tri z z y) (tri x x z)) (tri (tri x x z) (tri z z y) (tri x x z)) W)
      (tri (tri (tri x x z) (tri y y x) (tri x x z)) (tri (tri x x z) (tri y y x) (tri x x z)) W) :=
  Braid.Tri3_one_lap (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `meet_turn_xz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_meet_turn_xz` -/
theorem merge_Tri3_meet_turn_xz :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri x x z)) :=
  Braid.Tri3_meet_turn_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `meet_turn_xz'` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_meet_turn_xz'` -/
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
/-- `meet_turn_xy` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_meet_turn_xy` -/
theorem merge_Tri3_meet_turn_xy :
    R (tri (tri x x z) (tri y y x) (tri x x z))
      (tri (tri x x z) (tri z z y) (tri y y x)) :=
  Braid.Tri3_meet_turn_xy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `meet_turn_yz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_meet_turn_yz` -/
theorem merge_Tri3_meet_turn_yz :
    R (tri (tri y y x) (tri z z y) (tri y y x))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.Tri3_meet_turn_yz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `count3_zyy` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_count3_zyy` -/
theorem merge_Tri3_count3_zyy :
    R (tri (tri z z y) (tri y y x) (tri y y x))
      (tri (tri x x z) (tri z z y) (tri y y x)) :=
  Braid.Tri3_count3_zyy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `count3_xxz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_count3_xxz` -/
theorem merge_Tri3_count3_xxz :
    R (tri (tri x x z) (tri x x z) (tri z z y))
      (tri (tri x x z) (tri z z y) (tri y y x)) :=
  Braid.Tri3_count3_xxz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `count3_xzz` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_count3_xzz` -/
theorem merge_Tri3_count3_xzz :
    R (tri (tri x x z) (tri z z y) (tri z z y))
      (tri (tri z z y) (tri y y x) (tri z z y)) :=
  Braid.Tri3_count3_xzz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `count3_yyx` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_count3_yyx` -/
theorem merge_Tri3_count3_yyx :
    R (tri (tri y y x) (tri y y x) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri z z y)) :=
  Braid.Tri3_count3_yyx (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- `ABC_meet` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_ABC_meet` -/
theorem merge_Tri3_ABC_meet :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  Braid.Tri3_ABC_meet (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)
    (mq_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `ABC_tristar` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_ABC_tristar` -/
theorem merge_Tri3_ABC_tristar :
    R (tri (tri z z y) (tri y y x) (tri x x z))
      (tri (tri x x z) (tri z z y) (tri x x z)) :=
  Braid.Tri3_ABC_tristar (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `ABC_lap` of `braid/Tri3` at the merged frame, by one application of `Braid.Tri3_ABC_lap` -/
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
/-- `wclose_comb_x` of `braid/Twelve3` at the merged frame, by one application of `Braid.Twelve3_wclose_comb_x` -/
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
/-- `wclose_comb_x'` of `braid/Twelve3` at the merged frame, by one application of `Braid.Twelve3_wclose_comb_x'` -/
theorem merge_Twelve3_wclose_comb_x' (w' : Word) :
    R (tri (tri (tri w' (tri z z y) (tri z z y)) (tri z z y) (tri z z y)) (tri z z y) (tri z z y))
      (tri w' (tri z z y) (tri (tri z z y) (tri z z y) (tri (tri z z y) (tri z z y) (tri z z y)))) :=
  Braid.Twelve3_wclose_comb_x' (z := (tri z z y))
    tie_refl
    tie_meet
    (mq_N12_Z tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z)
    (mq_N23_Z tie_refl tie_meet tie_cong tie_N12_y tie_N23_z) w'

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y in
/-- `wclose_comb_y` of `braid/Twelve3` at the merged frame, by one application of `Braid.Twelve3_wclose_comb_y` -/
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
/-- `wclose_comb_y'` of `braid/Twelve3` at the merged frame, by one application of `Braid.Twelve3_wclose_comb_y'` -/
theorem merge_Twelve3_wclose_comb_y' (w' : Word) :
    R (tri (tri (tri w' (tri y y x) (tri y y x)) (tri y y x) (tri y y x)) (tri y y x) (tri y y x))
      (tri w' (tri y y x) (tri (tri y y x) (tri y y x) (tri (tri y y x) (tri y y x) (tri y y x)))) :=
  Braid.Twelve3_wclose_comb_y' (y := (tri y y x))
    tie_refl
    tie_meet
    (mq_N12_Y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y)
    (mq_N23_Y tie_refl tie_meet tie_cong tie_N12_x tie_N23_y) w'

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z in
/-- `wclose_comb_z` of `braid/Twelve3` at the merged frame, by one application of `Braid.Twelve3_wclose_comb_z` -/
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
/-- `wclose_comb_z'` of `braid/Twelve3` at the merged frame, by one application of `Braid.Twelve3_wclose_comb_z'` -/
theorem merge_Twelve3_wclose_comb_z' (w' : Word) :
    R (tri (tri (tri w' (tri x x z) (tri x x z)) (tri x x z) (tri x x z)) (tri x x z) (tri x x z))
      (tri w' (tri x x z) (tri (tri x x z) (tri x x z) (tri (tri x x z) (tri x x z) (tri x x z)))) :=
  Braid.Twelve3_wclose_comb_z' (x := (tri x x z))
    tie_refl
    tie_meet
    (mq_N12_X tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x)
    (mq_N23_X tie_refl tie_meet tie_cong tie_N12_z tie_N23_x) w'

include tie_refl in
/-- `qrefl` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qrefl (w : Word) :
    R w
      w :=
  (tie_refl w)

include tie_refl tie_meet tie_F_zxxx in
/-- `qF_xy` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qF_xy (w : Word) :
    R (tri x x (tri x y w))
      (tri z x (tri x x w)) :=
  (tie_back tie_refl tie_meet (tie_F_zxxx w))

include tie_refl tie_meet tie_F_yxxx in
/-- `qF_xz` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qF_xz (w : Word) :
    R (tri x x (tri x z w))
      (tri y x (tri x x w)) :=
  (tie_back tie_refl tie_meet (tie_F_yxxx w))

include tie_refl tie_meet tie_F_zyyy in
/-- `qF_yx` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qF_yx (w : Word) :
    R (tri y y (tri y x w))
      (tri z y (tri y y w)) :=
  (tie_back tie_refl tie_meet (tie_F_zyyy w))

include tie_refl tie_meet tie_F_xyyy in
/-- `qF_yz` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qF_yz (w : Word) :
    R (tri y y (tri y z w))
      (tri x y (tri y y w)) :=
  (tie_back tie_refl tie_meet (tie_F_xyyy w))

include tie_refl tie_meet tie_F_yzzz in
/-- `qF_zx` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qF_zx (w : Word) :
    R (tri z z (tri z x w))
      (tri y z (tri z z w)) :=
  (tie_back tie_refl tie_meet (tie_F_yzzz w))

include tie_refl tie_meet tie_F_xzzz in
/-- `qF_zy` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qF_zy (w : Word) :
    R (tri z z (tri z y w))
      (tri x z (tri z z w)) :=
  (tie_back tie_refl tie_meet (tie_F_xzzz w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zxxx tie_pbB_x in
/-- `qB_xy` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qB_xy (w : Word) :
    R (tri (tri w x x) x y)
      (tri (tri w z x) x x) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w x x y)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w x x y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w z x x)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_pbB_x in
/-- `qB_xz` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qB_xz (w : Word) :
    R (tri (tri w x x) x z)
      (tri (tri w y x) x x) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w x x z)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w x x z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x) w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x x)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y in
/-- `qB_yx` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qB_yx (w : Word) :
    R (tri (tri w y y) y x)
      (tri (tri w z y) y y) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w y y x)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w y y x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y) w))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w z y y)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w z y y))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_F_xyyy tie_pbB_y in
/-- `qB_yz` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qB_yz (w : Word) :
    R (tri (tri w y y) y z)
      (tri (tri w x y) y y) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w y y z)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w y y z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_xyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y) w))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w x y y)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_z tie_F_yzzz tie_pbB_z in
/-- `qB_zx` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qB_zx (w : Word) :
    R (tri (tri w z z) z x)
      (tri (tri w y z) z z) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w z z x)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w z z x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yzzz tie_pbB_z) w))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w y z z)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w y z z))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z tie_F_xzzz tie_pbB_z in
/-- `qB_zy` of `braid/Posits3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Posits3_qB_zy (w : Word) :
    R (tri (tri w z z) z y)
      (tri (tri w x z) z z) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w z z y)
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w z z y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) w))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x z z)))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x z z))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `square_xy` of `braid/Twist3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Twist3_square_xy (W : Word) :
    R (tri x x (tri x x (tri x x W)))
      (tri y y (tri y y (tri y y W))) :=
  ((tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `square_xy_back` of `braid/Twist3` (a tie of `QTie`), at the kernel's law at the same frame -/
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
/-- `square_yz` of `braid/Twist3` (a tie of `QTie`), at the kernel's law at the same frame -/
theorem kernel_Twist3_square_yz (W : Word) :
    R (tri y y (tri y y (tri y y W)))
      (tri z z (tri z z (tri z z W))) :=
  ((tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `square_yz_back` of `braid/Twist3` (a tie of `QTie`), at the kernel's law at the same frame -/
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
