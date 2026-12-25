module

prelude
public import NativeSteps
public import Q6Merge
public import Q6Frame5

/-!
# Carried laws: the law of M at the merged frame, and a tie at a composite frame

A law carried at a frame: each rule of the law of M, read at the frame `(xxz, yyx, zzy)`, is a theorem of the
kernel's law at `(x, y, z)`, at the same relation. Every theorem of M's law then holds at that frame by one
application: every tie of M is carried by the merge, with no map on words and no schema over M's chains.

| theorem | what |
|---|---|
| `braid_meet_xz`, `braid_meet_xy` | two theorems of M's law, at any frame: `x z x ~ z x z`, `x y x ~ y x y` |
| `merged_F1`, `merged_F2`, `merged_B1`, `merged_B2` | M's clauses `y x ~ x z ~ z y`, in front of every word and behind it, at the merged frame |
| `braid_meet_xz_merged`, `braid_meet_xy_merged` | the two theorems at the merged frame, each one application |
| `merge5_yx_xz` | the merged centre tie at the frame `(x^5, y^5, z^5)`: the merge after the level |

The nesting at the merged letters and at `x^5` is the lift of nesting (`NativeSteps`). A clause behind every word
or a square, where a chain uses one, is the kernel's theorem of that name (`tie_B_*`, `tie_SF_*`, `tie_SB_*`).

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

/-! ## The law of M at a frame: the centre tie in front of every word and behind it -/

section braidlaw
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (c_F1 : ∀ (w : Word), R (tri y x w) (tri x z w))
  (c_F2 : ∀ (w : Word), R (tri x z w) (tri z y w))
  (c_B1 : ∀ (w : Word), R (tri w y x) (tri w x z))
  (c_B2 : ∀ (w : Word), R (tri w x z) (tri w z y))

include tie_refl tie_meet c_F2 c_B1 in
/-- `x z x ~ z x z` in M's law -/
theorem braid_meet_xz :
    R (tri x z x)
      (tri z x z) :=
  (tie_trans tie_refl tie_meet (c_F2 x)
    (c_B1 z))

include tie_refl tie_meet c_F1 c_B1 c_B2 in
/-- `x y x ~ y x y` in M's law -/
theorem braid_meet_xy :
    R (tri x y x)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (c_B1 x)
    (tie_trans tie_refl tie_meet (c_B2 x)
    (tie_back tie_refl tie_meet (c_F1 y))))

end braidlaw

/-! ## The kernel's law carries the law of M at the merged frame -/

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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- M's clause `y x ~ x z` in front of every word, at the merged frame -/
theorem merged_F1 (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri x x z) (tri z z y) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri x x z) w)
    (tie_push tie_refl tie_cong (tie_N23_x x x z w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x z w)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x z w))))
    (tie_trans tie_refl tie_meet (tie_cong ((tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x) y) (tie_refl z) (tie_refl w))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x z w)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z z w)))))
    (tie_trans tie_refl tie_meet (tie_F_yxxx (tri z z w))
    (tie_push tie_refl tie_cong (tie_F_xzzz w))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x (tri z z y) w)
    (tie_push tie_refl tie_cong (tie_N23_z z z y w))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- M's clause `x z ~ z y` in front of every word, at the merged frame -/
theorem merged_F2 (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri z z y) (tri y y x) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x (tri z z y) w)
    (tie_push tie_refl tie_cong (tie_N23_z z z y w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z y w)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_cong ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) x) (tie_refl y) (tie_refl w))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z y w)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y y w)))))
    (tie_trans tie_refl tie_meet (tie_F_xzzz (tri y y w))
    (tie_push tie_refl tie_cong (tie_F_zyyy w))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z (tri y y x) w)
    (tie_push tie_refl tie_cong (tie_N23_y y y x w))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- M's clause `y x ~ x z` behind every word, at the merged frame -/
theorem merged_B1 (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri x x z) (tri z z y)) :=
  (tie_trans tie_refl tie_meet (tie_N23_y w y x (tri x x z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri w y x) x z z)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_cong ((tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x) w) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x x) x z z)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w x x (tri z z z)))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z z))
    (tie_trans tie_refl tie_meet ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) x)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x z z y))))))
    (tie_back tie_refl tie_meet (tie_N23_x w x z (tri z z y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_y tie_pbB_z in
/-- M's clause `x z ~ z y` behind every word, at the merged frame -/
theorem merged_B2 (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri z z y) (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_N23_x w x z (tri z z y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) z y y)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x z (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_cong ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) w) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri w z z) z y y)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w z z (tri y y y)))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z y y))
    (tie_trans tie_refl tie_meet ((tie_B_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y) z)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y x))))))
    (tie_back tie_refl tie_meet (tie_N23_z w z y (tri y y x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_z in
/-- `braid_meet_xz` at the merged frame, by application -/
theorem braid_meet_xz_merged :
    R (tri (tri x x z) (tri z z y) (tri x x z))
      (tri (tri z z y) (tri x x z) (tri z z y)) :=
  braid_meet_xz (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y)) tie_refl tie_meet (merged_F2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z) (merged_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x tie_pbB_y tie_pbB_z in
/-- `braid_meet_xy` at the merged frame, by application -/
theorem braid_meet_xy_merged :
    R (tri (tri x x z) (tri y y x) (tri x x z))
      (tri (tri y y x) (tri x x z) (tri y y x)) :=
  braid_meet_xy (x := (tri x x z)) (y := (tri y y x)) (z := (tri z z y)) tie_refl tie_meet (merged_F1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x) (merged_B1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x tie_pbB_z) (merged_B2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_y tie_pbB_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz in
/-- `merge_yx_xz` at the frame `(x^5, y^5, z^5)`, by application: its rules there are the kernel's theorems at that frame and the lifted nesting -/
theorem merge5_yx_xz (W : Word) :
    R (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri z z (tri z z z)) W)))
      (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri y y (tri y y y)) W))) :=
  merge_yx_xz (x := (tri x x (tri x x x))) (y := (tri y y (tri y y y))) (z := (tri z z (tri z z z)))
    tie_refl
    tie_meet
    tie_cong
    (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))
    (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z))
    (lv5F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx)
    (lv5F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) W

end

end Tristar3
