module

prelude
public import NativeSteps

/-!
# The ties of the law of M at its own law, with the nesting at the frame's letters

The law of M at a frame `(x, y, z)`, its words read as the 3+1 (the act the centre, its first and last places the dual
legs, its middle place the self-dual leg): the form, the nesting at the frame's three letters, and M's clauses
`y x ~ x z ~ z y` in front of every word (`tie_M_F1`, `tie_M_F2`) and behind it (`tie_M_B1`, `tie_M_B2`): 13 rules,
each a hypothesis over `R`. The nesting is taken at the three letters alone. At every word it is a conditional on the
nesting at one letter at the two dual places, which is not here, so neither is a tie whose chain nests at a word variable.

Each theorem, in the namespace `Tristar3.Braid`, is a tie that these rules derive at the frame, its words written with the
frame's letters and with word variables. The first part of a name (`Tri3_`, `NF3_`, `Centre3_` and the like) is that of a
family of such ties; two families can hold the same tie.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3.Braid

variable {Word : Type} {tri : Word → Word → Word → Word}

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 x) k3 k4) (tri k1 (tri k2 x k3) k4))
  (tie_N12_y : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 y) k3 k4) (tri k1 (tri k2 y k3) k4))
  (tie_N12_z : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 z) k3 k4) (tri k1 (tri k2 z k3) k4))
  (tie_N23_x : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 x k3) k4) (tri k1 k2 (tri x k3 k4)))
  (tie_N23_y : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 y k3) k4) (tri k1 k2 (tri y k3 k4)))
  (tie_N23_z : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 z k3) k4) (tri k1 k2 (tri z k3 k4)))
  (tie_M_F1 : ∀ (w : Word), R (tri y x w) (tri x z w))
  (tie_M_F2 : ∀ (w : Word), R (tri x z w) (tri z y w))
  (tie_M_B1 : ∀ (w : Word), R (tri w y x) (tri w x z))
  (tie_M_B2 : ∀ (w : Word), R (tri w x z) (tri w z y))

include tie_refl in
theorem Centre3_srefl (a : Word) :
    R a
      a :=
  (tie_refl a)

include tie_refl tie_meet tie_M_F1 in
theorem Centre3_sF_xz_yx (w : Word) :
    R (tri x z w)
      (tri y x w) :=
  (tie_back tie_refl tie_meet (tie_M_F1 w))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem Centre3_sF_yx_zy (w : Word) :
    R (tri y x w)
      (tri z y w) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 w)
    (tie_M_F2 w))

include tie_refl tie_meet tie_M_B1 in
theorem Centre3_sB_xz_yx (w : Word) :
    R (tri w x z)
      (tri w y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 w))

include tie_refl tie_meet tie_M_B1 tie_M_B2 in
theorem Centre3_sB_yx_zy (w : Word) :
    R (tri w y x)
      (tri w z y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 w)
    (tie_M_B2 w))

include tie_M_F2 in
theorem Centre3_sF_xz_zy (w : Word) :
    R (tri x z w)
      (tri z y w) :=
  (tie_M_F2 w)

include tie_M_F1 in
theorem Centre3_sF_yx_xz (w : Word) :
    R (tri y x w)
      (tri x z w) :=
  (tie_M_F1 w)

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem Centre3_sF_zy_yx (w : Word) :
    R (tri z y w)
      (tri y x w) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 w))
    (tie_back tie_refl tie_meet (tie_M_F1 w)))

include tie_refl tie_meet tie_M_F2 in
theorem Centre3_sF_zy_xz (w : Word) :
    R (tri z y w)
      (tri x z w) :=
  (tie_back tie_refl tie_meet (tie_M_F2 w))

include tie_M_B2 in
theorem Centre3_sB_xz_zy (w : Word) :
    R (tri w x z)
      (tri w z y) :=
  (tie_M_B2 w)

include tie_M_B1 in
theorem Centre3_sB_yx_xz (w : Word) :
    R (tri w y x)
      (tri w x z) :=
  (tie_M_B1 w)

include tie_refl tie_meet tie_M_B1 tie_M_B2 in
theorem Centre3_sB_zy_yx (w : Word) :
    R (tri w z y)
      (tri w y x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 w))
    (tie_back tie_refl tie_meet (tie_M_B1 w)))

include tie_refl tie_meet tie_M_B2 in
theorem Centre3_sB_zy_xz (w : Word) :
    R (tri w z y)
      (tri w x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 w))

include tie_M_F2 in
theorem Centre3_atom_left :
    R (tri x z x)
      (tri z y x) :=
  (tie_M_F2 x)

include tie_refl tie_meet tie_M_B1 in
theorem Centre3_atom_right :
    R (tri z x z)
      (tri z y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 z))

include tie_refl tie_meet tie_M_F2 tie_M_B1 in
theorem Centre3_meet_duals :
    R (tri x z x)
      (tri z x z) :=
  (tie_trans tie_refl tie_meet (tie_M_F2 x)
    (tie_M_B1 z))

include tie_refl tie_meet tie_M_F1 tie_M_B1 tie_M_B2 in
theorem Centre3_meet_left :
    R (tri x y x)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 x)
    (tie_trans tie_refl tie_meet (tie_M_B2 x)
    (tie_back tie_refl tie_meet (tie_M_F1 y))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 tie_M_B2 in
theorem Centre3_meet_right :
    R (tri y z y)
      (tri z y z) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 y))
    (tie_trans tie_refl tie_meet (tie_M_F1 z)
    (tie_M_F2 z)))

include tie_refl tie_meet tie_M_F2 tie_M_B1 in
theorem Centre3_cross_x :
    R (tri x z x)
      (tri z x z) :=
  (tie_trans tie_refl tie_meet (tie_M_F2 x)
    (tie_M_B1 z))

include tie_refl tie_meet tie_M_F1 in
theorem Centre3_cross_z :
    R (tri x z z)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_M_F1 z))

include tie_refl tie_meet tie_M_B2 in
theorem Centre3_cross_y :
    R (tri x z y)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 x))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Centre3_lap_x :
    R (tri x z (tri x z (tri x z x)))
      (tri (tri (tri x x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 x)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_B1 z)))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri y x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x z)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Centre3_lap_z :
    R (tri x z (tri x z (tri x z z)))
      (tri (tri (tri z x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri y x z)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x z))))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri x x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri x x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x z)))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Centre3_lap_y :
    R (tri x z (tri x z (tri x z y)))
      (tri (tri (tri y x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x z y))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z y))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x x z)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x x z)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x z)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Centre3_xz3_zx3_front (w : Word) :
    R (tri x z (tri x z (tri x z w)))
      (tri z x (tri z x (tri z x w))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x z w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri y x w)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x w))))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri x x (tri z x w)))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri x x (tri z x w)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl (tri z x w)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x w)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Centre3_zx3_xz3_behind (w : Word) :
    R (tri (tri (tri w z x) z x) z x)
      (tri (tri (tri w x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri w z x) z z x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w z z (tri x z x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w z x (tri x z x)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 w)) (tie_refl x) (tie_refl (tri x z x)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri x z x)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 w)) (tie_refl x) (tie_refl (tri x z x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 x)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 x)) (tie_refl y) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_B1 x)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 w) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x z)))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Cube3_cube_row_x (W : Word) :
    R (tri x x (tri x z (tri x y W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x y W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri x y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl y) (tie_refl (tri x y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri x y W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri y y (tri x y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Cube3_row_cube_x (W : Word) :
    R (tri z x (tri y x (tri x x W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl y) (tie_refl (tri x x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x y (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x y (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Cube3_cube_row_y (W : Word) :
    R (tri y y (tri y x (tri y z W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri y z W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri y z W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl z) (tie_refl (tri y z W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri y z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Cube3_row_cube_y (W : Word) :
    R (tri x y (tri z y (tri y y W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl z) (tie_refl (tri y y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl z) (tie_refl (tri y y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri y z (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Cube3_cube_row_z (W : Word) :
    R (tri z z (tri z y (tri z x W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri z x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl (tri z x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Cube3_row_cube_z (W : Word) :
    R (tri y z (tri x z (tri z z W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl x) (tie_refl (tri z z W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Cube3_six_rows_x (W : Word) :
    R (tri x x (tri x x (tri x x (tri z x (tri y z (tri x y W))))))
      (tri y x (tri y x (tri y x (tri y x (tri y x (tri y x W)))))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y z (tri x y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri y z (tri x y W))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri y x (tri y z (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y x (tri y z (tri x y W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl y) (tie_refl (tri y x (tri y z (tri x y W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y x (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri y y (tri y x (tri y z (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y (tri y x (tri y z (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl y) (tie_refl (tri y y (tri y x (tri y z (tri x y W))))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y y (tri y x (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri y y (tri y y (tri y x (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri y z (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri y z (tri x y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl z) (tie_refl (tri y z (tri x y W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri z z (tri y z (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z (tri y z (tri x y W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl z) (tie_refl (tri z z (tri y z (tri x y W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri z z (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri x y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri x y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri x z (tri x y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl (tri x z (tri x y W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x z (tri x y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri x z (tri x y W))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri x z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri x z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri x y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl y) (tie_refl (tri x y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y y (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W)))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W))))))))))))))))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Cube3_six_rows_y (W : Word) :
    R (tri y y (tri y y (tri y y (tri x y (tri z x (tri y z W))))))
      (tri y x (tri y x (tri y x (tri y x (tri y x (tri y x W)))))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri z x (tri y z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl y) (tie_refl (tri z x (tri y z W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri z y (tri z x (tri y z W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z y (tri z x (tri y z W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl z) (tie_refl (tri z y (tri z x (tri y z W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri z y (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri z z (tri z y (tri z x (tri y z W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z (tri z y (tri z x (tri y z W))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl z) (tie_refl (tri z z (tri z y (tri z x (tri y z W))))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri z z (tri z y (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri z x (tri y z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl (tri z x (tri y z W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x (tri y z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x (tri y z W))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri x x (tri z x (tri y z W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl (tri x x (tri z x (tri y z W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x (tri z x (tri y z W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri x x (tri z x (tri y z W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri x x (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri x x (tri z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y z W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri y z W)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri y x (tri y z W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y x (tri y z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl y) (tie_refl (tri y x (tri y z W))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y y (tri y x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri y z W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri y z W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl z) (tie_refl (tri y z W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z W)))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W))))))))))))))))))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Cube3_six_rows_z (W : Word) :
    R (tri z z (tri z z (tri z z (tri y z (tri x y (tri z x W))))))
      (tri y x (tri y x (tri y x (tri y x (tri y x (tri y x W)))))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x y (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri x y (tri z x W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x y (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri x y (tri z x W))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri x z (tri x y (tri z x W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl (tri x z (tri x y (tri z x W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x z (tri x y (tri z x W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri x z (tri x y (tri z x W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri x x (tri x z (tri x y (tri z x W))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl (tri x x (tri x z (tri x y (tri z x W))))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x (tri x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x (tri x z (tri x y (tri z x W))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri x x (tri x z (tri x y (tri z x W))))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x (tri x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri x x (tri x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri x x (tri x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x y (tri z x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri x y (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl y) (tie_refl (tri x y (tri z x W))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri y y (tri x y (tri z x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y (tri x y (tri z x W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl y) (tie_refl (tri y y (tri x y (tri z x W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y y (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y y (tri y y (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri z x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl y) (tie_refl (tri z x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri z y (tri z x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z y (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl z) (tie_refl (tri z y (tri z x W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri z x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl (tri z x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W)))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))))))))))))))))))))))))))))))))

include tie_refl in
theorem Letters3_erefl :
    R x
      x :=
  (tie_refl x)

include tie_refl tie_meet tie_M_F1 tie_M_B1 tie_M_B2 in
theorem Levels3_pturn_y :
    R (tri y x y)
      (tri x y x) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 x))
    (tie_back tie_refl tie_meet (tie_M_B1 x))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem Levels3_pturn_x :
    R (tri y x x)
      (tri z y x) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 x)
    (tie_M_F2 x))

include tie_refl tie_meet tie_M_B1 in
theorem Levels3_pturn_z :
    R (tri y x z)
      (tri y y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_M_F1 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_xy_f1 (w : Word) :
    R (tri (tri x y (tri x y x)) (tri y y (tri x y x)) w)
      (tri (tri y y (tri x y x)) (tri z y (tri x y x)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y (tri x y (tri x y x)) y (tri x y x) w)
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x y y x)) (tie_back tie_refl tie_meet (tie_N12_x x y y x)))) (tie_N12_x (tri x y x) y y (tri y
    (tri x y x) w)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_M_F1 y) (tie_back tie_refl tie_meet (tie_M_B2 x)))) (tie_back tie_refl tie_meet
    (tie_N12_x (tri x y x) x z (tri y (tri x y x) w)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y (tri (tri x y x) x x) z (tri x y x) w)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_M_B1 x) (tie_trans
    tie_refl tie_meet (tie_M_B2 x) (tie_back tie_refl tie_meet (tie_M_F1 y))))) (tie_N12_y y x x x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_M_B1 x) (tie_trans tie_refl
    tie_meet (tie_M_B2 x) (tie_back tie_refl tie_meet (tie_M_F1 y))))) (tie_N23_x y y y x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_xy_f2 (w : Word) :
    R (tri (tri y y (tri x y x)) (tri z y (tri x y x)) w)
      (tri (tri z y (tri x y x)) (tri x y (tri x y x)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri y y (tri x y
    x)) z (tri x y x) w)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y y x))) (tie_N12_x y (tri y x y) z y))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_B1 (tri y x y))))
    (tie_back tie_refl tie_meet (tie_N12_y y (tri y x y) x y)))))) (tie_trans tie_refl tie_meet (tie_N12_y (tri y (tri
    y x y) y) x (tri x y x) w) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_M_F1 y)) (tie_N23_z y x y y)) (tie_trans tie_refl tie_meet (tie_M_F1
    (tri z y y)) (tie_trans tie_refl tie_meet (tie_M_F2 (tri z y y)) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 y)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_M_B2 x)) (tie_back tie_refl tie_meet (tie_M_B1 x)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_xy_b1 (w : Word) :
    R (tri w (tri x y (tri x y x)) (tri y y (tri x y x)))
      (tri w (tri y y (tri x y x)) (tri z y (tri x y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x y y x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x x y y x)) (tie_M_B1 (tri x y x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x
    w (tri x y x) z (tri y y (tri x y x)))) (tie_back tie_refl tie_meet (tie_N23_y (tri w (tri x y x) x) z y (tri x y
    x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_M_F2 y))) (tie_N23_z (tri w (tri x y x) x) x y (tri x y x))) (tie_trans tie_refl tie_meet (tie_N12_x
    w (tri x y x) x (tri z y (tri x y x))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_M_B1 x) (tie_trans tie_refl
    tie_meet (tie_M_B2 x) (tie_back tie_refl tie_meet (tie_M_F1 y))))) (tie_N12_y y x x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_M_B1 x) (tie_trans tie_refl tie_meet
    (tie_M_B2 x) (tie_back tie_refl tie_meet (tie_M_F1 y))))) (tie_N23_x y y y x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_xy_b2 (w : Word) :
    R (tri w (tri y y (tri x y x)) (tri z y (tri x y x)))
      (tri w (tri z y (tri x y x)) (tri x y (tri x y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z w (tri y y (tri x y
    x)) y (tri x y x))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y y x))) (tie_N12_x y (tri y x y) z y))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_B1 (tri y x y))))
    (tie_back tie_refl tie_meet (tie_N12_y y (tri y x y) x y)))))) (tie_trans tie_refl tie_meet (tie_N23_x w (tri y
    (tri y x y) y) y (tri x y x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_M_F1 y)) (tie_N23_z y x y y)) (tie_trans tie_refl tie_meet (tie_M_F1
    (tri z y y)) (tie_trans tie_refl tie_meet (tie_M_F2 (tri z y y)) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 y)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_M_B2 x)) (tie_back tie_refl tie_meet (tie_M_B1 x)))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_xz_f1 (w : Word) :
    R (tri (tri y z (tri y z y)) (tri z z (tri y z y)) w)
      (tri (tri z z (tri y z y)) (tri x z (tri y z y)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z (tri y z (tri y z y)) z (tri y z y) w)
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y y z z y)) (tie_back tie_refl tie_meet (tie_N12_y y z z y)))) (tie_N12_y (tri y z y) z z (tri z
    (tri y z y) w)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 z)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_M_F1 z)) (tie_back tie_refl tie_meet (tie_M_B1 y))))) (tie_back tie_refl tie_meet
    (tie_N12_y (tri y z y) y x (tri z (tri y z y) w)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z (tri (tri y z y) y y) x (tri y z y) w)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_M_B2 y)) (tie_trans tie_refl tie_meet (tie_M_F1 z) (tie_M_F2 z)))) (tie_N12_z z y y y)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_M_B2 y)) (tie_trans tie_refl tie_meet (tie_M_F1 z) (tie_M_F2 z)))) (tie_N23_y z z z y)))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_xz_f2 (w : Word) :
    R (tri (tri z z (tri y z y)) (tri x z (tri y z y)) w)
      (tri (tri x z (tri y z y)) (tri y z (tri y z y)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri z z (tri y z
    y)) x (tri y z y) w)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z y))) (tie_N12_y z (tri z y z) x z))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_M_B1 (tri z y z))
    (tie_M_B2 (tri z y z)))) (tie_back tie_refl tie_meet (tie_N12_z z (tri z y z) y z)))))) (tie_trans tie_refl
    tie_meet (tie_N12_z (tri z (tri z y z) z) y (tri y z y) w) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_M_F2 z)) (tie_back tie_refl tie_meet (tie_M_F1 z)))) (tie_N23_x z y z z)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x z z))) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 z)) (tie_M_B2 y))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_xz_b1 (w : Word) :
    R (tri w (tri y z (tri y z y)) (tri z z (tri y z y)))
      (tri w (tri z z (tri y z y)) (tri x z (tri y z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z z y)) (tie_back tie_refl tie_meet
    (tie_N12_y y z z y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 (tri y z y))) (tie_back
    tie_refl tie_meet (tie_M_B1 (tri y z y)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y w
    (tri y z y) x (tri z z (tri y z y)))) (tie_back tie_refl tie_meet (tie_N23_z (tri w (tri y z y) y) x z (tri y z
    y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_M_F1 z))) (tie_N23_x (tri w (tri y z y) y) y z (tri y z y))) (tie_trans tie_refl tie_meet (tie_N12_y
    w (tri y z y) y (tri x z (tri y z y))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_M_B2 y)) (tie_trans tie_refl tie_meet (tie_M_F1 z) (tie_M_F2 z)))) (tie_N12_z z y y y)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 y))
    (tie_trans tie_refl tie_meet (tie_M_F1 z) (tie_M_F2 z)))) (tie_N23_y z z z y)))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_xz_b2 (w : Word) :
    R (tri w (tri z z (tri y z y)) (tri x z (tri y z y)))
      (tri w (tri x z (tri y z y)) (tri y z (tri y z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x w (tri z z (tri y z
    y)) z (tri y z y))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z y))) (tie_N12_y z (tri z y z) x z))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_M_B1 (tri z y z))
    (tie_M_B2 (tri z y z)))) (tie_back tie_refl tie_meet (tie_N12_z z (tri z y z) y z)))))) (tie_trans tie_refl
    tie_meet (tie_N23_y w (tri z (tri z y z) z) z (tri y z y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_M_F2 z)) (tie_back tie_refl tie_meet (tie_M_F1 z)))) (tie_N23_x z y z z)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x z z))) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 z)) (tie_M_B2 y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_yz_f1 (w : Word) :
    R (tri (tri z x (tri z x z)) (tri x x (tri z x z)) w)
      (tri (tri x x (tri z x z)) (tri y x (tri z x z)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x (tri z x (tri z x z)) x (tri z x z) w)
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z z x x z)) (tie_back tie_refl tie_meet (tie_N12_z z x x z)))) (tie_N12_z (tri z x z) x x (tri x
    (tri z x z) w)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_M_F2 x) (tie_trans tie_refl tie_meet (tie_M_B1 z) (tie_M_B2 z)))) (tie_back
    tie_refl tie_meet (tie_N12_z (tri z x z) z y (tri x (tri z x z) w)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x (tri (tri z x z) z z) y (tri z x z) w)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_back tie_refl tie_meet (tie_M_F2 x)))) (tie_N12_x x z z z))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_M_B1 z)) (tie_back tie_refl tie_meet (tie_M_F2 x)))) (tie_N23_z x x x z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_yz_f2 (w : Word) :
    R (tri (tri x x (tri z x z)) (tri y x (tri z x z)) w)
      (tri (tri y x (tri z x z)) (tri z x (tri z x z)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri x x (tri z x
    z)) y (tri z x z) w)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x z))) (tie_N12_z x (tri x z x) y x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_B2 (tri x z x))))
    (tie_back tie_refl tie_meet (tie_N12_x x (tri x z x) z x)))))) (tie_trans tie_refl tie_meet (tie_N12_x (tri x (tri
    x z x) x) z (tri z x z) w) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_M_F2 x)) (tie_N23_y x z x x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_M_F1 (tri y x x))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_M_F1 x)
    (tie_trans tie_refl tie_meet (tie_M_F2 x) (tie_M_B1 z)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_yz_b1 (w : Word) :
    R (tri w (tri z x (tri z x z)) (tri x x (tri z x z)))
      (tri w (tri x x (tri z x z)) (tri y x (tri z x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z z x x z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z z x x z)) (tie_M_B2 (tri z x z))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z
    w (tri z x z) y (tri x x (tri z x z)))) (tie_back tie_refl tie_meet (tie_N23_x (tri w (tri z x z) z) y x (tri z x
    z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_M_F1 x) (tie_M_F2 x))) (tie_N23_y (tri w (tri z x z) z) z x (tri z x z))) (tie_trans
    tie_refl tie_meet (tie_N12_z w (tri z x z) z (tri y x (tri z x z))) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_back tie_refl tie_meet (tie_M_F2 x)))) (tie_N12_x x z z z))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_M_B1 z)) (tie_back tie_refl tie_meet (tie_M_F2 x)))) (tie_N23_z x x x z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plvl_yz_b2 (w : Word) :
    R (tri w (tri x x (tri z x z)) (tri y x (tri z x z)))
      (tri w (tri y x (tri z x z)) (tri z x (tri z x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y w (tri x x (tri z x
    z)) x (tri z x z))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x z))) (tie_N12_z x (tri x z x) y x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_B2 (tri x z x))))
    (tie_back tie_refl tie_meet (tie_N12_x x (tri x z x) z x)))))) (tie_trans tie_refl tie_meet (tie_N23_z w (tri x
    (tri x z x) x) x (tri z x z)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_M_F2 x)) (tie_N23_y x z x x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_M_F1 (tri y x x))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_M_F1 x)
    (tie_trans tie_refl tie_meet (tie_M_F2 x) (tie_M_B1 z)))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plap_x :
    R (tri x z (tri x z (tri x z x)))
      (tri (tri (tri x x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 x)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_B1 z)))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri y x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x z)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plap_y :
    R (tri x z (tri x z (tri x z y)))
      (tri (tri (tri y x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x z y))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z y))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x x z)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x x z)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x z)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Levels3_plap_z :
    R (tri x z (tri x z (tri x z z)))
      (tri (tri (tri z x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri y x z)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x z))))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri x x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri x x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x z)))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x z)))))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_pass_xz (W : Word) :
    R (tri x z (tri y x W))
      (tri y x (tri y x W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B1 tie_M_B2 in
theorem NF3_pass_xy (W : Word) :
    R (tri x y (tri y x W))
      (tri y x (tri y z W)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z z W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y z W))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B2 in
theorem NF3_pass_xx (W : Word) :
    R (tri x x (tri y x W))
      (tri y x (tri y y W)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 W))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z y W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y y W))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_B2 in
theorem NF3_pass_yz (W : Word) :
    R (tri y z (tri y x W))
      (tri y x (tri z x W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_B1 in
theorem NF3_pass_yy (W : Word) :
    R (tri y y (tri y x W))
      (tri y x (tri z z W)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 W))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z W))))

include tie_refl tie_meet tie_cong tie_M_F1 tie_M_F2 in
theorem NF3_pass_yx (W : Word) :
    R (tri y x (tri y x W))
      (tri y x (tri z y W)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 W))
    (tie_push tie_refl tie_cong (tie_M_F2 W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem NF3_pass_zz (W : Word) :
    R (tri z z (tri y x W))
      (tri y x (tri x x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri x x W))))))

include tie_refl tie_meet tie_cong tie_M_F1 tie_M_F2 in
theorem NF3_pass_zy (W : Word) :
    R (tri z y (tri y x W))
      (tri y x (tri x z W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))
    (tie_push tie_refl tie_cong (tie_M_F1 W))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
theorem NF3_pass_zx (W : Word) :
    R (tri z x (tri y x W))
      (tri y x (tri x y W)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 W))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x y W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri x y W)))))))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_base4_xzxx (W : Word) :
    R (tri x z (tri x x W))
      (tri y x (tri x x W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri x x W)))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_base4_xzxy (W : Word) :
    R (tri x z (tri x y W))
      (tri y x (tri x y W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri x y W)))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_base4_xzyy (W : Word) :
    R (tri x z (tri y y W))
      (tri y x (tri y y W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri y y W)))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_base4_xzyz (W : Word) :
    R (tri x z (tri y z W))
      (tri y x (tri y z W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri y z W)))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_base4_xzzz (W : Word) :
    R (tri x z (tri z z W))
      (tri y x (tri z z W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri z z W)))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_base4_xzzx (W : Word) :
    R (tri x z (tri z x W))
      (tri y x (tri z x W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri z x W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B1 tie_M_B2 in
theorem NF3_base4_xyxx (W : Word) :
    R (tri x y (tri x x W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B1 tie_M_B2 in
theorem NF3_base4_xyxy (W : Word) :
    R (tri x y (tri x y W))
      (tri y x (tri y y W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z y W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y y W)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_B2 in
theorem NF3_base4_xxzz (W : Word) :
    R (tri x x (tri z z W))
      (tri y x (tri y z W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z z W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y z W))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_B2 in
theorem NF3_base4_xxzx (W : Word) :
    R (tri x x (tri z x W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B2 in
theorem NF3_base4_yzyy (W : Word) :
    R (tri y z (tri y y W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W)))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_B2 in
theorem NF3_base4_yzyz (W : Word) :
    R (tri y z (tri y z W))
      (tri y x (tri z z W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_B1 in
theorem NF3_base4_yyxx (W : Word) :
    R (tri y y (tri x x W))
      (tri y x (tri z x W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
theorem NF3_base4_yyxy (W : Word) :
    R (tri y y (tri x y W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W)))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))))

include tie_refl in
theorem NF3_base4_yxxx (W : Word) :
    R (tri y x (tri x x W))
      (tri y x (tri x x W)) :=
  (tie_refl (tri y x (tri x x W)))

include tie_refl in
theorem NF3_base4_yxxy (W : Word) :
    R (tri y x (tri x y W))
      (tri y x (tri x y W)) :=
  (tie_refl (tri y x (tri x y W)))

include tie_refl in
theorem NF3_base4_yxyy (W : Word) :
    R (tri y x (tri y y W))
      (tri y x (tri y y W)) :=
  (tie_refl (tri y x (tri y y W)))

include tie_refl in
theorem NF3_base4_yxyz (W : Word) :
    R (tri y x (tri y z W))
      (tri y x (tri y z W)) :=
  (tie_refl (tri y x (tri y z W)))

include tie_refl in
theorem NF3_base4_yxzz (W : Word) :
    R (tri y x (tri z z W))
      (tri y x (tri z z W)) :=
  (tie_refl (tri y x (tri z z W)))

include tie_refl in
theorem NF3_base4_yxzx (W : Word) :
    R (tri y x (tri z x W))
      (tri y x (tri z x W)) :=
  (tie_refl (tri y x (tri z x W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem NF3_base4_zzyy (W : Word) :
    R (tri z z (tri y y W))
      (tri y x (tri x y W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x y W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x y W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri x y W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem NF3_base4_zzyz (W : Word) :
    R (tri z z (tri y z W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x z W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z W)))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem NF3_base4_zyxx (W : Word) :
    R (tri z y (tri x x W))
      (tri y x (tri x x W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri x x W))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem NF3_base4_zyxy (W : Word) :
    R (tri z y (tri x y W))
      (tri y x (tri x y W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x y W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri x y W))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem NF3_base4_zyyy (W : Word) :
    R (tri z y (tri y y W))
      (tri y x (tri y y W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y y W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y y W))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem NF3_base4_zyyz (W : Word) :
    R (tri z y (tri y z W))
      (tri y x (tri y z W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y z W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y z W))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem NF3_base4_zyzz (W : Word) :
    R (tri z y (tri z z W))
      (tri y x (tri z z W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri z z W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri z z W))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem NF3_base4_zyzx (W : Word) :
    R (tri z y (tri z x W))
      (tri y x (tri z x W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri z x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri z x W))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
theorem NF3_base4_zxzz (W : Word) :
    R (tri z x (tri z z W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x z W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z W)))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
theorem NF3_base4_zxzx (W : Word) :
    R (tri z x (tri z x W))
      (tri y x (tri x x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri x x W)))))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_base3_xzx :
    R (tri x z x)
      (tri y x x) :=
  (tie_back tie_refl tie_meet (tie_M_F1 x))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_base3_xzy :
    R (tri x z y)
      (tri y x y) :=
  (tie_back tie_refl tie_meet (tie_M_F1 y))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_base3_xzz :
    R (tri x z z)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_M_F1 z))

include tie_refl tie_meet tie_M_F1 tie_M_B1 tie_M_B2 in
theorem NF3_base3_xyx :
    R (tri x y x)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 x)
    (tie_trans tie_refl tie_meet (tie_M_B2 x)
    (tie_back tie_refl tie_meet (tie_M_F1 y))))

include tie_refl tie_meet tie_M_F1 tie_M_B2 in
theorem NF3_base3_xxz :
    R (tri x x z)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_M_B2 x)
    (tie_back tie_refl tie_meet (tie_M_F1 y)))

include tie_refl tie_meet tie_M_B2 in
theorem NF3_base3_yzy :
    R (tri y z y)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 y))

include tie_M_B1 in
theorem NF3_base3_yyx :
    R (tri y y x)
      (tri y x z) :=
  (tie_M_B1 y)

include tie_refl in
theorem NF3_base3_yxx :
    R (tri y x x)
      (tri y x x) :=
  (tie_refl (tri y x x))

include tie_refl in
theorem NF3_base3_yxy :
    R (tri y x y)
      (tri y x y) :=
  (tie_refl (tri y x y))

include tie_refl in
theorem NF3_base3_yxz :
    R (tri y x z)
      (tri y x z) :=
  (tie_refl (tri y x z))

include tie_refl tie_meet tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem NF3_base3_zzy :
    R (tri z z y)
      (tri y x x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B1 z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 x))
    (tie_back tie_refl tie_meet (tie_M_F1 x)))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem NF3_base3_zyx :
    R (tri z y x)
      (tri y x x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 x))
    (tie_back tie_refl tie_meet (tie_M_F1 x)))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem NF3_base3_zyy :
    R (tri z y y)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 y))
    (tie_back tie_refl tie_meet (tie_M_F1 y)))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem NF3_base3_zyz :
    R (tri z y z)
      (tri y x z) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 z))
    (tie_back tie_refl tie_meet (tie_M_F1 z)))

include tie_refl tie_meet tie_M_F1 tie_M_F2 tie_M_B1 in
theorem NF3_base3_zxz :
    R (tri z x z)
      (tri y x x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B1 z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 x))
    (tie_back tie_refl tie_meet (tie_M_F1 x))))

include tie_refl tie_meet tie_M_F1 in
theorem NF3_centre_meets_front (w : Word) :
    R (tri x z w)
      (tri y x w) :=
  (tie_back tie_refl tie_meet (tie_M_F1 w))

include tie_refl tie_meet tie_M_B1 in
theorem NF3_centre_meets_back (w : Word) :
    R (tri w x z)
      (tri w y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem NF3_centre_turns_A (P : Word) (W : Word) :
    R (tri y x (tri x P W))
      (tri z z (tri y P W)) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 (tri x P W))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri x P W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x P W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 z) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z P W))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_B2 in
theorem NF3_centre_turns_B (P : Word) (W : Word) :
    R (tri y x (tri z P W))
      (tri y z (tri y P W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z P W)))

include tie_M_F1 in
theorem NF3_centre_turns_C (P : Word) (W : Word) :
    R (tri y x (tri y P W))
      (tri x z (tri y P W)) :=
  (tie_M_F1 (tri y P W))

include tie_refl in
theorem Nest3_ltrefl (a : Word) :
    R a
      a :=
  (tie_refl a)

include tie_M_F1 in
theorem Nest3_ltF1 (w : Word) :
    R (tri y x w)
      (tri x z w) :=
  (tie_M_F1 w)

include tie_M_F2 in
theorem Nest3_ltF2 (w : Word) :
    R (tri x z w)
      (tri z y w) :=
  (tie_M_F2 w)

include tie_refl tie_meet tie_M_B2 in
theorem Nest3_ltB1 (w : Word) :
    R (tri w z y)
      (tri w x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 w))

include tie_refl tie_meet tie_M_B1 in
theorem Nest3_ltB2 (w : Word) :
    R (tri w x z)
      (tri w y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 w))

include tie_refl tie_meet tie_N12_z tie_N23_z in
theorem Rung3_step_in (u : Word) (c : Word) (v : Word) :
    R (tri u (tri x z c) v)
      (tri (tri u x z) c v) :=
  (tie_trans tie_refl tie_meet (tie_N23_z u x c v)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z u x c v)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B2 in
theorem Rung3_half_l1 (w : Word) :
    R (tri (tri x x z) (tri x z y) w)
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x (tri x z y) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x y w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z y w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z y w)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x z w)))
    (tie_M_F1 (tri x z (tri x z w))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
theorem Rung3_half_l2 (w : Word) :
    R (tri (tri y x z) (tri x z z) w)
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x (tri x z z) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x z w)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z w))))
    (tie_M_F1 (tri x z (tri x z w))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Rung3_half_l3 (w : Word) :
    R (tri (tri z x z) (tri x z x) w)
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x (tri x z x) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x x w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x w)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x w))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri z x w))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 w)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x z w)))
    (tie_M_F1 (tri x z (tri x z w)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_B1 in
theorem Rung3_half_r1 (w : Word) :
    R (tri w (tri x z y) (tri x x z))
      (tri (tri (tri w x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_N23_z w x y (tri x x z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x y (tri x x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 w)) (tie_refl y) (tie_refl (tri x x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y y (tri x x z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 w) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x z))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x z))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_B2 in
theorem Rung3_half_r2 (w : Word) :
    R (tri w (tri x z z) (tri y x z))
      (tri (tri (tri w x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_N23_z w x z (tri y x z))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x z))))))

include tie_refl tie_meet tie_N12_z tie_N23_z in
theorem Rung3_half_r3 (w : Word) :
    R (tri w (tri x z x) (tri z x z))
      (tri (tri (tri w x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_N23_z w x x (tri z x z))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Rung3_turn_l1 (w : Word) :
    R (tri (tri (tri y x z) x z) (tri x z (tri x z y)) w)
      (tri x z (tri x z (tri x z (tri x z (tri x z w))))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) x (tri x z (tri x z y)) w)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z (tri x z (tri x z y)) w))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri x z y) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x y w)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x (tri z y w))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri z x (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z y w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z y w)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri x z (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x z (tri x z (tri x z w)))))
    (tie_M_F1 (tri x z (tri x z (tri x z (tri x z w)))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Rung3_turn_l2 (w : Word) :
    R (tri (tri (tri x x z) x z) (tri x z (tri x z x)) w)
      (tri x z (tri x z (tri x z (tri x z (tri x z w))))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x (tri x z (tri x z x)) w)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z (tri x z (tri x z x)) w))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri x z x) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x x w)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x (tri z x (tri z x w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z x (tri z x (tri z x w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z x (tri z x (tri z x w))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri z x (tri z x (tri z x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x w)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri z x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri x z (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x z (tri x z (tri x z w)))))
    (tie_M_F1 (tri x z (tri x z (tri x z (tri x z w)))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Rung3_turn_l3 (w : Word) :
    R (tri (tri (tri z x z) x z) (tri x z (tri x z z)) w)
      (tri x z (tri x z (tri x z (tri x z (tri x z w))))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z x z) x (tri x z (tri x z z)) w)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z (tri x z (tri x z z)) w))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri x z z) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x z w)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x (tri z x (tri z z w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x (tri z x (tri z z w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x (tri z x (tri z z w))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x x (tri z x (tri z x (tri z z w))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x (tri z x (tri z z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x (tri z z w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z x (tri z z w))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z x (tri z z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri z x (tri z z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri x z (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x z (tri x z (tri x z w)))))
    (tie_M_F1 (tri x z (tri x z (tri x z (tri x z w)))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
theorem Rung3_turn_r1 (w : Word) :
    R (tri w (tri x z (tri x z x)) (tri (tri z x z) x z))
      (tri (tri (tri (tri (tri w x z) x z) x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z w x (tri x z x) (tri (tri z x z) x z))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x x (tri (tri z x z) x z))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x z))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri (tri (tri w x z) x z) x z) x x z)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri (tri w x z) x z) x x (tri z x z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x (tri z x (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x (tri z x (tri z x z)))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_B2 in
theorem Rung3_turn_r2 (w : Word) :
    R (tri w (tri x z (tri x z z)) (tri (tri y x z) x z))
      (tri (tri (tri (tri (tri w x z) x z) x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z w x (tri x z z) (tri (tri y x z) x z))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x z (tri (tri y x z) x z))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x z))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri (tri (tri w x z) x z) x z) x x z)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri (tri w x z) x z) x x (tri z x z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x (tri z x (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x (tri z x (tri z x z))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_B1 in
theorem Rung3_turn_r3 (w : Word) :
    R (tri w (tri x z (tri x z y)) (tri (tri x x z) x z))
      (tri (tri (tri (tri (tri w x z) x z) x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z w x (tri x z y) (tri (tri x x z) x z))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x y (tri (tri x x z) x z))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z y (tri x x (tri z x z)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 w)) (tie_refl x) (tie_refl (tri z y (tri x x (tri z x z)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x (tri z y (tri x x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri x x (tri z x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 x)) (tie_refl y) (tie_refl (tri x x (tri z x z))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri x x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri z x (tri z x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl x) (tie_refl (tri z x (tri z x z))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x (tri z x (tri z x (tri z x z)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 w) (tie_refl x) (tie_refl (tri z x (tri z x (tri z x z)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x (tri z x (tri z x z))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri (tri (tri w x z) x z) x z) x x z)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri (tri w x z) x z) x x (tri z x z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x (tri z x (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x (tri z x (tri z x z))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Rung3_pure1 (w : Word) :
    R (tri z z (tri y y (tri x x w)))
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri x x w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl y) (tie_refl (tri x x w)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri x x w))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri x x w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl y) (tie_refl (tri x x w)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y (tri x x w))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x y (tri x x w))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x y (tri x x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl x) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 w)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x z w)))
    (tie_M_F1 (tri x z (tri x z w))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
theorem Rung3_pure2 (w : Word) :
    R (tri y y (tri x x (tri z z w)))
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl x) (tie_refl (tri z z w)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z z w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z w))))
    (tie_M_F1 (tri x z (tri x z w))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B2 in
theorem Rung3_pure3 (w : Word) :
    R (tri x x (tri z z (tri y y w)))
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl z) (tie_refl (tri y y w)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y y w))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri y z (tri y y w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x z w)))
    (tie_M_F1 (tri x z (tri x z w))))))))

include tie_refl in
theorem Tri3_erefl (w : Word) :
    R w
      w :=
  (tie_refl w)

include tie_refl in
theorem Tri3_trefl (w : Word) :
    R w
      w :=
  (tie_refl w)

include tie_M_F1 in
theorem Tri3_tF1 (w : Word) :
    R (tri y x w)
      (tri x z w) :=
  (tie_M_F1 w)

include tie_M_F2 in
theorem Tri3_tF2 (w : Word) :
    R (tri x z w)
      (tri z y w) :=
  (tie_M_F2 w)

include tie_M_B1 in
theorem Tri3_tB1 (w : Word) :
    R (tri w y x)
      (tri w x z) :=
  (tie_M_B1 w)

include tie_M_B2 in
theorem Tri3_tB2 (w : Word) :
    R (tri w x z)
      (tri w z y) :=
  (tie_M_B2 w)

include tie_M_F1 in
theorem Tri3_tF_yx_xz (w : Word) :
    R (tri y x w)
      (tri x z w) :=
  (tie_M_F1 w)

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem Tri3_tF_yx_zy (w : Word) :
    R (tri y x w)
      (tri z y w) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 w)
    (tie_M_F2 w))

include tie_refl tie_meet tie_M_F1 in
theorem Tri3_tF_xz_yx (w : Word) :
    R (tri x z w)
      (tri y x w) :=
  (tie_back tie_refl tie_meet (tie_M_F1 w))

include tie_M_F2 in
theorem Tri3_tF_xz_zy (w : Word) :
    R (tri x z w)
      (tri z y w) :=
  (tie_M_F2 w)

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
theorem Tri3_tF_zy_yx (w : Word) :
    R (tri z y w)
      (tri y x w) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 w))
    (tie_back tie_refl tie_meet (tie_M_F1 w)))

include tie_refl tie_meet tie_M_F2 in
theorem Tri3_tF_zy_xz (w : Word) :
    R (tri z y w)
      (tri x z w) :=
  (tie_back tie_refl tie_meet (tie_M_F2 w))

include tie_M_B1 in
theorem Tri3_tB_yx_xz (w : Word) :
    R (tri w y x)
      (tri w x z) :=
  (tie_M_B1 w)

include tie_refl tie_meet tie_M_B1 tie_M_B2 in
theorem Tri3_tB_yx_zy (w : Word) :
    R (tri w y x)
      (tri w z y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 w)
    (tie_M_B2 w))

include tie_refl tie_meet tie_M_B1 in
theorem Tri3_tB_xz_yx (w : Word) :
    R (tri w x z)
      (tri w y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 w))

include tie_M_B2 in
theorem Tri3_tB_xz_zy (w : Word) :
    R (tri w x z)
      (tri w z y) :=
  (tie_M_B2 w)

include tie_refl tie_meet tie_M_B1 tie_M_B2 in
theorem Tri3_tB_zy_yx (w : Word) :
    R (tri w z y)
      (tri w y x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 w))
    (tie_back tie_refl tie_meet (tie_M_B1 w)))

include tie_refl tie_meet tie_M_B2 in
theorem Tri3_tB_zy_xz (w : Word) :
    R (tri w z y)
      (tri w x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 w))

include tie_refl tie_meet tie_M_F2 tie_M_B1 in
theorem Tri3_meet_xz :
    R (tri x z x)
      (tri z x z) :=
  (tie_trans tie_refl tie_meet (tie_M_F2 x)
    (tie_M_B1 z))

include tie_refl tie_meet tie_M_F1 tie_M_B1 tie_M_B2 in
theorem Tri3_meet_xy :
    R (tri x y x)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 x)
    (tie_trans tie_refl tie_meet (tie_M_B2 x)
    (tie_back tie_refl tie_meet (tie_M_F1 y))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 tie_M_B2 in
theorem Tri3_meet_yz :
    R (tri y z y)
      (tri z y z) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 y))
    (tie_trans tie_refl tie_meet (tie_M_F1 z)
    (tie_M_F2 z)))

include tie_refl tie_meet tie_M_F2 in
theorem Tri3_tristar_xz :
    R (tri z y x)
      (tri x z x) :=
  (tie_back tie_refl tie_meet (tie_M_F2 x))

include tie_M_B1 in
theorem Tri3_tristar_zz :
    R (tri z y x)
      (tri z x z) :=
  (tie_M_B1 z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Tri3_turn_x (P : Word) (W : Word) :
    R (tri y x (tri x P W))
      (tri z z (tri y P W)) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 (tri x P W))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri x P W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x P W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 z) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z P W))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_B2 in
theorem Tri3_turn_z (P : Word) (W : Word) :
    R (tri y x (tri z P W))
      (tri y z (tri y P W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z P W)))

include tie_M_F1 in
theorem Tri3_turn_y (P : Word) (W : Word) :
    R (tri y x (tri y P W))
      (tri x z (tri y P W)) :=
  (tie_M_F1 (tri y P W))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_B2 in
theorem Tri3_lap_xz_comb (W : Word) :
    R (tri x z (tri x x (tri z x W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B1 tie_M_B2 in
theorem Tri3_lap_xy_comb (W : Word) :
    R (tri x y (tri x x (tri y x W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl x) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri y x W))))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri y x W))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B2 in
theorem Tri3_lap_yz_comb (W : Word) :
    R (tri y z (tri y y (tri z y W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl (tri z y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri z y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Tri3_lap_central_x (P : Word) (W : Word) :
    R (tri y x (tri y x (tri y x (tri x P W))))
      (tri x x (tri z x (tri z x (tri z P W)))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri x P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x P W)))))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri y x (tri z x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl (tri z x (tri z P W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x (tri z P W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Tri3_lap_central_y (P : Word) (W : Word) :
    R (tri y x (tri y x (tri y x (tri y P W))))
      (tri y x (tri z x (tri z x (tri z P W)))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri y P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x P W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x x (tri z P W))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z P W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl (tri z P W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z P W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Tri3_lap_central_z (P : Word) (W : Word) :
    R (tri y x (tri y x (tri y x (tri z P W))))
      (tri z x (tri z x (tri z x (tri z P W)))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri y x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z P W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl (tri z P W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z P W)))))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri x x (tri z x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri x x (tri z x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl (tri z x (tri z P W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x (tri z P W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B2 in
theorem Tri3_lap_xz (W : Word) :
    R (tri (tri x z x) (tri x z x) W)
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri x z x) W)
    (tie_push tie_refl tie_cong (tie_N23_z x x x W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B1 tie_M_B2 in
theorem Tri3_lap_xy (W : Word) :
    R (tri (tri x y x) (tri x y x) W)
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri x y x) W)
    (tie_push tie_refl tie_cong (tie_N23_y x x x W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl x) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri y x W))))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri y x W)))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B2 in
theorem Tri3_lap_yz (W : Word) :
    R (tri (tri y z y) (tri y z y) W)
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z (tri y z y) W)
    (tie_push tie_refl tie_cong (tie_N23_z y y y W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl (tri z y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri z y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_M_F1 tie_M_B1 tie_M_B2 in
theorem Tri3_one_lap (W : Word) :
    R (tri (tri x z x) (tri x z x) W)
      (tri (tri x y x) (tri x y x) W) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x z (tri x z x) W) (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x z x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_M_B2 x) (tie_back tie_refl tie_meet
    (tie_M_F1 y)))) (tie_N23_x z y y x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x z
    (tri x y x) W)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2
    x)) (tie_back tie_refl tie_meet (tie_M_B1 x))))))

include tie_refl tie_meet tie_M_F1 in
theorem Tri3_meet_turn_xz :
    R (tri x z x)
      (tri y x x) :=
  (tie_back tie_refl tie_meet (tie_M_F1 x))

include tie_refl tie_meet tie_M_F2 tie_M_B1 tie_M_B2 in
theorem Tri3_meet_turn_xz' :
    R (tri x z x)
      (tri z z y) :=
  (tie_trans tie_refl tie_meet (tie_M_F2 x)
    (tie_trans tie_refl tie_meet (tie_M_B1 z)
    (tie_M_B2 z)))

include tie_refl tie_meet tie_M_B1 tie_M_B2 in
theorem Tri3_meet_turn_xy :
    R (tri x y x)
      (tri x z y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 x)
    (tie_M_B2 x))

include tie_refl tie_meet tie_M_B2 in
theorem Tri3_meet_turn_yz :
    R (tri y z y)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 y))

include tie_refl tie_meet tie_M_F2 in
theorem Tri3_count3_zyy :
    R (tri z y y)
      (tri x z y) :=
  (tie_back tie_refl tie_meet (tie_M_F2 y))

include tie_M_B2 in
theorem Tri3_count3_xxz :
    R (tri x x z)
      (tri x z y) :=
  (tie_M_B2 x)

include tie_M_F2 in
theorem Tri3_count3_xzz :
    R (tri x z z)
      (tri z y z) :=
  (tie_M_F2 z)

include tie_M_B1 in
theorem Tri3_count3_yyx :
    R (tri y y x)
      (tri y x z) :=
  (tie_M_B1 y)

include tie_refl tie_meet tie_M_F2 tie_M_B1 in
theorem Tri3_ABC_meet :
    R (tri x z x)
      (tri z x z) :=
  (tie_trans tie_refl tie_meet (tie_M_F2 x)
    (tie_M_B1 z))

include tie_refl tie_meet tie_M_F2 in
theorem Tri3_ABC_tristar :
    R (tri z y x)
      (tri x z x) :=
  (tie_back tie_refl tie_meet (tie_M_F2 x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B2 in
theorem Tri3_ABC_lap (W : Word) :
    R (tri (tri x z x) (tri x z x) W)
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri x z x) W)
    (tie_push tie_refl tie_cong (tie_N23_z x x x W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))))))

include tie_refl tie_meet tie_N12_y tie_N12_z tie_N23_y tie_N23_z in
theorem Twelve3_wclose_comb_x (w' : Word) :
    R (tri (tri (tri w' y z) x y) z x)
      (tri w' y (tri z x (tri y z x))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri w' y z) x z x)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w' y x (tri y z x)))

include tie_refl tie_meet tie_N12_z tie_N23_z in
theorem Twelve3_wclose_comb_x' (w' : Word) :
    R (tri (tri (tri w' z z) z z) z z)
      (tri w' z (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w' z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w' z z (tri z z z)))

include tie_refl tie_meet tie_N12_x tie_N12_y tie_N23_x tie_N23_y in
theorem Twelve3_wclose_comb_y (w' : Word) :
    R (tri (tri (tri w' x y) z x) y z)
      (tri w' x (tri y z (tri x y z))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri w' x y) z y z)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w' x z (tri x y z)))

include tie_refl tie_meet tie_N12_y tie_N23_y in
theorem Twelve3_wclose_comb_y' (w' : Word) :
    R (tri (tri (tri w' y y) y y) y y)
      (tri w' y (tri y y (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri w' y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w' y y (tri y y y)))

include tie_refl tie_meet tie_N12_x tie_N12_z tie_N23_x tie_N23_z in
theorem Twelve3_wclose_comb_z (w' : Word) :
    R (tri (tri (tri w' z x) y z) x y)
      (tri w' z (tri x y (tri z x y))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w' z x) y x y)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w' z y (tri z x y)))

include tie_refl tie_meet tie_N12_x tie_N23_x in
theorem Twelve3_wclose_comb_z' (w' : Word) :
    R (tri (tri (tri w' x x) x x) x x)
      (tri w' x (tri x x (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri w' x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w' x x (tri x x x)))

end

end Tristar3.Braid
