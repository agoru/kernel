module

prelude
public import NativeSteps

/-!
# The ties of the law of M at its own law, with the nesting at the frame's letters

The law of M at a frame `(x, y, z)`, its words read as the 3+1 (the act the centre, its first and last places the dual
legs, its middle place the self-dual leg): the form, the nesting at the frame's three letters, and M's clauses
`y x ~ x z ~ z y` in front of every word (`tie_M_F1`, `tie_M_F2`) and behind it (`tie_M_B1`, `tie_M_B2`): 13 rules,
each a hypothesis over `R`. The tie of `braid/Tri3` (`TTie`) nests at every word; here the nesting is at the three
letters alone, and at a word they write by the lift of nesting (`nest12_tri`, `nest23_tri`).

Each theorem is one of M's ties of the TriStar at its frame with words alone, its two words read off the text of
`braid/` (`gen_braid.py`), in the namespace `Tristar3.Braid` and named by its module and its name in `braid/`. The
ties are those of `TTie` (`braid/Tri3`) and, over the copy of the word in `braid/Letters3` (the same four
constructors, so the same text), of `StarTie` (`braid/Centre3`, the same clauses), `CenTie` (the clauses with no
nesting) and `LiftTie` (the lift in place of the nesting) of `braid/Nest3`, and the positive tie `ETie` (the form with
the nesting at every word): the rules of each are `TTie`'s or fewer. A tie that `braid/` states at the letters
`(A, C, B)` is written at the frame `(x, y, z)`, of which the stated one is the instance. A tie whose chain nests at a
word variable is not written here (`sN12` of `Centre3`, `sN23` of `Centre3`, `slift` of `Centre3`, `left_out` of
`Centre3`, `right_in` of `Centre3`, `left_mid` of `Centre3`, `right_out` of `Centre3`, `left_out3` of `Centre3`,
`right_in3` of `Centre3`, `left_mid3` of `Centre3`, `right_out3` of `Centre3`, `cube` of `Centre3`, `cube_right` of
`Centre3`, `eN12` of `Letters3`, `eN23` of `Letters3`, `elift` of `Letters3`, `pleft_out3` of `Levels3`, `pright_in3`
of `Levels3`, `pleft_mid3` of `Levels3`, `pright_out3` of `Levels3`, `ltlift` of `Nest3`, `fmid` of `Read3`, `mfront`
of `Read3`, `out1` of `Rung3`, `out2` of `Rung3`, `eN12` of `Tri3`, `eN23` of `Tri3`, `elift` of `Tri3`, `tN12` of
`Tri3`, `tN23` of `Tri3`, `tlift` of `Tri3`): the kernel has the nesting at every word as a conditional on the nesting
at one letter at the two dual places (`nest12_of_out`, `nest23_of_out`).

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
/-- `srefl` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_srefl (a : Word) :
    R a
      a :=
  (tie_refl a)

include tie_refl tie_meet tie_M_F1 in
/-- `sF_xz_yx` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sF_xz_yx (w : Word) :
    R (tri x z w)
      (tri y x w) :=
  (tie_back tie_refl tie_meet (tie_M_F1 w))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `sF_yx_zy` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sF_yx_zy (w : Word) :
    R (tri y x w)
      (tri z y w) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 w)
    (tie_M_F2 w))

include tie_refl tie_meet tie_M_B1 in
/-- `sB_xz_yx` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sB_xz_yx (w : Word) :
    R (tri w x z)
      (tri w y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 w))

include tie_refl tie_meet tie_M_B1 tie_M_B2 in
/-- `sB_yx_zy` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sB_yx_zy (w : Word) :
    R (tri w y x)
      (tri w z y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 w)
    (tie_M_B2 w))

include tie_M_F2 in
/-- `sF_xz_zy` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sF_xz_zy (w : Word) :
    R (tri x z w)
      (tri z y w) :=
  (tie_M_F2 w)

include tie_M_F1 in
/-- `sF_yx_xz` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sF_yx_xz (w : Word) :
    R (tri y x w)
      (tri x z w) :=
  (tie_M_F1 w)

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `sF_zy_yx` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sF_zy_yx (w : Word) :
    R (tri z y w)
      (tri y x w) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 w))
    (tie_back tie_refl tie_meet (tie_M_F1 w)))

include tie_refl tie_meet tie_M_F2 in
/-- `sF_zy_xz` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sF_zy_xz (w : Word) :
    R (tri z y w)
      (tri x z w) :=
  (tie_back tie_refl tie_meet (tie_M_F2 w))

include tie_M_B2 in
/-- `sB_xz_zy` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sB_xz_zy (w : Word) :
    R (tri w x z)
      (tri w z y) :=
  (tie_M_B2 w)

include tie_M_B1 in
/-- `sB_yx_xz` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sB_yx_xz (w : Word) :
    R (tri w y x)
      (tri w x z) :=
  (tie_M_B1 w)

include tie_refl tie_meet tie_M_B1 tie_M_B2 in
/-- `sB_zy_yx` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sB_zy_yx (w : Word) :
    R (tri w z y)
      (tri w y x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 w))
    (tie_back tie_refl tie_meet (tie_M_B1 w)))

include tie_refl tie_meet tie_M_B2 in
/-- `sB_zy_xz` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_sB_zy_xz (w : Word) :
    R (tri w z y)
      (tri w x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 w))

include tie_M_F2 in
/-- `atom_left` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_atom_left :
    R (tri x z x)
      (tri z y x) :=
  (tie_M_F2 x)

include tie_refl tie_meet tie_M_B1 in
/-- `atom_right` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_atom_right :
    R (tri z x z)
      (tri z y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 z))

include tie_refl tie_meet tie_M_F2 tie_M_B1 in
/-- `meet_duals` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_meet_duals :
    R (tri x z x)
      (tri z x z) :=
  (tie_trans tie_refl tie_meet (tie_M_F2 x)
    (tie_M_B1 z))

include tie_refl tie_meet tie_M_F1 tie_M_B1 tie_M_B2 in
/-- `meet_left` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_meet_left :
    R (tri x y x)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 x)
    (tie_trans tie_refl tie_meet (tie_M_B2 x)
    (tie_back tie_refl tie_meet (tie_M_F1 y))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 tie_M_B2 in
/-- `meet_right` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_meet_right :
    R (tri y z y)
      (tri z y z) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 y))
    (tie_trans tie_refl tie_meet (tie_M_F1 z)
    (tie_M_F2 z)))

include tie_refl tie_meet tie_M_F2 tie_M_B1 in
/-- `cross_x` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_cross_x :
    R (tri x z x)
      (tri z x z) :=
  (tie_trans tie_refl tie_meet (tie_M_F2 x)
    (tie_M_B1 z))

include tie_refl tie_meet tie_M_F1 in
/-- `cross_z` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_cross_z :
    R (tri x z z)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_M_F1 z))

include tie_refl tie_meet tie_M_B2 in
/-- `cross_y` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_cross_y :
    R (tri x z y)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 x))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `lap_x` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_lap_x :
    R (tri x z (tri x z (tri x z x)))
      (tri (tri (tri x x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 x)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_B1 z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x z)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `lap_z` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_lap_z :
    R (tri x z (tri x z (tri x z z)))
      (tri (tri (tri z x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 z))))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri x z (tri y x z)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x z))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x z)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `lap_y` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_lap_y :
    R (tri x z (tri x z (tri x z y)))
      (tri (tri (tri y x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x z y))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x z y)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z y))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `undo3_meet` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_undo3_meet (w : Word) :
    R (tri x z (tri x z (tri x z w)))
      (tri z x (tri z x (tri z x w))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 w))))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri x z (tri y x w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y x w)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x w))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x w)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `odnu3_meet` of `braid/Centre3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Centre3_odnu3_meet (w : Word) :
    R (tri (tri (tri w z x) z x) z x)
      (tri (tri (tri w x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri w z x) z z x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w z z (tri x z x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 x)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_B1 z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w z x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 w)) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x z)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `cube_row_x` of `braid/Cube3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Cube3_cube_row_x (W : Word) :
    R (tri x x (tri x z (tri x y W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x y W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x y W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z y W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri z y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `row_cube_x` of `braid/Cube3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Cube3_row_cube_x (W : Word) :
    R (tri z x (tri y x (tri x x W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y x (tri y x W))))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri y x W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `cube_row_y` of `braid/Cube3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri y x W))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `row_cube_y` of `braid/Cube3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `cube_row_z` of `braid/Cube3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Cube3_cube_row_z (W : Word) :
    R (tri z z (tri z y (tri z x W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y x (tri y x W))))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri y x W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `row_cube_z` of `braid/Cube3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Cube3_row_cube_z (W : Word) :
    R (tri y z (tri x z (tri z z W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 y)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri y x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri y x W))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `six_rows_x` of `braid/Cube3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Cube3_six_rows_x (W : Word) :
    R (tri x x (tri x x (tri x x (tri z x (tri y z (tri x y W))))))
      (tri y x (tri y x (tri y x (tri y x (tri y x (tri y x W)))))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y z (tri x y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri y z (tri x y W))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri y z (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x z (tri y z (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y z (tri x y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y z (tri x y W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z z (tri y z (tri x y W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z z (tri y z (tri x y W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z z (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri z z (tri y z (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x z (tri z z (tri y z (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri z z (tri y z (tri x y W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri z z (tri y z (tri x y W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri z z (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z z (tri z z (tri y z (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z z (tri z z (tri y z (tri x y W))))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z z (tri z z (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri z z (tri z z (tri y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri x y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri x y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x y W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z x (tri z y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z x (tri z y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z y W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl x) (tie_refl (tri z y W)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri z y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri y x (tri z y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri y x (tri z y W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x (tri z y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x (tri z y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri y x (tri z y W))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x (tri z y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri z y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri y x (tri y x (tri z y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri y x (tri z y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W)))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W))))))))))))))))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `six_rows_y` of `braid/Cube3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri y z W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl x) (tie_refl (tri y z W)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri y z W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x z (tri y z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri x z (tri y z W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x z (tri y z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri x z (tri y z W))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri x z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x z (tri y z W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y z W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y z W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z x (tri z z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z x (tri z z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z z (tri y z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl x) (tie_refl (tri z z (tri y z W))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri z z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri y x (tri z z (tri y z W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri y x (tri z z (tri y z W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x (tri z z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x (tri z z (tri y z W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri y x (tri z z (tri y z W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x (tri z z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri z z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri y x (tri y x (tri z z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri y x (tri z z (tri y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri y x W)))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))))))))))))))))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `six_rows_z` of `braid/Cube3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Cube3_six_rows_z (W : Word) :
    R (tri z z (tri z z (tri z z (tri y z (tri x y (tri z x W))))))
      (tri y x (tri y x (tri y x (tri y x (tri y x (tri y x W)))))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x y (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri x y (tri z x W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x y (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri x y (tri z x W))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x y (tri z x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y (tri z x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl y) (tie_refl (tri z x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z x (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z x (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z y (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl x) (tie_refl (tri z y (tri z x W))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri z y (tri z x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x z (tri z y (tri z x W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri x z (tri z y (tri z x W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x z (tri z y (tri z x W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri x z (tri z y (tri z x W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri x z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x z (tri z y (tri z x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri z y (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri z y (tri z x W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z x (tri z z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z x (tri z z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z z (tri z y (tri z x W)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl x) (tie_refl (tri z z (tri z y (tri z x W)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri z z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri y x (tri z z (tri z y (tri z x W))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri y x (tri z z (tri z y (tri z x W))))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x (tri z z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x (tri z z (tri z y (tri z x W))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri y x (tri z z (tri z y (tri z x W))))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x (tri z z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri z z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y x (tri y x (tri z z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri y x (tri z z (tri z y (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri y x (tri y x W)))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri y x W))))))))))))))))))))))))))))))))))

include tie_refl in
/-- `erefl` of `braid/Letters3` (a tie of `ETie`), at M's law with its nesting at the frame's letters -/
theorem Letters3_erefl :
    R x
      x :=
  (tie_refl x)

include tie_refl tie_meet tie_M_F1 tie_M_B1 tie_M_B2 in
/-- `pturn_y` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_pturn_y :
    R (tri y x y)
      (tri x y x) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 x))
    (tie_back tie_refl tie_meet (tie_M_B1 x))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `pturn_x` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_pturn_x :
    R (tri y x x)
      (tri z y x) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 x)
    (tie_M_F2 x))

include tie_refl tie_meet tie_M_B1 in
/-- `pturn_z` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_pturn_z :
    R (tri y x z)
      (tri y y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_xy_f1` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_xy_f1 (w : Word) :
    R (tri (tri x y (tri x y x)) (tri y y (tri x y x)) w)
      (tri (tri y y (tri x y x)) (tri z y (tri x y x)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_y tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_x) x y (tri y y (tri x y x)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y y (tri x y x)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri x y x) w)
    (tie_push tie_refl tie_cong (tie_N23_y y x x w)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri x y (tri y x (tri y x w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 x) (tie_refl y) (tie_refl (tri x y (tri y x (tri y x w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri x y (tri y x (tri y x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y (tri y x (tri y x w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl y) (tie_refl (tri y x (tri y x w))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri y x (tri y x w))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z y (tri y x (tri y x w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z y (tri y x (tri y x w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z y (tri y x (tri y x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri z y (tri y x (tri y x w)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri z y (tri y x (tri y x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri z y (tri y x (tri y x w)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri z y (tri y x (tri y x w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 y)) (tie_refl y) (tie_refl (tri z y (tri y x (tri y x w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri z y (tri y x (tri y x w))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri y x (tri y x w)))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_y tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_x) y y (tri z y (tri x y x)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri z y (tri x y x)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri x y x) w)
    (tie_push tie_refl tie_cong (tie_N23_y y x x w))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_xy_f2` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_xy_f2 (w : Word) :
    R (tri (tri y y (tri x y x)) (tri z y (tri x y x)) w)
      (tri (tri z y (tri x y x)) (tri x y (tri x y x)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_y tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_x) y y (tri z y (tri x y x)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri z y (tri x y x)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri x y x) w)
    (tie_push tie_refl tie_cong (tie_N23_y y x x w)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri x z (tri y x (tri y x w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl y) (tie_refl (tri x z (tri y x (tri y x w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri x z (tri y x (tri y x w))))))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri z y (tri x z (tri y x (tri y x w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x (tri y x w))))))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri z y (tri y x (tri y x (tri y x w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri y x (tri y x (tri y x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri y x (tri y x w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl (tri y x (tri y x w))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y x (tri y x w))))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y x (tri y x w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 x)) (tie_refl x) (tie_refl (tri y x (tri y x w))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y x (tri y x w))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_y tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_x) z y (tri x y (tri x y x)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri x y (tri x y x)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri x y x) w)
    (tie_push tie_refl tie_cong (tie_N23_y y x x w))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_xy_b1` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_xy_b1 (w : Word) :
    R (tri w (tri x y (tri x y x)) (tri y y (tri x y x)))
      (tri w (tri y y (tri x y x)) (tri z y (tri x y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y w x (tri x y x) (tri y y (tri x y x)))
    (tie_push tie_refl tie_cong (tie_N23_y y x x (tri y y (tri x y x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri y x (tri y y (tri x y x)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri y y (tri x y x)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x z (tri y y (tri x y x)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y y (tri x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y y (tri x y x))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y y (tri x y x))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z z (tri y y (tri x y x)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 w)) (tie_refl x) (tie_refl (tri z z (tri y y (tri x y x)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x (tri z z (tri y y (tri x y x))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y (tri x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl z) (tie_refl (tri y y (tri x y x))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y y (tri x y x))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y z (tri y y (tri x y x))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri x y x)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl (tri x y x)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri x y x)))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y w y (tri x y x) (tri z y (tri x y x)))
    (tie_push tie_refl tie_cong (tie_N23_y y x x (tri z y (tri x y x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_xy_b2` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_xy_b2 (w : Word) :
    R (tri w (tri y y (tri x y x)) (tri z y (tri x y x)))
      (tri w (tri z y (tri x y x)) (tri x y (tri x y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y w y (tri x y x) (tri z y (tri x y x)))
    (tie_push tie_refl tie_cong (tie_N23_y y x x (tri z y (tri x y x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri y x (tri z y (tri x y x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y z (tri y x (tri z y (tri x y x)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 w) (tie_refl z) (tie_refl (tri y x (tri z y (tri x y x)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x z (tri y x (tri z y (tri x y x))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri x y x)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 y)) (tie_refl y) (tie_refl (tri x y x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri x y x))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x z (tri y y (tri x y (tri x y x)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 w) (tie_refl z) (tie_refl (tri y y (tri x y (tri x y x)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w z z (tri y y (tri x y (tri x y x))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri x y (tri x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl (tri x y (tri x y x))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri x y (tri x y x))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x y (tri x y x))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x y (tri x y x))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y w z (tri x y x) (tri x y (tri x y x)))
    (tie_push tie_refl tie_cong (tie_N23_y y x x (tri x y (tri x y x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_xz_f1` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_xz_f1 (w : Word) :
    R (tri (tri y z (tri y z y)) (tri z z (tri y z y)) w)
      (tri (tri z z (tri y z y)) (tri x z (tri y z y)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_z tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_N23_y) y z (tri z z (tri y z y)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z (tri z z (tri y z y)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri y z y) w)
    (tie_push tie_refl tie_cong (tie_N23_z z y y w)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri y z (tri z y (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl z) (tie_refl (tri y z (tri z y (tri z y w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri y z (tri z y (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri z z (tri y z (tri z y (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri z z (tri y z (tri z y (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri z y (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri z y (tri z y w))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri z y (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri z y (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri z y (tri z y w))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri z y (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z y (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri y x (tri z y (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x (tri z y (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y x (tri z y (tri z y w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x (tri z y (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x (tri z y (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 z) (tie_refl z) (tie_refl (tri y x (tri z y (tri z y w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri y x (tri z y (tri z y w))))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_z tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_N23_y) z z (tri x z (tri y z y)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z (tri x z (tri y z y)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y x (tri y z y) w)
    (tie_push tie_refl tie_cong (tie_N23_z z y y w))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_xz_f2` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_xz_f2 (w : Word) :
    R (tri (tri z z (tri y z y)) (tri x z (tri y z y)) w)
      (tri (tri x z (tri y z y)) (tri y z (tri y z y)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_z tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_N23_y) z z (tri x z (tri y z y)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z (tri x z (tri y z y)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y x (tri y z y) w)
    (tie_push tie_refl tie_cong (tie_N23_z z y y w)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri z y (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri z y (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri z y (tri z y (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri z y (tri z y (tri z y w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri z y (tri z y (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri z y (tri z y (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri z y (tri z y (tri z y w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri z y (tri z y (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z y (tri z y (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri z y (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl y) (tie_refl (tri z y (tri z y w))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri z y (tri z y w))))))
    (tie_back tie_refl tie_meet (tie_M_F2 (tri y z (tri y y (tri z y (tri z y w))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_z tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_N23_y) x z (tri y z (tri y z y)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z (tri y z (tri y z y)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri y z y) w)
    (tie_push tie_refl tie_cong (tie_N23_z z y y w))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_xz_b1` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_xz_b1 (w : Word) :
    R (tri w (tri y z (tri y z y)) (tri z z (tri y z y)))
      (tri w (tri z z (tri y z y)) (tri x z (tri y z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z w y (tri y z y) (tri z z (tri y z y)))
    (tie_push tie_refl tie_cong (tie_N23_z z y y (tri z z (tri y z y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z y (tri z z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y z (tri z y (tri z z (tri y z y)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 w) (tie_refl z) (tie_refl (tri z y (tri z z (tri y z y)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x z (tri z y (tri z z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x z (tri z y (tri z z (tri y z y)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 w) (tie_refl z) (tie_refl (tri z y (tri z z (tri y z y)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w z z (tri z y (tri z z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri y z y)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 y)) (tie_refl z) (tie_refl (tri y z y)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri x z (tri y z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl (tri x z (tri y z y))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri x z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri z y (tri x z (tri y z y)))))
    (tie_push tie_refl tie_cong (tie_M_F2 (tri z y (tri x z (tri y z y)))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z w z (tri y z y) (tri x z (tri y z y)))
    (tie_push tie_refl tie_cong (tie_N23_z z y y (tri x z (tri y z y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_xz_b2` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_xz_b2 (w : Word) :
    R (tri w (tri z z (tri y z y)) (tri x z (tri y z y)))
      (tri w (tri x z (tri y z y)) (tri y z (tri y z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z w z (tri y z y) (tri x z (tri y z y)))
    (tie_push tie_refl tie_cong (tie_N23_z z y y (tri x z (tri y z y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y z y)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y z y)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y z y)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 z) (tie_refl z) (tie_refl (tri y z y)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri z z (tri y z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri z z (tri y z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri y z (tri y z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 y)) (tie_refl z) (tie_refl (tri y z (tri y z y))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri y z (tri y z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri y z (tri y z y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w z y (tri z y (tri y z (tri y z y)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 w)) (tie_refl y) (tie_refl (tri z y (tri y z (tri y z y)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x y (tri z y (tri y z (tri y z y))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z w x (tri y z y) (tri y z (tri y z y)))
    (tie_push tie_refl tie_cong (tie_N23_z z y y (tri y z (tri y z y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_yz_f1` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_yz_f1 (w : Word) :
    R (tri (tri z x (tri z x z)) (tri x x (tri z x z)) w)
      (tri (tri x x (tri z x z)) (tri y x (tri z x z)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_x tie_N23_z) (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_x tie_N23_z) z x (tri x x (tri z x z)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x (tri x x (tri z x z)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri z x z) w)
    (tie_push tie_refl tie_cong (tie_N23_x x z z w)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x (tri x z (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x (tri x z (tri x z w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x (tri x z (tri x z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri x z (tri x z w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri x z (tri x z w))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri x z (tri x z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri x z (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x z (tri x z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x z (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y x (tri z y (tri x z (tri x z w))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z y (tri x z (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl (tri z y (tri x z (tri x z w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z y (tri x z (tri x z w))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_x tie_N23_z) (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_x tie_N23_z) x x (tri y x (tri z x z)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x (tri y x (tri z x z)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri z x z) w)
    (tie_push tie_refl tie_cong (tie_N23_x x z z w))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_yz_f2` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_yz_f2 (w : Word) :
    R (tri (tri x x (tri z x z)) (tri y x (tri z x z)) w)
      (tri (tri y x (tri z x z)) (tri z x (tri z x z)) w) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_x tie_N23_z) (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_x tie_N23_z) x x (tri y x (tri z x z)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x (tri y x (tri z x z)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri z x z) w)
    (tie_push tie_refl tie_cong (tie_N23_x x z z w)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z y (tri x z (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z y (tri x z (tri x z w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z y (tri x z (tri x z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri z y (tri x z (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri z y (tri x z (tri x z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri z y (tri x z (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z (tri x z w))))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri x z (tri x z w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri x z (tri x z w))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x z (tri x z w)))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_x tie_N23_z) (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_x tie_N23_z) y x (tri z x (tri z x z)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x (tri z x (tri z x z)) w)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri z x z) w)
    (tie_push tie_refl tie_cong (tie_N23_x x z z w))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_yz_b1` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_yz_b1 (w : Word) :
    R (tri w (tri z x (tri z x z)) (tri x x (tri z x z)))
      (tri w (tri x x (tri z x z)) (tri y x (tri z x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x w z (tri z x z) (tri x x (tri z x z)))
    (tie_push tie_refl tie_cong (tie_N23_x x z z (tri x x (tri z x z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x x (tri z x z)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z x (tri z x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 y)) (tie_refl x) (tie_refl (tri z x (tri z x z))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w z y (tri x z (tri y x (tri z x z)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 w)) (tie_refl y) (tie_refl (tri x z (tri y x (tri z x z)))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x y (tri x z (tri y x (tri z x z))))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z (tri y x (tri z x z))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x w x (tri z x z) (tri y x (tri z x z)))
    (tie_push tie_refl tie_cong (tie_N23_x x z z (tri y x (tri z x z))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plvl_yz_b2` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plvl_yz_b2 (w : Word) :
    R (tri w (tri x x (tri z x z)) (tri y x (tri z x z)))
      (tri w (tri y x (tri z x z)) (tri z x (tri z x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x w x (tri z x z) (tri y x (tri z x z)))
    (tie_push tie_refl tie_cong (tie_N23_x x z z (tri y x (tri z x z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x z (tri y x (tri z x z)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x (tri z x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y x (tri z x z))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z z (tri y x (tri z x z)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 w)) (tie_refl x) (tie_refl (tri z z (tri y x (tri z x z)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w y x (tri z z (tri y x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y x (tri z x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl z) (tie_refl (tri y x (tri z x z))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y x (tri z x z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z x z))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri z x (tri z x z))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x w y (tri z x z) (tri z x (tri z x z)))
    (tie_push tie_refl tie_cong (tie_N23_x x z z (tri z x (tri z x z))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plap_x` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plap_x :
    R (tri x z (tri x z (tri x z x)))
      (tri (tri (tri x x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 x)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_B1 z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x z)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plap_y` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plap_y :
    R (tri x z (tri x z (tri x z y)))
      (tri (tri (tri y x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x z (tri x z y))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x z y)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z y))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `plap_z` of `braid/Levels3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Levels3_plap_z :
    R (tri x z (tri x z (tri x z z)))
      (tri (tri (tri z x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 z))))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri x z (tri y x z)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x z))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x z)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x z)))))

include tie_refl tie_meet tie_M_F1 in
/-- `pass_xz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_pass_xz (W : Word) :
    R (tri x z (tri y x W))
      (tri y x (tri y x W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B1 tie_M_B2 in
/-- `pass_xy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `pass_xx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `pass_yz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_pass_yz (W : Word) :
    R (tri y z (tri y x W))
      (tri y x (tri z x W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_B1 in
/-- `pass_yy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_pass_yy (W : Word) :
    R (tri y y (tri y x W))
      (tri y x (tri z z W)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 W))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z W))))

include tie_refl tie_meet tie_cong tie_M_F1 tie_M_F2 in
/-- `pass_yx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_pass_yx (W : Word) :
    R (tri y x (tri y x W))
      (tri y x (tri z y W)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 W))
    (tie_push tie_refl tie_cong (tie_M_F2 W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `pass_zz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `pass_zy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_pass_zy (W : Word) :
    R (tri z y (tri y x W))
      (tri y x (tri x z W)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 W))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x z W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri x z W)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
/-- `pass_zx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `base4_xzxx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_xzxx (W : Word) :
    R (tri x z (tri x x W))
      (tri y x (tri x x W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri x x W)))

include tie_refl tie_meet tie_M_F1 in
/-- `base4_xzxy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_xzxy (W : Word) :
    R (tri x z (tri x y W))
      (tri y x (tri x y W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri x y W)))

include tie_refl tie_meet tie_M_F1 in
/-- `base4_xzyy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_xzyy (W : Word) :
    R (tri x z (tri y y W))
      (tri y x (tri y y W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri y y W)))

include tie_refl tie_meet tie_M_F1 in
/-- `base4_xzyz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_xzyz (W : Word) :
    R (tri x z (tri y z W))
      (tri y x (tri y z W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri y z W)))

include tie_refl tie_meet tie_M_F1 in
/-- `base4_xzzz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_xzzz (W : Word) :
    R (tri x z (tri z z W))
      (tri y x (tri z z W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri z z W)))

include tie_refl tie_meet tie_M_F1 in
/-- `base4_xzzx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_xzzx (W : Word) :
    R (tri x z (tri z x W))
      (tri y x (tri z x W)) :=
  (tie_back tie_refl tie_meet (tie_M_F1 (tri z x W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B1 tie_M_B2 in
/-- `base4_xyxx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `base4_xyxy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `base4_xxzz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_xxzz (W : Word) :
    R (tri x x (tri z z W))
      (tri y x (tri y z W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z z W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y z W))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_B2 in
/-- `base4_xxzx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_xxzx (W : Word) :
    R (tri x x (tri z x W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B2 in
/-- `base4_yzyy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_yzyy (W : Word) :
    R (tri y z (tri y y W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W)))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_B2 in
/-- `base4_yzyz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_yzyz (W : Word) :
    R (tri y z (tri y z W))
      (tri y x (tri z z W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x z W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_B1 in
/-- `base4_yyxx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_yyxx (W : Word) :
    R (tri y y (tri x x W))
      (tri y x (tri z x W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
/-- `base4_yyxy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_yyxy (W : Word) :
    R (tri y y (tri x y W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl y) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 W)))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))))

include tie_refl in
/-- `base4_yxxx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_yxxx (W : Word) :
    R (tri y x (tri x x W))
      (tri y x (tri x x W)) :=
  (tie_refl (tri y x (tri x x W)))

include tie_refl in
/-- `base4_yxxy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_yxxy (W : Word) :
    R (tri y x (tri x y W))
      (tri y x (tri x y W)) :=
  (tie_refl (tri y x (tri x y W)))

include tie_refl in
/-- `base4_yxyy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_yxyy (W : Word) :
    R (tri y x (tri y y W))
      (tri y x (tri y y W)) :=
  (tie_refl (tri y x (tri y y W)))

include tie_refl in
/-- `base4_yxyz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_yxyz (W : Word) :
    R (tri y x (tri y z W))
      (tri y x (tri y z W)) :=
  (tie_refl (tri y x (tri y z W)))

include tie_refl in
/-- `base4_yxzz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_yxzz (W : Word) :
    R (tri y x (tri z z W))
      (tri y x (tri z z W)) :=
  (tie_refl (tri y x (tri z z W)))

include tie_refl in
/-- `base4_yxzx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_yxzx (W : Word) :
    R (tri y x (tri z x W))
      (tri y x (tri z x W)) :=
  (tie_refl (tri y x (tri z x W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `base4_zzyy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `base4_zzyz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_zzyz (W : Word) :
    R (tri z z (tri y z W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W)))))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `base4_zyxx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_zyxx (W : Word) :
    R (tri z y (tri x x W))
      (tri y x (tri x x W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri x x W))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `base4_zyxy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_zyxy (W : Word) :
    R (tri z y (tri x y W))
      (tri y x (tri x y W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x y W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri x y W))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `base4_zyyy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_zyyy (W : Word) :
    R (tri z y (tri y y W))
      (tri y x (tri y y W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y y W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y y W))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `base4_zyyz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_zyyz (W : Word) :
    R (tri z y (tri y z W))
      (tri y x (tri y z W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y z W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y z W))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `base4_zyzz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_zyzz (W : Word) :
    R (tri z y (tri z z W))
      (tri y x (tri z z W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri z z W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri z z W))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `base4_zyzx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_zyzx (W : Word) :
    R (tri z y (tri z x W))
      (tri y x (tri z x W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri z x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri z x W))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
/-- `base4_zxzz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_zxzz (W : Word) :
    R (tri z x (tri z z W))
      (tri y x (tri y x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri y x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
/-- `base4_zxzx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base4_zxzx (W : Word) :
    R (tri z x (tri z x W))
      (tri y x (tri x x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x W)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x x W)))
    (tie_back tie_refl tie_meet (tie_M_F1 (tri x x W)))))

include tie_refl tie_meet tie_M_F1 in
/-- `base3_xzx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_xzx :
    R (tri x z x)
      (tri y x x) :=
  (tie_back tie_refl tie_meet (tie_M_F1 x))

include tie_refl tie_meet tie_M_F1 in
/-- `base3_xzy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_xzy :
    R (tri x z y)
      (tri y x y) :=
  (tie_back tie_refl tie_meet (tie_M_F1 y))

include tie_refl tie_meet tie_M_F1 in
/-- `base3_xzz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_xzz :
    R (tri x z z)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_M_F1 z))

include tie_refl tie_meet tie_M_F1 tie_M_B1 tie_M_B2 in
/-- `base3_xyx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_xyx :
    R (tri x y x)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 x)
    (tie_trans tie_refl tie_meet (tie_M_B2 x)
    (tie_back tie_refl tie_meet (tie_M_F1 y))))

include tie_refl tie_meet tie_M_F1 tie_M_B2 in
/-- `base3_xxz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_xxz :
    R (tri x x z)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_M_B2 x)
    (tie_back tie_refl tie_meet (tie_M_F1 y)))

include tie_refl tie_meet tie_M_B2 in
/-- `base3_yzy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_yzy :
    R (tri y z y)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 y))

include tie_M_B1 in
/-- `base3_yyx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_yyx :
    R (tri y y x)
      (tri y x z) :=
  (tie_M_B1 y)

include tie_refl in
/-- `base3_yxx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_yxx :
    R (tri y x x)
      (tri y x x) :=
  (tie_refl (tri y x x))

include tie_refl in
/-- `base3_yxy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_yxy :
    R (tri y x y)
      (tri y x y) :=
  (tie_refl (tri y x y))

include tie_refl in
/-- `base3_yxz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_yxz :
    R (tri y x z)
      (tri y x z) :=
  (tie_refl (tri y x z))

include tie_refl tie_meet tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `base3_zzy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_zzy :
    R (tri z z y)
      (tri y x x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B1 z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 x))
    (tie_back tie_refl tie_meet (tie_M_F1 x)))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `base3_zyx` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_zyx :
    R (tri z y x)
      (tri y x x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 x))
    (tie_back tie_refl tie_meet (tie_M_F1 x)))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `base3_zyy` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_zyy :
    R (tri z y y)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 y))
    (tie_back tie_refl tie_meet (tie_M_F1 y)))

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `base3_zyz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_zyz :
    R (tri z y z)
      (tri y x z) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 z))
    (tie_back tie_refl tie_meet (tie_M_F1 z)))

include tie_refl tie_meet tie_M_F1 tie_M_F2 tie_M_B1 in
/-- `base3_zxz` of `braid/NF3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem NF3_base3_zxz :
    R (tri z x z)
      (tri y x x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B1 z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 x))
    (tie_back tie_refl tie_meet (tie_M_F1 x))))

include tie_refl tie_meet tie_M_F1 in
/-- `centre_meets_front` of `braid/NF3` (a tie of `TTie` at `(A, C, B)` in `braid/`), at M's law with its nesting at the frame's letters -/
theorem NF3_centre_meets_front (w : Word) :
    R (tri x z w)
      (tri y x w) :=
  (tie_back tie_refl tie_meet (tie_M_F1 w))

include tie_refl tie_meet tie_M_B1 in
/-- `centre_meets_back` of `braid/NF3` (a tie of `TTie` at `(A, C, B)` in `braid/`), at M's law with its nesting at the frame's letters -/
theorem NF3_centre_meets_back (w : Word) :
    R (tri w x z)
      (tri w y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `centre_turns_A` of `braid/NF3` (a tie of `TTie` at `(A, C, B)` in `braid/`), at M's law with its nesting at the frame's letters -/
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
/-- `centre_turns_B` of `braid/NF3` (a tie of `TTie` at `(A, C, B)` in `braid/`), at M's law with its nesting at the frame's letters -/
theorem NF3_centre_turns_B (P : Word) (W : Word) :
    R (tri y x (tri z P W))
      (tri y z (tri y P W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z P W)))

include tie_M_F1 in
/-- `centre_turns_C` of `braid/NF3` (a tie of `TTie` at `(A, C, B)` in `braid/`), at M's law with its nesting at the frame's letters -/
theorem NF3_centre_turns_C (P : Word) (W : Word) :
    R (tri y x (tri y P W))
      (tri x z (tri y P W)) :=
  (tie_M_F1 (tri y P W))

include tie_refl in
/-- `ltrefl` of `braid/Nest3` (a tie of `LiftTie`), at M's law with its nesting at the frame's letters -/
theorem Nest3_ltrefl (a : Word) :
    R a
      a :=
  (tie_refl a)

include tie_M_F1 in
/-- `ltF1` of `braid/Nest3` (a tie of `LiftTie`), at M's law with its nesting at the frame's letters -/
theorem Nest3_ltF1 (w : Word) :
    R (tri y x w)
      (tri x z w) :=
  (tie_M_F1 w)

include tie_M_F2 in
/-- `ltF2` of `braid/Nest3` (a tie of `LiftTie`), at M's law with its nesting at the frame's letters -/
theorem Nest3_ltF2 (w : Word) :
    R (tri x z w)
      (tri z y w) :=
  (tie_M_F2 w)

include tie_refl tie_meet tie_M_B2 in
/-- `ltB1` of `braid/Nest3` (a tie of `LiftTie`), at M's law with its nesting at the frame's letters -/
theorem Nest3_ltB1 (w : Word) :
    R (tri w z y)
      (tri w x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 w))

include tie_refl tie_meet tie_M_B1 in
/-- `ltB2` of `braid/Nest3` (a tie of `LiftTie`), at M's law with its nesting at the frame's letters -/
theorem Nest3_ltB2 (w : Word) :
    R (tri w x z)
      (tri w y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 w))

include tie_refl tie_meet tie_N12_z tie_N23_z in
/-- `step_in` of `braid/Rung3` (a tie of `ETie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_step_in (u : Word) (c : Word) (v : Word) :
    R (tri u (tri x z c) v)
      (tri (tri u x z) c v) :=
  (tie_trans tie_refl tie_meet (tie_N23_z u x c v)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z u x c v)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B2 in
/-- `half_l1` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_half_l1 (w : Word) :
    R (tri (tri x x z) (tri x z y) w)
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x (tri x z y) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x y w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z y w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z y w)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri z y w)))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 w)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
/-- `half_l2` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_half_l2 (w : Word) :
    R (tri (tri y x z) (tri x z z) w)
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x (tri x z z) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x z w)))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri z x (tri z z w)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z w))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z w)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `half_l3` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_half_l3 (w : Word) :
    R (tri (tri z x z) (tri x z x) w)
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x (tri x z x) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x x w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x w)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 w)))
    (tie_back tie_refl tie_meet (tie_M_F2 (tri x z (tri x z w))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_B1 in
/-- `half_r1` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_half_r1 (w : Word) :
    R (tri w (tri x z y) (tri x x z))
      (tri (tri (tri w x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_N23_z w x y (tri x x z))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x z))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_B2 in
/-- `half_r2` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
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
/-- `half_r3` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_half_r3 (w : Word) :
    R (tri w (tri x z x) (tri z x z))
      (tri (tri (tri w x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_N23_z w x x (tri z x z))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `turn_l1` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_turn_l1 (w : Word) :
    R (tri (tri (tri y x z) x z) (tri x z (tri x z y)) w)
      (tri x z (tri x z (tri x z (tri x z (tri x z w))))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) x (tri x z (tri x z y)) w)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z (tri x z (tri x z y)) w))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri x z y) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x y w)))))))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri z x (tri z x (tri z x (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x (tri z y w))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z y w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z y w)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z y w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri z y w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z (tri x z (tri z y w))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 w))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `turn_l2` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_turn_l2 (w : Word) :
    R (tri (tri (tri x x z) x z) (tri x z (tri x z x)) w)
      (tri x z (tri x z (tri x z (tri x z (tri x z w))))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x (tri x z (tri x z x)) w)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z (tri x z (tri x z x)) w))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri x z x) w)
    (tie_push tie_refl tie_cong (tie_N23_z z x x w)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl x) (tie_refl (tri z x w)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x w))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z y (tri x x (tri z x w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z y (tri x x (tri z x w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z y (tri x x (tri z x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri z y (tri x x (tri z x w)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 w)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z (tri x z w))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `turn_l3` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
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
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z y (tri x z w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl (tri z y (tri x z w))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z y (tri x z w))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri z y (tri x z w)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 (tri x z (tri x z (tri z y (tri x z w))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z w))))))))))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- `turn_r1` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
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
/-- `turn_r2` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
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
/-- `turn_r3` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_turn_r3 (w : Word) :
    R (tri w (tri x z (tri x z y)) (tri (tri x x z) x z))
      (tri (tri (tri (tri (tri w x z) x z) x z) x z) x z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z w x (tri x z y) (tri (tri x x z) x z))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x y (tri (tri x x z) x z))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x z))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl x) (tie_refl (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z x z))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri (tri (tri w x z) x z) x z) x x z)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri (tri w x z) x z) x x (tri z x z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w x z) x x (tri z x (tri z x z)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w x x (tri z x (tri z x (tri z x z))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `pure1` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_pure1 (w : Word) :
    R (tri z z (tri y y (tri x x w)))
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl x) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl x) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z x w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x z w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl z) (tie_refl (tri x z w)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x z w))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x z w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl (tri x z w)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri x z w))))
    (tie_back tie_refl tie_meet (tie_M_F2 (tri x z (tri x z w)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 in
/-- `pure2` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_pure2 (w : Word) :
    R (tri y y (tri x x (tri z z w)))
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 y) (tie_refl x) (tie_refl (tri z z w)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z z w))))
    (tie_trans tie_refl tie_meet (tie_M_F1 (tri z x (tri z z w)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 z)) (tie_refl z) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z w))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 (tri x z w)))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B2 in
/-- `pure3` of `braid/Rung3` (a tie of `StarTie`), at M's law with its nesting at the frame's letters -/
theorem Rung3_pure3 (w : Word) :
    R (tri x x (tri z z (tri y y w)))
      (tri x z (tri x z (tri x z w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y w)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl z) (tie_refl (tri y y w)))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z z (tri y y w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y w))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 y)) (tie_refl y) (tie_refl w))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x y w))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri z y w)))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F2 w)))))))

include tie_refl in
/-- `erefl` of `braid/Tri3` (a tie of `ETie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_erefl (w : Word) :
    R w
      w :=
  (tie_refl w)

include tie_refl in
/-- `trefl` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_trefl (w : Word) :
    R w
      w :=
  (tie_refl w)

include tie_M_F1 in
/-- `tF1` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tF1 (w : Word) :
    R (tri y x w)
      (tri x z w) :=
  (tie_M_F1 w)

include tie_M_F2 in
/-- `tF2` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tF2 (w : Word) :
    R (tri x z w)
      (tri z y w) :=
  (tie_M_F2 w)

include tie_M_B1 in
/-- `tB1` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tB1 (w : Word) :
    R (tri w y x)
      (tri w x z) :=
  (tie_M_B1 w)

include tie_M_B2 in
/-- `tB2` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tB2 (w : Word) :
    R (tri w x z)
      (tri w z y) :=
  (tie_M_B2 w)

include tie_M_F1 in
/-- `tF_yx_xz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tF_yx_xz (w : Word) :
    R (tri y x w)
      (tri x z w) :=
  (tie_M_F1 w)

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `tF_yx_zy` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tF_yx_zy (w : Word) :
    R (tri y x w)
      (tri z y w) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 w)
    (tie_M_F2 w))

include tie_refl tie_meet tie_M_F1 in
/-- `tF_xz_yx` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tF_xz_yx (w : Word) :
    R (tri x z w)
      (tri y x w) :=
  (tie_back tie_refl tie_meet (tie_M_F1 w))

include tie_M_F2 in
/-- `tF_xz_zy` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tF_xz_zy (w : Word) :
    R (tri x z w)
      (tri z y w) :=
  (tie_M_F2 w)

include tie_refl tie_meet tie_M_F1 tie_M_F2 in
/-- `tF_zy_yx` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tF_zy_yx (w : Word) :
    R (tri z y w)
      (tri y x w) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F2 w))
    (tie_back tie_refl tie_meet (tie_M_F1 w)))

include tie_refl tie_meet tie_M_F2 in
/-- `tF_zy_xz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tF_zy_xz (w : Word) :
    R (tri z y w)
      (tri x z w) :=
  (tie_back tie_refl tie_meet (tie_M_F2 w))

include tie_M_B1 in
/-- `tB_yx_xz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tB_yx_xz (w : Word) :
    R (tri w y x)
      (tri w x z) :=
  (tie_M_B1 w)

include tie_refl tie_meet tie_M_B1 tie_M_B2 in
/-- `tB_yx_zy` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tB_yx_zy (w : Word) :
    R (tri w y x)
      (tri w z y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 w)
    (tie_M_B2 w))

include tie_refl tie_meet tie_M_B1 in
/-- `tB_xz_yx` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tB_xz_yx (w : Word) :
    R (tri w x z)
      (tri w y x) :=
  (tie_back tie_refl tie_meet (tie_M_B1 w))

include tie_M_B2 in
/-- `tB_xz_zy` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tB_xz_zy (w : Word) :
    R (tri w x z)
      (tri w z y) :=
  (tie_M_B2 w)

include tie_refl tie_meet tie_M_B1 tie_M_B2 in
/-- `tB_zy_yx` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tB_zy_yx (w : Word) :
    R (tri w z y)
      (tri w y x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 w))
    (tie_back tie_refl tie_meet (tie_M_B1 w)))

include tie_refl tie_meet tie_M_B2 in
/-- `tB_zy_xz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tB_zy_xz (w : Word) :
    R (tri w z y)
      (tri w x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 w))

include tie_refl tie_meet tie_M_F2 tie_M_B1 in
/-- `meet_xz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_meet_xz :
    R (tri x z x)
      (tri z x z) :=
  (tie_trans tie_refl tie_meet (tie_M_F2 x)
    (tie_M_B1 z))

include tie_refl tie_meet tie_M_F1 tie_M_B1 tie_M_B2 in
/-- `meet_xy` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_meet_xy :
    R (tri x y x)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 x)
    (tie_trans tie_refl tie_meet (tie_M_B2 x)
    (tie_back tie_refl tie_meet (tie_M_F1 y))))

include tie_refl tie_meet tie_M_F1 tie_M_F2 tie_M_B2 in
/-- `meet_yz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_meet_yz :
    R (tri y z y)
      (tri z y z) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_B2 y))
    (tie_trans tie_refl tie_meet (tie_M_F1 z)
    (tie_M_F2 z)))

include tie_refl tie_meet tie_M_F2 in
/-- `tristar_xz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tristar_xz :
    R (tri z y x)
      (tri x z x) :=
  (tie_back tie_refl tie_meet (tie_M_F2 x))

include tie_M_B1 in
/-- `tristar_zz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_tristar_zz :
    R (tri z y x)
      (tri z x z) :=
  (tie_M_B1 z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `turn_x` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `turn_z` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_turn_z (P : Word) (W : Word) :
    R (tri y x (tri z P W))
      (tri y z (tri y P W)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y x P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 y) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z P W)))

include tie_M_F1 in
/-- `turn_y` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_turn_y (P : Word) (W : Word) :
    R (tri y x (tri y P W))
      (tri x z (tri y P W)) :=
  (tie_M_F1 (tri y P W))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_M_F1 tie_M_B2 in
/-- `lap_xz_comb` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_lap_xz_comb (W : Word) :
    R (tri x z (tri x x (tri z x W)))
      (tri y x (tri y x (tri y x W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_M_F1 (tri x x (tri z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B1 tie_M_B2 in
/-- `lap_xy_comb` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `lap_yz_comb` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `lap_central_x` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_lap_central_x (P : Word) (W : Word) :
    R (tri y x (tri y x (tri y x (tri x P W))))
      (tri x x (tri z x (tri z x (tri z P W)))) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 (tri y x (tri y x (tri x P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri x P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F2 (tri x P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x P W)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl (tri z x (tri z P W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z x (tri z P W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `lap_central_y` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_lap_central_y (P : Word) (W : Word) :
    R (tri y x (tri y x (tri y x (tri y P W))))
      (tri y x (tri z x (tri z x (tri z P W)))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri y x (tri y P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_M_F1 (tri y P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F2 (tri x z (tri y P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y P W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y P W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y P W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z P W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl P) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x P W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `lap_central_z` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_lap_central_z (P : Word) (W : Word) :
    R (tri y x (tri y x (tri y x (tri z P W))))
      (tri z x (tri z x (tri z x (tri z P W)))) :=
  (tie_trans tie_refl tie_meet (tie_M_F1 (tri y x (tri y x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_M_F1 (tri y x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_M_F2 (tri x z (tri y x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y z (tri y x (tri z P W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B1 z) (tie_refl z) (tie_refl (tri y x (tri z P W))))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri y x (tri z P W)))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri z P W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 z)) (tie_refl x) (tie_refl (tri z P W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri z P W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B2 in
/-- `lap_xz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `lap_xy` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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
/-- `lap_yz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B1 tie_M_B2 in
/-- `one_lap` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_one_lap (W : Word) :
    R (tri (tri x z x) (tri x z x) W)
      (tri (tri x y x) (tri x y x) W) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri x z x) W)
    (tie_push tie_refl tie_cong (tie_N23_z x x x W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x W))
    (tie_trans tie_refl tie_meet (tie_cong (tie_M_B2 x) (tie_refl x) (tie_refl W))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_M_F1 (tri y x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B2 x)) (tie_refl x) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y x W))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri y x W)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_M_B1 x)) (tie_refl x) (tie_refl (tri y x W)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y x W)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri x y x) W)
    (tie_push tie_refl tie_cong (tie_N23_y x x x W))))))

include tie_refl tie_meet tie_M_F1 in
/-- `meet_turn_xz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_meet_turn_xz :
    R (tri x z x)
      (tri y x x) :=
  (tie_back tie_refl tie_meet (tie_M_F1 x))

include tie_refl tie_meet tie_M_F2 tie_M_B1 tie_M_B2 in
/-- `meet_turn_xz'` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_meet_turn_xz' :
    R (tri x z x)
      (tri z z y) :=
  (tie_trans tie_refl tie_meet (tie_M_F2 x)
    (tie_trans tie_refl tie_meet (tie_M_B1 z)
    (tie_M_B2 z)))

include tie_refl tie_meet tie_M_B1 tie_M_B2 in
/-- `meet_turn_xy` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_meet_turn_xy :
    R (tri x y x)
      (tri x z y) :=
  (tie_trans tie_refl tie_meet (tie_M_B1 x)
    (tie_M_B2 x))

include tie_refl tie_meet tie_M_B2 in
/-- `meet_turn_yz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_meet_turn_yz :
    R (tri y z y)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_M_B2 y))

include tie_refl tie_meet tie_M_F2 in
/-- `count3_zyy` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_count3_zyy :
    R (tri z y y)
      (tri x z y) :=
  (tie_back tie_refl tie_meet (tie_M_F2 y))

include tie_M_B2 in
/-- `count3_xxz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_count3_xxz :
    R (tri x x z)
      (tri x z y) :=
  (tie_M_B2 x)

include tie_M_F2 in
/-- `count3_xzz` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_count3_xzz :
    R (tri x z z)
      (tri z y z) :=
  (tie_M_F2 z)

include tie_M_B1 in
/-- `count3_yyx` of `braid/Tri3` (a tie of `TTie`), at M's law with its nesting at the frame's letters -/
theorem Tri3_count3_yyx :
    R (tri y y x)
      (tri y x z) :=
  (tie_M_B1 y)

include tie_refl tie_meet tie_M_F2 tie_M_B1 in
/-- `ABC_meet` of `braid/Tri3` (a tie of `TTie` at `(A, C, B)` in `braid/`), at M's law with its nesting at the frame's letters -/
theorem Tri3_ABC_meet :
    R (tri x z x)
      (tri z x z) :=
  (tie_trans tie_refl tie_meet (tie_M_F2 x)
    (tie_M_B1 z))

include tie_refl tie_meet tie_M_F2 in
/-- `ABC_tristar` of `braid/Tri3` (a tie of `TTie` at `(A, C, B)` in `braid/`), at M's law with its nesting at the frame's letters -/
theorem Tri3_ABC_tristar :
    R (tri z y x)
      (tri x z x) :=
  (tie_back tie_refl tie_meet (tie_M_F2 x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_M_F1 tie_M_B2 in
/-- `ABC_lap` of `braid/Tri3` (a tie of `TTie` at `(A, C, B)` in `braid/`), at M's law with its nesting at the frame's letters -/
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
/-- `wclose_comb_x` of `braid/Twelve3` (a tie of `ETie`), at M's law with its nesting at the frame's letters -/
theorem Twelve3_wclose_comb_x (w' : Word) :
    R (tri (tri (tri w' y z) x y) z x)
      (tri w' y (tri z x (tri y z x))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri w' y z) x z x)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w' y x (tri y z x)))

include tie_refl tie_meet tie_N12_z tie_N23_z in
/-- `wclose_comb_x'` of `braid/Twelve3` (a tie of `ETie`), at M's law with its nesting at the frame's letters -/
theorem Twelve3_wclose_comb_x' (w' : Word) :
    R (tri (tri (tri w' z z) z z) z z)
      (tri w' z (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w' z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z w' z z (tri z z z)))

include tie_refl tie_meet tie_N12_x tie_N12_y tie_N23_x tie_N23_y in
/-- `wclose_comb_y` of `braid/Twelve3` (a tie of `ETie`), at M's law with its nesting at the frame's letters -/
theorem Twelve3_wclose_comb_y (w' : Word) :
    R (tri (tri (tri w' x y) z x) y z)
      (tri w' x (tri y z (tri x y z))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri w' x y) z y z)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w' x z (tri x y z)))

include tie_refl tie_meet tie_N12_y tie_N23_y in
/-- `wclose_comb_y'` of `braid/Twelve3` (a tie of `ETie`), at M's law with its nesting at the frame's letters -/
theorem Twelve3_wclose_comb_y' (w' : Word) :
    R (tri (tri (tri w' y y) y y) y y)
      (tri w' y (tri y y (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri w' y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y w' y y (tri y y y)))

include tie_refl tie_meet tie_N12_x tie_N12_z tie_N23_x tie_N23_z in
/-- `wclose_comb_z` of `braid/Twelve3` (a tie of `ETie`), at M's law with its nesting at the frame's letters -/
theorem Twelve3_wclose_comb_z (w' : Word) :
    R (tri (tri (tri w' z x) y z) x y)
      (tri w' z (tri x y (tri z x y))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri w' z x) y x y)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w' z y (tri z x y)))

include tie_refl tie_meet tie_N12_x tie_N23_x in
/-- `wclose_comb_z'` of `braid/Twelve3` (a tie of `ETie`), at M's law with its nesting at the frame's letters -/
theorem Twelve3_wclose_comb_z' (w' : Word) :
    R (tri (tri (tri w' x x) x x) x x)
      (tri w' x (tri x x (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri w' x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x w' x x (tri x x x)))

end

end Tristar3.Braid
