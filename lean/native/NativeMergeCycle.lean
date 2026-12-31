module

prelude
public import Q6

/-!
# The merge's pull-back cycle: the kernel's ties behind the centre condition

The kernel's ties behind the centre condition of the merge's pull-back cycle.

The cycle: the merge `x -> xxz, y -> yyx, z -> zzy` pushes the law of M into the kernel's law (`NativeMerge`), and a
reading of the kernel's words back into M on a finite set of sheets pulls it back: each letter at each sheet carries a
word of M, its label, and a next sheet; each rule of the law, read from every sheet, ends at one sheet and its two
label products are ties of M, and each merged letter read from the base sheet returns there reading its own letter times a lap. These
theorems are the kernel's side of why the reading needs sheets that the centre turns:

| theorem | what |
|---|---|
| `cube_moves_<a>_<m>` | the cube of a letter carries a merged letter to a doubled act, `aaa m ~ m' aaa` (nine) |
| `merged_pair_<a><b>` | the merge of `xz`, `yx`, `zy` is two cubes, `xxz zzy ~ xxx zzz` and the like |
| `doubled_pair_<a><b><a>` | `xxz zzx ~ xxy zzz` and the like: a merged letter and a doubled act give a doubled act and a cube |
| `merge_lap` | the merge of M's lap, `(yyx xxz)^3`, is `x^18`, the cube of the centre `x^6` |

Read together, in a model: a reading whose sheets the merged letters keep still keeps them still under every doubled act
(the first nine, with the sheets a group's action) and then under every cube (the next six), so it reads the centre
`x^6` on each sheet as a word of M that commutes with every word of M and whose cube is M's lap (`merge_lap`). M's
central words are the powers of its lap, and none is a cube root of it; a cube root of the lap, such as `y x`, turns the loads.
So the reading turns its sheets by the centre, in 3-cycles. That argument is about readings and M's centre, and is not
a statement here; these are closed ties of the kernel's law, nothing more.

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

include tie_refl tie_meet tie_cong tie_F_yxxx in
/-- `xxx xxz ~ xxy xxx` in front of every word: the cube of `x` carries the merged `x` to a doubled act -/
theorem cube_moves_x_xxz (w : Word) :
    R (tri x x (tri x x (tri x z w)))
      (tri x x (tri y x (tri x x w))) :=
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx w)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x in
/-- `xxx yyx ~ zzx xxx` in front of every word: the cube of `x` carries the merged `y` to a doubled act -/
theorem cube_moves_x_yyx (w : Word) :
    R (tri x x (tri x y (tri y x w)))
      (tri z z (tri x x (tri x x w))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y x w)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x w)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) z)) (tie_refl x) (tie_refl w))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x w)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x w))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- `xxx zzy ~ yyz xxx` in front of every word: the cube of `x` carries the merged `z` to a doubled act -/
theorem cube_moves_x_zzy (w : Word) :
    R (tri x x (tri x z (tri z y w)))
      (tri y y (tri z x (tri x x w))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x y w)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x) y)) (tie_refl y) (tie_refl w))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x y w)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x y w)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx w)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y in
/-- `yyy xxz ~ zzx yyy` in front of every word: the cube of `y` carries the merged `x` to a doubled act -/
theorem cube_moves_y_xxz (w : Word) :
    R (tri y y (tri y x (tri x z w)))
      (tri z z (tri x y (tri y y w))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x z w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y z w)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x z w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y) z)) (tie_refl z) (tie_refl w))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y z w)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y z w)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy w)))))

include tie_refl tie_meet tie_cong tie_F_zyyy in
/-- `yyy yyx ~ yyz yyy` in front of every word: the cube of `y` carries the merged `y` to a doubled act -/
theorem cube_moves_y_yyx (w : Word) :
    R (tri y y (tri y y (tri y x w)))
      (tri y y (tri z y (tri y y w))) :=
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy w)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_y in
/-- `yyy zzy ~ xxy yyy` in front of every word: the cube of `y` carries the merged `z` to a doubled act -/
theorem cube_moves_y_zzy (w : Word) :
    R (tri y y (tri y z (tri z y w)))
      (tri x x (tri y y (tri y y w))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri z y w)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y y w)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z y w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_xyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y) x)) (tie_refl y) (tie_refl w))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y y w)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y y w))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbB_z in
/-- `zzz xxz ~ yyz zzz` in front of every word: the cube of `z` carries the merged `x` to a doubled act -/
theorem cube_moves_z_xxz (w : Word) :
    R (tri z z (tri z x (tri x z w)))
      (tri y y (tri z z (tri z z w))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri x z w)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z z w)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x z w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yzzz tie_pbB_z) y)) (tie_refl z) (tie_refl w))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z z w)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z z w))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- `zzz yyx ~ xxy zzz` in front of every word: the cube of `z` carries the merged `y` to a doubled act -/
theorem cube_moves_z_yyx (w : Word) :
    R (tri z z (tri z y (tri y x w)))
      (tri x x (tri y z (tri z z w))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri y x w)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x w)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x w))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) x)) (tie_refl x) (tie_refl w))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x w)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x w)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz w)))))

include tie_refl tie_meet tie_cong tie_F_xzzz in
/-- `zzz zzy ~ zzx zzz` in front of every word: the cube of `z` carries the merged `z` to a doubled act -/
theorem cube_moves_z_zzy (w : Word) :
    R (tri z z (tri z z (tri z y w)))
      (tri z z (tri x z (tri z z w))) :=
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz w)))

include tie_refl tie_meet tie_cong tie_F_xzzz in
/-- `xxz zzy ~ xxx zzz` in front of every word: the merge of `xz` is two cubes -/
theorem merged_pair_xz (w : Word) :
    R (tri x x (tri z z (tri z y w)))
      (tri x x (tri x z (tri z z w))) :=
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz w)))

include tie_refl tie_meet tie_cong tie_F_yxxx in
/-- `yyx xxz ~ yyy xxx` in front of every word: the merge of `yx` is two cubes; the same statement as `Q6Merge.merge_turn` -/
theorem merged_pair_yx (w : Word) :
    R (tri y y (tri x x (tri x z w)))
      (tri y y (tri y x (tri x x w))) :=
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx w)))

include tie_refl tie_meet tie_cong tie_F_zyyy in
/-- `zzy yyx ~ zzz yyy` in front of every word: the merge of `zy` is two cubes -/
theorem merged_pair_zy (w : Word) :
    R (tri z z (tri y y (tri y x w)))
      (tri z z (tri z y (tri y y w))) :=
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy w)))

include tie_refl tie_meet tie_cong tie_F_yzzz in
/-- `xxz zzx ~ xxy zzz` in front of every word: a merged letter and a doubled act give a doubled act and a cube -/
theorem doubled_pair_xzx (w : Word) :
    R (tri x x (tri z z (tri z x w)))
      (tri x x (tri y z (tri z z w))) :=
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz w)))

include tie_refl tie_meet tie_cong tie_F_zxxx in
/-- `yyx xxy ~ yyz xxx` in front of every word: a merged letter and a doubled act give a doubled act and a cube -/
theorem doubled_pair_yxy (w : Word) :
    R (tri y y (tri x x (tri x y w)))
      (tri y y (tri z x (tri x x w))) :=
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx w)))

include tie_refl tie_meet tie_cong tie_F_xyyy in
/-- `zzy yyz ~ zzx yyy` in front of every word: a merged letter and a doubled act give a doubled act and a cube -/
theorem doubled_pair_zyz (w : Word) :
    R (tri z z (tri y y (tri y z w)))
      (tri z z (tri x y (tri y y w))) :=
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy w)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the merge of M's lap, `(yyx xxz)^3`, is `x^18`, the cube of the centre `x^6`, in front of every word; the same tie as `Q6Merge.close_yx`, at four of the clauses in front where that one binds five -/
theorem merge_lap (w : Word) :
    R (tri y y (tri x x (tri x z (tri y y (tri x x (tri x z (tri y y (tri x x (tri x z w)))))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x w))))))))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y (tri x x (tri x z (tri y y (tri x x (tri x z w)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y (tri x x (tri x z w)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx w)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x y (tri y x (tri x x (tri y y (tri y x (tri x x w))))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x w)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) y)) (tie_refl y) (tie_refl (tri y x (tri x x (tri y y (tri y x (tri x x w)))))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z x) x y (tri y x (tri x x (tri y y (tri y x (tri x x w))))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x (tri x y (tri y x (tri x x (tri y y (tri y x (tri x x w)))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y x (tri x x (tri y y (tri y x (tri x x w)))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x (tri x x (tri y y (tri y x (tri x x w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x (tri x x (tri y y (tri y x (tri x x w))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) z)) (tie_refl x) (tie_refl (tri x x (tri y y (tri y x (tri x x w))))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x (tri x x (tri y y (tri y x (tri x x w)))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x (tri x x (tri y y (tri y x (tri x x w)))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y (tri y x (tri x x w)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y (tri y x (tri x x w))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) x)) (tie_refl y) (tie_refl (tri y x (tri x x w))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x y (tri y x (tri x x w)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x y (tri y x (tri x x w)))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x (tri x y (tri y x (tri x x w))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y x (tri x x w)))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x (tri x x (tri y x (tri x x w))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x (tri x x (tri y x (tri x x w)))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x) y)) (tie_refl x) (tie_refl (tri x x (tri y x (tri x x w)))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x (tri x x (tri y x (tri x x w))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x (tri x x (tri y x (tri x x w))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x (tri x x w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x (tri x x w)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) x)) (tie_refl x) (tie_refl (tri x x w)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x (tri x x w))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x (tri x x w)))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x (tri x x (tri x x w))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri z z (tri y y (tri y x (tri x x (tri x x (tri x x (tri x x w)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y z (tri y y (tri y x (tri x x (tri x x (tri x x (tri x x w)))))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z z (tri y y (tri y x (tri x x (tri x x (tri x x (tri x x w))))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_xyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y) x)) (tie_refl z) (tie_refl (tri y y (tri y x (tri x x (tri x x (tri x x (tri x x w))))))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y z (tri y y (tri y x (tri x x (tri x x (tri x x (tri x x w)))))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y z (tri y y (tri y x (tri x x (tri x x (tri x x (tri x x w)))))))))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri y y (tri y x (tri x x (tri x x (tri x x (tri x x w)))))))))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri (tri x y y) y y) y x (tri x x (tri x x (tri x x (tri x x w)))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y (tri y x (tri x x (tri x x (tri x x (tri x x w))))))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y (tri y x (tri x x (tri x x (tri x x (tri x x w))))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) x)) (tie_refl x) (tie_refl (tri x x (tri x x (tri x x (tri x x w))))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri (tri x x x) x x) x x (tri x x (tri x x (tri x x (tri x x w)))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x (tri x x (tri x x (tri x x (tri x x (tri x x w))))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x w))))))))))))))))))))

end

end Tristar3
