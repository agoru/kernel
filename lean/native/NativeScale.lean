module

prelude
public import NativeSteps

/-!
# The frame behind the lap: the scale maps at the odd counts, step by step

At an odd `m` the scale is `a -> a^m`. The kernel holds the frame `(x^5, y^5, z^5)` (`lv5F_*`, `lv5B_*`, `lv5S_*`,
`lv5SB_*`). Here is the step from `m` to `m + 6`, at any frame: a clause and a square of a frame `(X, Y, Z)` that the
lap passes hold at the frame `(x^6 X, y^6 Y, z^6 Z)`. From the letters it gives `m = 7`, written out below (`scale7_*`);
from `x^5` it gives `m = 11`, and so on, one application at each written count. The scale 3, the frame of the cubes, is
written by the schema of the article's proof, each letter passing the `m` cubes (`scale3_*`); that chain can be written
at any odd `m`. The closure over every odd `m` is not stated.

The law's pull-back along a doubled letter goes with them: along the doubled `x^3` it is the pull-back along
the doubled `x` three times (`scale3_pbF_x`, `scale3_pbB_x`; the kernel has `x^5` as `pbF5_*`, `pbB5_*`), and
the step from `m` to `m + 6` carries it (`lapstep_pbF`, `lapstep_pbB`, and `scale7_pbF_x`, `scale7_pbB_x` by one
application). The clauses behind and the squares at the letters are the kernel's theorems `tie_B_*`,
`tie_SF_*`, `tie_SB_*`.

| theorem | what |
|---|---|
| `lap_passes_<a><b>` | the lap `a^6` in front of the letter `b` is tied to the lap behind it |
| `scale3_F_yx`, `scale3_B_yx`, `scale3_SF_x_y`, `scale3_SB_x_y` | the clause and the square at the frame `(x^3, y^3, z^3)` |
| `lapstep_F`, `lapstep_B` | the clause of a frame at that frame behind the lap, in front of every word and behind it |
| `lapstep_SF`, `lapstep_SB` | the square of a frame at that frame behind the lap |
| `scale7_F_yx`, `scale7_B_yx`, `scale7_SF_x_y`, `scale7_SB_x_y` | the steps applied at the letters |
| `scale3_pbF_x`, `scale3_pbB_x`, `lapstep_pbF`, `lapstep_pbB`, `scale7_pbF_x`, `scale7_pbB_x` | the pull-back along a doubled word of the frame, in front and behind |

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

/-! ## The lap passes each letter, and the scale 3 -/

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

include tie_refl tie_meet tie_N12_x tie_N23_x in
/-- `x^6` in front of the letter `x` is tied to `x^6` behind it -/
theorem lap_passes_xx :
    R (tri x x (tri x x (tri x x x)))
      (tri (tri (tri x x x) x x) x x) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- `x^6` in front of the letter `y` is tied to `x^6` behind it -/
theorem lap_passes_xy :
    R (tri x x (tri x x (tri x x y)))
      (tri (tri (tri y x x) x x) x x) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x x))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- `x^6` in front of the letter `z` is tied to `x^6` behind it -/
theorem lap_passes_xz :
    R (tri x x (tri x x (tri x x z)))
      (tri (tri (tri z x x) x x) x x) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x) x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x))))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x x))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y in
/-- `y^6` in front of the letter `x` is tied to `y^6` behind it -/
theorem lap_passes_yx :
    R (tri y y (tri y y (tri y y x)))
      (tri (tri (tri x y y) y y) y y) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y) y))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y z y y))))
    (tie_back tie_refl tie_meet (tie_F_xyyy (tri y y y))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y y)))))

include tie_refl tie_meet tie_N12_y tie_N23_y in
/-- `y^6` in front of the letter `y` is tied to `y^6` behind it -/
theorem lap_passes_yy :
    R (tri y y (tri y y (tri y y y)))
      (tri (tri (tri y y y) y y) y y) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri y y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri y y y))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_y in
/-- `y^6` in front of the letter `z` is tied to `y^6` behind it -/
theorem lap_passes_yz :
    R (tri y y (tri y y (tri y y z)))
      (tri (tri (tri z y y) y y) y y) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_xyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y) y))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y x y y))))
    (tie_back tie_refl tie_meet (tie_F_zyyy (tri y y y))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- `z^6` in front of the letter `x` is tied to `z^6` behind it -/
theorem lap_passes_zx :
    R (tri z z (tri z z (tri z z x)))
      (tri (tri (tri x z z) z z) z z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yzzz tie_pbB_z) z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z y z z))))
    (tie_back tie_refl tie_meet (tie_F_xzzz (tri z z z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z z z)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- `z^6` in front of the letter `y` is tied to `z^6` behind it -/
theorem lap_passes_zy :
    R (tri z z (tri z z (tri z z y)))
      (tri (tri (tri y z z) z z) z z) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) z))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z z))))
    (tie_back tie_refl tie_meet (tie_F_yzzz (tri z z z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri z z z)))))

include tie_refl tie_meet tie_N12_z tie_N23_z in
/-- `z^6` in front of the letter `z` is tied to `z^6` behind it -/
theorem lap_passes_zz :
    R (tri z z (tri z z (tri z z z)))
      (tri (tri (tri z z z) z z) z z) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri z z z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the clause `y.xxx ~ xxx.z` at the frame `(x^3, y^3, z^3)`, in front of every word: each `y` passes the 3 cubes -/
theorem scale3_F_yx (w : Word) :
    R (tri (tri y y y) (tri x x x) (tri (tri x x x) (tri x x x) w))
      (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri z z z) w)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N23_x (tri y y y) x x (tri (tri x x x) (tri x x x) w)) (tie_N12_y y y x (tri x x (tri (tri x x x) (tri x x x)
    w)))) (tie_trans tie_refl tie_meet (tie_N23_y y y x (tri x x (tri (tri x x x) (tri x x x) w))) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_yxxx (tri (tri x x x) (tri x x x) w)) (tie_back tie_refl
    tie_meet (tie_N23_x x x z (tri (tri x x x) (tri x x x) w))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x z) (tri (tri x x x) (tri x x x) w))) (Nesting.at2
    tie_refl tie_cong (tie_F_yxxx z))) (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri (tri x x x) (tri x
    x x) w)) (Nesting.at3 tie_refl tie_cong (tie_N23_z x x z (tri (tri x x x) (tri x x x) w)))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yxxx (tri z z (tri (tri x x x) (tri x x
    x) w))) (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z (tri (tri x x x) (tri x x x) w))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x z (tri z z (tri (tri x x x) (tri x x x) w))))
    (tie_back tie_refl tie_meet (tie_N23_z (tri x x x) z z (tri (tri x x x) (tri x x x) w))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x x x (tri x x x) w)) (tie_back
    tie_refl tie_meet (tie_N23_x (tri x x x) (tri z z z) (tri x x (tri x x x)) w))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri z z z) x x (tri x x x))) (tie_trans tie_refl tie_meet
    (tie_N23_x (tri z z z) x x (tri x x x)) (tie_N12_z z z x (tri x x (tri x x x))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_z z z x (tri x x (tri x x x))) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_F_zxxx (tri x x x)) (tie_back tie_refl tie_meet (tie_N23_x x x y (tri x x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri x x x))) (Nesting.at2
    tie_refl tie_cong (tie_F_zxxx y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri
    x y y) (tri x x x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_y x x y (tri x x x)))
    (tie_F_zxxx (tri y y (tri x x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x y (tri y y (tri x x x)))) (tie_back tie_refl tie_meet (tie_N12_x x x y (tri y y (tri x x
    x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_N23_y (tri x x x) y y (tri x x x))))))) (tie_trans tie_refl tie_meet (tie_N23_y (tri x x x) (tri x x x) (tri
    y y (tri x x x)) w) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y (tri x x x) w)) (tie_trans tie_refl
    tie_meet (tie_N12_y y y (tri x x x) w) (tie_N23_y y y (tri x x x) w))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x x w) (tie_trans tie_refl tie_meet (tie_F_yxxx w)
    (tie_back tie_refl tie_meet (tie_N23_x x x z w))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y (tri x x z) w)) (Nesting.at2 tie_refl tie_cong (tie_F_yxxx z))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) w) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_N23_z x x z w)) (tie_F_yxxx (tri z z w)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x x z (tri z z w))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x z (tri z z
    w))) (tie_back tie_refl tie_meet (tie_N23_z (tri x x x) z z w))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the same clause at that frame, behind every word -/
theorem scale3_B_yx (w : Word) :
    R (tri (tri w (tri y y y) (tri x x x)) (tri x x x) (tri x x x))
      (tri (tri w (tri x x x) (tri x x x)) (tri x x x) (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y w y y (tri x x x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x (tri w y y) y x x)) (tie_back tie_refl tie_meet (tie_N12_x (tri w y y) y x x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_z tie_F_yxxx tie_pbB_x (tri w y y)) (Nesting.at1 tie_refl tie_cong (tie_N12_y w y x x))) (tie_trans
    tie_refl tie_meet (tie_N12_x w (tri y y x) x z) (Nesting.at2 tie_refl tie_cong (tie_B_yxxx tie_refl tie_meet
    tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x w (tri y x x) z z)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x w y x x)) (tie_B_yxxx tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x w))) (tie_N12_z (tri w x x) x z z))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z (tri w x x) x z z) (tie_N12_x w x x (tri z z z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z w (tri x x x) z z)) (tie_back tie_refl
    tie_meet (tie_N12_z w (tri x x x) z z))))))) (tie_N12_z (tri w (tri x x x) z) z (tri x x x) (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_N12_z w (tri x x x) (tri z z (tri x x x)) (tri x x x)) (tie_trans tie_refl
    tie_meet (tie_N23_z w (tri x x x) (tri z z (tri x x x)) (tri x x x)) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z
    z z (tri x x x) (tri x x x))) (tie_trans tie_refl tie_meet (tie_N23_x (tri z z z) x x (tri x x x)) (tie_N12_z z z
    x (tri x x (tri x x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z x (tri x x
    (tri x x x))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_zxxx (tri x x x)) (tie_back
    tie_refl tie_meet (tie_N23_x x x y (tri x x x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x z z (tri x x y) (tri x x x))) (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri x x x)) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_N23_y x x y (tri x x x))) (tie_F_zxxx (tri y y (tri x x x))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y (tri x x
    x)))) (tie_back tie_refl tie_meet (tie_N12_x x x y (tri y y (tri x x x))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y (tri x x x) y y (tri x x x))) (tie_N12_x x x (tri y y y) (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x w (tri x x x)
    (tri x x (tri y y y)) (tri x x x))) (tie_back tie_refl tie_meet (tie_N12_x w (tri x x x) (tri x x (tri y y y))
    (tri x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri w (tri x x x) x) x (tri y
    y y) (tri x x x))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_x w (tri x x x) x x) (tie_N23_x w (tri x x x) x x))) (tie_back tie_refl tie_meet (tie_N12_y (tri w (tri x
    x x) (tri x x x)) y y (tri x x x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri (tri w (tri x x x) (tri x x x)) y y) y x x))
    (tie_back tie_refl tie_meet (tie_N12_x (tri (tri w (tri x x x) (tri x x x)) y y) y x x))) (tie_trans tie_refl
    tie_meet (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x (tri (tri w (tri x x x)
    (tri x x x)) y y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_y (tri w (tri x x x) (tri
    x x x)) y x x)) (tie_N12_x (tri w (tri x x x) (tri x x x)) (tri y y x) x z)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_z tie_F_yxxx tie_pbB_x y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri w (tri
    x x x) (tri x x x)) (tri y x x) z z)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x (tri w (tri x x x) (tri x x x)) y x x)) (tie_B_yxxx tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x (tri w (tri x x x) (tri x x x))))))) (tie_trans tie_refl tie_meet
    (tie_N12_z (tri (tri w (tri x x x) (tri x x x)) x x) x z z) (tie_trans tie_refl tie_meet (tie_N23_z (tri (tri w
    (tri x x x) (tri x x x)) x x) x z z) (tie_N12_x (tri w (tri x x x) (tri x x x)) x x (tri z z z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- the square `x^6 ~ y^6` at the frame `(x^3, y^3, z^3)`, in front of every word: 3 squares -/
theorem scale3_SF_x_y (w : Word) :
    R (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) w)))
      (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri y y y) w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x (tri x x x) x x
    (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) w))) (tie_N12_x x x x (tri x x (tri (tri x x x) (tri x x
    x) (tri (tri x x x) (tri x x x) w))))) (tie_trans tie_refl tie_meet (tie_N23_x x x x (tri x x (tri (tri x x x)
    (tri x x x) (tri (tri x x x) (tri x x x) w)))) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x)
    w))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y (tri
    y y (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) w))))) (tie_back tie_refl tie_meet (tie_N12_y y y y
    (tri y y (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) w)))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y (tri y y y) y y (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri x x x) w))))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N23_x (tri x x x) x x (tri (tri x x x) (tri x x x) w)) (tie_N12_x x x x (tri x x (tri (tri x x x)
    (tri x x x) w)))) (tie_trans tie_refl tie_meet (tie_N23_x x x x (tri x x (tri (tri x x x) (tri x x x) w)))
    (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z
    (tri (tri x x x) (tri x x x) w)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y y y y (tri y y (tri (tri x x x) (tri x x x) w)))) (tie_back tie_refl tie_meet (tie_N12_y y y y
    (tri y y (tri (tri x x x) (tri x x x) w))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y
    (tri y y y) y y (tri (tri x x x) (tri x x x) w))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x x x (tri x x x) w) (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x)
    w) (Nesting.at3 tie_refl tie_cong (tie_N23_x x x x w)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z w)
    (tie_back tie_refl tie_meet (tie_N23_y y y y (tri y y w)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y y y y (tri y y w))) (tie_back tie_refl tie_meet (tie_N23_y (tri y y y) y y w)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- the same square at that frame, behind every word -/
theorem scale3_SB_x_y (w : Word) :
    R (tri (tri (tri w (tri x x x) (tri x x x)) (tri x x x) (tri x x x)) (tri x x x) (tri x x x))
      (tri (tri (tri w (tri y y y) (tri y y y)) (tri y y y) (tri y y y)) (tri y y y) (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x (tri (tri w (tri x x x) (tri x x x)) (tri x x x) (tri x x x)) x x (tri x x x))) (tie_back tie_refl
    tie_meet (tie_N23_x (tri (tri (tri w (tri x x x) (tri x x x)) (tri x x x) (tri x x x)) x x) x x x))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri (tri (tri w (tri x x x) (tri x x x)) (tri x x x)
    (tri x x x)) x x) x x x)) (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z (tri (tri w (tri x x x) (tri x x x)) (tri x x x) (tri x x
    x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri (tri (tri w (tri x x x) (tri x x
    x)) (tri x x x) (tri x x x)) y y) y y y) (tie_N23_y (tri (tri (tri w (tri x x x) (tri x x x)) (tri x x x) (tri x x
    x)) y y) y y y)) (tie_trans tie_refl tie_meet (tie_N12_y (tri (tri w (tri x x x) (tri x x x)) (tri x x x) (tri x x
    x)) y y (tri y y y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri w (tri x x x) (tri x x x)) x x (tri x x
    x))) (tie_back tie_refl tie_meet (tie_N23_x (tri (tri w (tri x x x) (tri x x x)) x x) x x x))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri (tri w (tri x x x) (tri x x x)) x x) x x x)) (tie_SB_x_y
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z (tri w (tri x x x) (tri x x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y
    (tri (tri w (tri x x x) (tri x x x)) y y) y y y) (tie_N23_y (tri (tri w (tri x x x) (tri x x x)) y y) y y y))
    (tie_trans tie_refl tie_meet (tie_N12_y (tri w (tri x x x) (tri x x x)) y y (tri y y y)) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x w x x
    (tri x x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri w x x) x x x)) (tie_back
    tie_refl tie_meet (tie_N12_x (tri w x x) x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z w) (tie_N12_y (tri w y y) y y y)) (tie_trans tie_refl tie_meet (tie_N23_y (tri w y y) y y y)
    (tie_N12_y w y y (tri y y y)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x in
/-- the pull-back along the doubled `x^3` in front: the pull-back along the doubled `x`, 3 times -/
theorem scale3_pbF_x {u v : Word} (h : R (tri (tri x x x) (tri x x x) u) (tri (tri x x x) (tri x x x) v)) :
    R u v :=
  (tie_pbF_x (u := u) (v := v) (tie_pbF_x (u := (tri x x u)) (v := (tri x x v)) (tie_pbF_x (u := (tri x x (tri x x u))) (v := (tri x x (tri x x v))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) u)
    (tie_push tie_refl tie_cong (tie_N23_x x x x u))))
    (tie_trans tie_refl tie_meet h
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) v)
    (tie_push tie_refl tie_cong (tie_N23_x x x x v))))))))

include tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x in
/-- the pull-back along the doubled `x^3` behind -/
theorem scale3_pbB_x {u v : Word} (h : R (tri u (tri x x x) (tri x x x)) (tri v (tri x x x) (tri x x x))) :
    R u v :=
  (tie_pbB_x (u := u) (v := v) (tie_pbB_x (u := (tri u x x)) (v := (tri v x x)) (tie_pbB_x (u := (tri (tri u x x) x x)) (v := (tri (tri v x x) x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x u x x (tri x x x))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri u x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x u x x (tri x x x))))))
    (tie_trans tie_refl tie_meet h
    (tie_trans tie_refl tie_meet (tie_N23_x v x x (tri x x x))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri v x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x v x x (tri x x x))))))))))

end

/-! ## A law carried at a frame is carried at that frame behind the lap

`X`, `Y`, `Z` are any three words that the lap `x^6` passes (`pass_*`: the lap in front of the word tied to the lap
behind it), at which a cube clause and the square hold, in front of every word and behind it. Then the clause and
the square hold at the frame `(x^6 X, y^6 Y, z^6 Z)`. The six clauses are this one at the six orders of the frame,
and the three squares this one at its pairs.

Each proof takes the six letters of every lap to the front (behind, for a rule read behind every word), past one load at a
time by its `pass_*`, reads the rule of the frame at `X`, `Y`, `Z`, and takes the laps back into the loads.

The pull-back is carried too: with the pull-back along the doubled `x` and along the doubled `X`, in front and
behind, the pull-back holds along the doubled `x^6 X` (`lapstep_pbF`, `lapstep_pbB`). -/

section lapstep
variable {x y z X Y Z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (n12_x : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 x) k3 k4) (tri k1 (tri k2 x k3) k4))
  (n12_y : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 y) k3 k4) (tri k1 (tri k2 y k3) k4))
  (n12_z : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 z) k3 k4) (tri k1 (tri k2 z k3) k4))
  (n12_X : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 X) k3 k4) (tri k1 (tri k2 X k3) k4))
  (n12_Y : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 Y) k3 k4) (tri k1 (tri k2 Y k3) k4))
  (n12_Z : ∀ (k1 k2 k3 k4 : Word), R (tri (tri k1 k2 Z) k3 k4) (tri k1 (tri k2 Z k3) k4))
  (n23_x : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 x k3) k4) (tri k1 k2 (tri x k3 k4)))
  (n23_y : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 y k3) k4) (tri k1 k2 (tri y k3 k4)))
  (n23_z : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 z k3) k4) (tri k1 k2 (tri z k3 k4)))
  (n23_X : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 X k3) k4) (tri k1 k2 (tri X k3 k4)))
  (n23_Y : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 Y k3) k4) (tri k1 k2 (tri Y k3 k4)))
  (n23_Z : ∀ (k1 k2 k3 k4 : Word), R (tri k1 (tri k2 Z k3) k4) (tri k1 k2 (tri Z k3 k4)))
  (sqF_x_y : ∀ (w : Word), R (tri x x (tri x x (tri x x w))) (tri y y (tri y y (tri y y w))))
  (sqF_y_z : ∀ (w : Word), R (tri y y (tri y y (tri y y w))) (tri z z (tri z z (tri z z w))))
  (sqB_x_y : ∀ (w : Word), R (tri (tri (tri w x x) x x) x x) (tri (tri (tri w y y) y y) y y))
  (sqB_y_z : ∀ (w : Word), R (tri (tri (tri w y y) y y) y y) (tri (tri (tri w z z) z z) z z))
  (pass_X : R (tri x x (tri x x (tri x x X))) (tri (tri (tri X x x) x x) x x))
  (pass_Y : R (tri x x (tri x x (tri x x Y))) (tri (tri (tri Y x x) x x) x x))
  (pass_Z : R (tri x x (tri x x (tri x x Z))) (tri (tri (tri Z x x) x x) x x))
  (cl_F : ∀ (w : Word), R (tri Y X (tri X X w)) (tri X X (tri X Z w)))
  (cl_B : ∀ (w : Word), R (tri (tri w Y X) X X) (tri (tri w X X) X Z))
  (sqfr_F : ∀ (w : Word), R (tri X X (tri X X (tri X X w))) (tri Y Y (tri Y Y (tri Y Y w))))
  (sqfr_B : ∀ (w : Word), R (tri (tri (tri w X X) X X) X X) (tri (tri (tri w Y Y) Y Y) Y Y))
  (pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
  (pbfr_F : ∀ {u v : Word}, R (tri X X u) (tri X X v) → R u v)
  (pbfr_B : ∀ {u v : Word}, R (tri u X X) (tri v X X) → R u v)

include tie_refl tie_meet tie_cong n12_x n12_z n12_X n12_Y n23_x n23_X n23_Y sqF_x_y sqB_x_y sqB_y_z pass_X pass_Y cl_F in
/-- the clause `Y X X X ~ X X X Z` of the frame `(X, Y, Z)`, in front of every word, holds at the frame `(x^6 X, y^6 Y, z^6 Z)` -/
theorem lapstep_F (w : Word) :
    R (tri (tri y y (tri y y (tri y y Y))) (tri x x (tri x x (tri x x X))) (tri (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X))) w))
      (tri (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X))) (tri (tri x x (tri x x (tri x x X))) (tri z z (tri z z (tri z z Z))) w)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (sqF_x_y Y))) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X)))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x x x (tri x x x) X)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X)))))) (tie_trans tie_refl tie_meet
    (n12_X x (tri x x (tri x x x)) (tri (tri (tri x x x) x x) x X) w) (tie_trans tie_refl tie_meet (n23_X x (tri x x
    (tri x x x)) (tri (tri (tri x x x) x x) x X) w) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x X (tri (tri x x x) x x) X w)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (n12_x X x x x)))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X)))) (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X)))) (tie_trans tie_refl tie_meet (n12_X x (tri x x (tri x x
    x)) X w) (n23_X x (tri x x (tri x x x)) X w))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y)))) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x x x (tri x x x) X)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X))))))
    (tie_trans tie_refl tie_meet (n12_Y x (tri x x (tri x x x)) (tri (tri (tri x x x) x x) x X) (tri x (tri x x (tri x
    x x)) (tri x (tri x x (tri x x x)) (tri X X w)))) (tie_trans tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) (tri
    (tri (tri x x x) x x) x X) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X w)))) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri (tri x x x) x x) X (tri x
    (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X w))))) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (n12_x Y x x x))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    pass_Y))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x
    x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y)))) (n12_Y x (tri x x (tri x x x)) X (tri x (tri x x
    (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X w))))) (tie_trans tie_refl tie_meet (n23_Y x (tri x x (tri x x
    x)) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X w)))) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x Y X (tri x x (tri x x x)) (tri x (tri x x (tri x x
    x)) (tri X X w)))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x X
    x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X x (tri x x x) x)) (tie_back
    tie_refl tie_meet (n12_x (tri X x x) x x x))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X)))) (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x x x (tri x x x) X)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri (tri x x x) x x) X (tri x (tri x x (tri x x
    x)) (tri X X w)))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x
    Y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet pass_Y)))) (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x Y)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y)))) (n12_Y x (tri x x (tri x x x)) X (tri x (tri x x (tri x x
    x)) (tri X X w)))) (tie_trans tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri
    X X w))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x Y X (tri x
    x (tri x x x)) (tri X X w))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet
    (n23_x X x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X x (tri x x x) x))
    (tie_back tie_refl tie_meet (n12_x (tri X x x) x x x)))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet pass_X))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x x x (tri x x x) X)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri (tri x x x) x x) X (tri X X w)))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri x x x) x x))
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x x x)))))))))) (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet pass_Y)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl
    tie_meet (n23_x x x (tri x x x) Y)))) (tie_trans tie_refl tie_meet (n12_Y x (tri x x (tri x x x)) X (tri X X w))
    (n23_Y x (tri x x (tri x x x)) X (tri X X w)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (cl_F w)) (tie_back tie_refl tie_meet (n23_X x (tri x x (tri x x x)) X (tri X Z
    w)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_X x (tri x x (tri x x x)) X (tri X Z w)))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl
    tie_cong (n23_x x x x X)))))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong pass_X))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x
    x) x x))) (tie_trans tie_refl tie_meet (n12_x X (tri (tri x x x) x x) X (tri X Z w)) (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x X) (n23_x (tri x x x) x
    x X)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x X)) (n23_x x x x (tri x x X)))))))))) (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong
    pass_X)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (n12_x (tri X x x) x x x) (n23_x (tri X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x
    x)) (n23_x X x x (tri x x x))))) (n23_x X X (tri x x (tri x x x)) (tri X Z w)))) (tie_back tie_refl tie_meet
    (n23_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri X Z w))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri X Z w))))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl
    tie_cong (n23_x x x x X)))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1
    tie_refl tie_cong pass_X)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_trans tie_refl tie_meet (n12_x X (tri (tri x x
    x) x x) X (tri x (tri x x (tri x x x)) (tri X Z w))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x X) (n23_x (tri x x x) x x X)) (tie_trans tie_refl tie_meet
    (n12_x x x x (tri x x X)) (n23_x x x x (tri x x X))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong pass_X))) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri X x
    x) x x x) (n23_x (tri X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x x)) (n23_x X x x (tri x x
    x))))) (n23_x X X (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X Z w))))) (tie_back tie_refl tie_meet
    (n23_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X Z w))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x
    x)) (tri x (tri x x (tri x x x)) (tri X Z w))))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X))))))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong pass_X)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (n12_x X
    (tri (tri x x x) x x) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X Z w))))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n23_X x (tri x x (tri x x x)) (tri (tri (tri x x x) x x) x X) (tri
    x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X Z w))))) (tie_back tie_refl tie_meet (n12_X x (tri x x
    (tri x x x)) (tri (tri (tri x x x) x x) x X) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X Z
    w))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X)))) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x X) (n23_x (tri
    x x x) x x X)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x X)) (n23_x x x x (tri x x X)))))) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n23_X x (tri x x (tri x x x)) Z w)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (n12_X x (tri x x (tri x x x)) Z w)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x
    x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X)))))))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong pass_X))) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (n12_x X (tri (tri x x x) x x) Z w)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_X x (tri x x (tri x x x)) (tri (tri (tri x x x) x x)
    x Z) w)) (tie_back tie_refl tie_meet (n12_X x (tri x x (tri x x x)) (tri (tri (tri x x x) x x) x Z) w))))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) X)
    (Nesting.at3 tie_refl tie_cong (n23_x x x x X)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x Z) (n23_x (tri x x x) x x Z))
    (tie_trans tie_refl tie_meet (n12_x x x x (tri x x Z)) (n23_x x x x (tri x x Z))))) (tie_back tie_refl tie_meet
    (n12_x (tri x x (tri x x (tri x x X))) x (tri x x (tri x x Z)) w))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x (tri (tri x x (tri x x (tri x x X))) x x) x (tri x x Z) w))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x (tri (tri (tri x x (tri x x (tri x x X))) x x) x
    x) x Z w)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (sqB_x_y (tri x x (tri x x (tri x x X))))
    (sqB_y_z (tri x x (tri x x (tri x x X)))))))) (tie_trans tie_refl tie_meet (n12_z (tri (tri (tri x x (tri x x (tri
    x x X))) z z) z z) z Z w) (tie_trans tie_refl tie_meet (n12_z (tri (tri x x (tri x x (tri x x X))) z z) z (tri z z
    Z) w) (n12_z (tri x x (tri x x (tri x x X))) z (tri z z (tri z z Z)) w))))))))))))

include tie_refl tie_meet tie_cong n12_x n12_X n12_Z n23_x n23_X n23_Z sqF_x_y sqF_y_z pass_X pass_Y pass_Z cl_B in
/-- the same clause behind every word -/
theorem lapstep_B (w : Word) :
    R (tri (tri w (tri y y (tri y y (tri y y Y))) (tri x x (tri x x (tri x x X)))) (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X))))
      (tri (tri w (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X)))) (tri x x (tri x x (tri x x X))) (tri z z (tri z z (tri z z Z)))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (sqF_x_y Y)) pass_Y)) (Nesting.at3 tie_refl
    tie_cong pass_X))) (Nesting.at2 tie_refl tie_cong pass_X)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong pass_X) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (n12_x (tri Y x x) x x x) (n23_x (tri Y x x) x x x)) (tie_trans tie_refl tie_meet (n12_x Y x x (tri x x
    x)) (n23_x Y x x (tri x x x))))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n23_X w (tri Y x (tri x x (tri x x x))) (tri (tri x x x) x x) x)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (n12_X w (tri Y x (tri x x (tri x x x))) (tri (tri x x x) x x) x)) (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (n23_x w Y (tri x x (tri x x x)) X) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X)))))))))) (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong pass_X)))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_X w Y
    (tri (tri x x x) x x) x)) (tie_back tie_refl tie_meet (n12_X w Y (tri (tri x x x) x x) x)))))) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri X x x) x x x) (n23_x (tri
    X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x x)) (n23_x X x x (tri x x x)))))) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_X (tri
    (tri (tri w Y X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri X x (tri x x (tri x x x))) (tri (tri x x
    x) x x) x)) (tie_back tie_refl tie_meet (n12_X (tri (tri (tri w Y X) (tri (tri x x x) x x) x) (tri (tri x x x) x
    x) x) (tri X x (tri x x (tri x x x))) (tri (tri x x x) x x) x)))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x
    (tri (tri (tri w Y X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri x x (tri x x x)) X) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x
    x X)))))) (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong pass_X))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x)))
    (tie_back tie_refl tie_meet (n23_X (tri (tri (tri w Y X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri
    (tri x x x) x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_X (tri (tri (tri w Y X) (tri
    (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (n12_x (tri (tri w Y X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) X X) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x X) (n23_x (tri
    x x x) x x X)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x X)) (n23_x x x x (tri x x X)))))))))) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong
    pass_X))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri X x x) x x x) (n23_x (tri
    X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x x)) (n23_x X x x (tri x x x))))) (tie_trans
    tie_refl tie_meet (n23_x (tri (tri w Y X) (tri (tri x x x) x x) x) X (tri x x (tri x x x)) X) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x
    x X))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong pass_X))) (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x)))
    (tie_back tie_refl tie_meet (n23_X (tri (tri w Y X) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_X (tri (tri w Y X) (tri (tri x x x) x x) x) X (tri
    (tri x x x) x x) x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n12_x (tri w Y X) (tri (tri x x
    x) x x) X X) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri
    x x x) x x X) (n23_x (tri x x x) x x X)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x X)) (n23_x x x x (tri
    x x X)))))))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong pass_X)))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri X x x) x x x)
    (n23_x (tri X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x x)) (n23_x X x x (tri x x x)))))
    (tie_trans tie_refl tie_meet (n23_x (tri w Y X) X (tri x x (tri x x x)) X) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X)))))))))
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong pass_X))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (n23_X (tri w Y X) X (tri (tri x x x) x x) x)) (tie_back tie_refl tie_meet
    (n12_X (tri w Y X) X (tri (tri x x x) x x) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (cl_B w)) (n12_Z (tri w X X) X (tri (tri x x x) x x) x)) (tie_trans tie_refl
    tie_meet (n23_Z (tri w X X) X (tri (tri x x x) x x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x Z (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (n12_x Z x x x))))))))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet pass_Z)))))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (n23_x x x x Z))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Z)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (n23_x (tri w X X) X (tri x x (tri x x x)) Z)) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x X x (tri x x x) x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x X x (tri x x x) x)) (tie_back tie_refl tie_meet (n12_x (tri X x x) x x
    x)))))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X))))) (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x x x (tri x x x) X)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X))))) (tie_back tie_refl tie_meet
    (n12_x (tri w X X) (tri (tri x x x) x x) X Z)))) (n12_Z (tri (tri w X X) (tri (tri x x x) x x) x) X (tri (tri x x
    x) x x) x)) (tie_trans tie_refl tie_meet (n23_Z (tri (tri w X X) (tri (tri x x x) x x) x) X (tri (tri x x x) x x)
    x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Z (tri x x x) x
    x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Z x x x)))))))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet pass_Z)))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x Z))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x)
    Z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x (tri (tri w X X) (tri (tri x x x) x x) x) X
    (tri x x (tri x x x)) Z)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x X
    x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X x (tri x x x) x)) (tie_back
    tie_refl tie_meet (n12_x (tri X x x) x x x)))))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X)))) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x x x (tri x x x) X)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X))))) (tie_back tie_refl tie_meet
    (n12_x (tri (tri w X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) X Z)))) (n12_Z (tri (tri (tri w X X) (tri
    (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x)) (tie_trans tie_refl tie_meet (n23_Z (tri
    (tri (tri w X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Z (tri x x x) x x)) (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Z x x x)))))))) (Nesting.at1 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet pass_Z))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x
    x x Z))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Z)))) (tie_back tie_refl tie_meet (n23_x (tri (tri
    (tri w X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri x x (tri x x x)) Z)))) (n12_Z (tri (tri (tri
    w X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri X x (tri x x (tri x x x))) (tri (tri x x x) x x) x))
    (tie_trans tie_refl tie_meet (n23_Z (tri (tri (tri w X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri X
    x (tri x x (tri x x x))) (tri (tri x x x) x x) x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x X x (tri x x x) x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x X x (tri x x x) x)) (tie_back tie_refl tie_meet (n12_x (tri X x x) x x x)))))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Z (tri x x x) x x))
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Z x x x)))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (n12_X w X (tri (tri x x x) x x) x) (tie_trans tie_refl tie_meet (n23_X w X (tri (tri x x x) x x) x)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri x x x) x x))
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x X x x x))))))))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet pass_X)))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet
    (n23_x x x (tri x x x) X)))) (tie_back tie_refl tie_meet (n23_x w X (tri x x (tri x x x)) X)))) (n12_X w (tri X x
    (tri x x (tri x x x))) (tri (tri x x x) x x) x)) (tie_trans tie_refl tie_meet (n23_X w (tri X x (tri x x (tri x x
    x))) (tri (tri x x x) x x) x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x)))
    (tie_back tie_refl tie_meet (n23_x X x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x X x (tri x x x) x)) (tie_back tie_refl tie_meet (n12_x (tri X x x) x x x))))) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri x x x) x x)) (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (n12_x X x x x))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet pass_Z) (tie_trans tie_refl tie_meet (sqF_x_y Z)
    (sqF_y_z Z)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet pass_X)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X))))))))))

include tie_refl tie_meet tie_cong n12_x n12_X n12_Y n23_x n23_X n23_Y sqF_x_y pass_X pass_Y sqfr_F in
/-- the square `X^6 ~ Y^6` of the frame, in front of every word, holds at the frame behind the lap -/
theorem lapstep_SF (w : Word) :
    R (tri (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X))) (tri (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X))) (tri (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X))) w)))
      (tri (tri y y (tri y y (tri y y Y))) (tri y y (tri y y (tri y y Y))) (tri (tri y y (tri y y (tri y y Y))) (tri y y (tri y y (tri y y Y))) (tri (tri y y (tri y y (tri y y Y))) (tri y y (tri y y (tri y y Y))) w))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl
    tie_meet (n23_x x x (tri x x x) X)))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl
    tie_meet (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x
    x) X)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X)))))) (tie_trans tie_refl tie_meet (n12_X x (tri x x
    (tri x x x)) (tri (tri (tri x x x) x x) x X) w) (tie_trans tie_refl tie_meet (n23_X x (tri x x (tri x x x)) (tri
    (tri (tri x x x) x x) x X) w) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (n12_x X (tri (tri x x x) x x) X w)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x X (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (n12_x X x x x)))))))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X)))))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl
    tie_meet (n23_x x x (tri x x x) X)))) (tie_trans tie_refl tie_meet (n12_X x (tri x x (tri x x x)) X w) (n23_X x
    (tri x x (tri x x x)) X w))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet
    (n23_x x x (tri x x x) X)))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet
    (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x x) X))
    (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X))))))) (tie_trans tie_refl tie_meet (n12_X x (tri x x (tri x
    x x)) (tri (tri (tri x x x) x x) x X) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X w))))
    (tie_trans tie_refl tie_meet (n23_X x (tri x x (tri x x x)) (tri (tri (tri x x x) x x) x X) (tri x (tri x x (tri x
    x x)) (tri x (tri x x (tri x x x)) (tri X X w)))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x X (tri (tri x x x) x x) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x
    x)) (tri X X w))))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x
    X (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x X x x x)))))))))))
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet pass_X)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X)))) (n12_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x
    x)) (tri x (tri x x (tri x x x)) (tri X X w))))) (tie_trans tie_refl tie_meet (n23_X x (tri x x (tri x x x)) X
    (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X w)))) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x X X (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X
    X w)))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x X x (tri x x x)
    x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X x (tri x x x) x)) (tie_back tie_refl
    tie_meet (n12_x (tri X x x) x x x))))))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X)))))) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet
    (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x x) X))
    (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x X (tri (tri x x x) x x) X (tri x (tri x x (tri x x x)) (tri X X w)))) (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (n12_x X x x x)))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet pass_X))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet
    (n23_x x x (tri x x x) X)))) (n12_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri X X w))))
    (tie_trans tie_refl tie_meet (n23_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri X X w)))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x X X (tri x x (tri x
    x x)) (tri X X w))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x X
    x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X x (tri x x x) x)) (tie_back
    tie_refl tie_meet (n12_x (tri X x x) x x x)))))))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    pass_X)))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x x x (tri x x x) X)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x X (tri (tri x x x) x x) X (tri X X w))) (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (n12_x X x x x)))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet pass_X)))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X)))) (tie_trans tie_refl tie_meet (n12_X x (tri x x (tri x x
    x)) X (tri X X w)) (n23_X x (tri x x (tri x x x)) X (tri X X w)))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X))))
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x x) X)) (tie_back tie_refl tie_meet
    (n12_x (tri x x x) x x X)))))) (tie_trans tie_refl tie_meet (n12_X x (tri x x (tri x x x)) (tri (tri (tri x x x) x
    x) x X) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x
    (tri x x x)) (tri X X (tri X X w))))))) (tie_trans tie_refl tie_meet (n23_X x (tri x x (tri x x x)) (tri (tri (tri
    x x x) x x) x X) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x
    (tri x x (tri x x x)) (tri X X (tri X X w))))))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x X (tri (tri x x x) x x) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x
    x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X (tri X X w)))))))) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri x x x) x x)) (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (n12_x X x x x)))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet pass_X))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x)
    X)))) (n12_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x
    (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X (tri X X w)))))))) (tie_trans tie_refl tie_meet (n23_X x (tri x
    x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x
    (tri x x (tri x x x)) (tri X X (tri X X w))))))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n23_x X X (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x
    x)) (tri x (tri x x (tri x x x)) (tri X X (tri X X w))))))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x)))
    (tie_back tie_refl tie_meet (n23_x X x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x X x (tri x x x) x)) (tie_back tie_refl tie_meet (n12_x (tri X x x) x x x))))))))))) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet pass_X)))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x)
    X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x x) X)) (tie_back tie_refl
    tie_meet (n12_x (tri x x x) x x X))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri (tri
    x x x) x x) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X (tri
    X X w))))))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri
    x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x X x x x))))))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X)))) (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X)))) (n12_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x
    x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X (tri X X w))))))) (tie_trans tie_refl
    tie_meet (n23_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x
    x (tri x x x)) (tri X X (tri X X w)))))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (n23_x X X (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri
    X X (tri X X w)))))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x X
    x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X x (tri x x x) x)) (tie_back
    tie_refl tie_meet (n12_x (tri X x x) x x x)))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet pass_X))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x x x (tri x x x) X)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x X (tri (tri x x x) x x) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x
    x)) (tri X X (tri X X w)))))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (n12_x X (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x X x x
    x)))))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X)))) (n12_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x
    x)) (tri x (tri x x (tri x x x)) (tri X X (tri X X w)))))) (tie_trans tie_refl tie_meet (n23_X x (tri x x (tri x x
    x)) X (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri X X (tri X X w))))) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x X X (tri x x (tri x x x)) (tri x (tri x x
    (tri x x x)) (tri X X (tri X X w))))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl
    tie_meet (n23_x X x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X x (tri x x
    x) x)) (tie_back tie_refl tie_meet (n12_x (tri X x x) x x x)))))))))))) (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet pass_X))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x)
    X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x x) X)) (tie_back tie_refl
    tie_meet (n12_x (tri x x x) x x X))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri (tri
    x x x) x x) X (tri x (tri x x (tri x x x)) (tri X X (tri X X w))))) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (n12_x X x x x))))))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet pass_X)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x)
    X)))) (n12_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri X X (tri X X w))))) (tie_trans tie_refl
    tie_meet (n23_X x (tri x x (tri x x x)) X (tri x (tri x x (tri x x x)) (tri X X (tri X X w)))) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x X X (tri x x (tri x x x)) (tri X
    X (tri X X w)))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x X
    x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X x (tri x x x) x)) (tie_back
    tie_refl tie_meet (n12_x (tri X x x) x x x))))))))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet pass_X)))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x x x (tri x x x) X)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x X))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x X (tri (tri x x x) x x) X (tri X X (tri X X w)))) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x X (tri x x x) x x)) (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (n12_x X x x x)))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet pass_X))))))) (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x X)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) X)))) (tie_trans tie_refl tie_meet (n12_X x (tri x x (tri x x
    x)) X (tri X X (tri X X w))) (n23_X x (tri x x (tri x x x)) X (tri X X (tri X X w))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (sqfr_F w)) (tie_back tie_refl tie_meet
    (n23_Y x (tri x x (tri x x x)) Y (tri Y Y (tri Y Y w))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_Y x (tri x x (tri x x x)) Y (tri Y Y (tri Y Y w)))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (n23_x x x (tri x x x) Y) (Nesting.at3 tie_refl tie_cong (n23_x x x x Y)))))))))))))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong pass_Y))))))
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x Y x x x)) (n12_x Y (tri x x x) x x))) (tie_trans tie_refl
    tie_meet (n12_x Y (tri (tri x x x) x x) Y (tri Y Y (tri Y Y w))) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x Y) (n23_x (tri x x x) x x Y)) (tie_trans
    tie_refl tie_meet (n12_x x x x (tri x x Y)) (n23_x x x x (tri x x Y))))))))))))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong pass_Y)))))) (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri Y x x) x x x) (n23_x (tri
    Y x x) x x x)) (tie_trans tie_refl tie_meet (n12_x Y x x (tri x x x)) (n23_x Y x x (tri x x x))))) (n23_x Y Y (tri
    x x (tri x x x)) (tri Y Y (tri Y Y w))))) (tie_back tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) Y (tri x (tri
    x x (tri x x x)) (tri Y Y (tri Y Y w)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_Y x (tri
    x x (tri x x x)) Y (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y w))))) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (n23_x x x (tri x x x) Y) (Nesting.at3 tie_refl tie_cong (n23_x x x x Y)))))))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong pass_Y)))))
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (n12_x Y x x x)) (n12_x Y (tri x x x) x x))) (tie_trans tie_refl tie_meet (n12_x Y (tri (tri x x
    x) x x) Y (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y w)))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x Y) (n23_x (tri x x x) x x Y)) (tie_trans tie_refl
    tie_meet (n12_x x x x (tri x x Y)) (n23_x x x x (tri x x Y)))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at2 tie_refl tie_cong pass_Y))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri Y x x) x x x) (n23_x (tri Y x x) x x x)) (tie_trans
    tie_refl tie_meet (n12_x Y x x (tri x x x)) (n23_x Y x x (tri x x x))))) (n23_x Y Y (tri x x (tri x x x)) (tri x
    (tri x x (tri x x x)) (tri Y Y (tri Y Y w)))))) (tie_back tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) Y (tri
    x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y w))))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_Y x (tri x x (tri x x x)) Y (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x
    x)) (tri Y Y (tri Y Y w)))))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x)
    Y) (Nesting.at3 tie_refl tie_cong (n23_x x x x Y))))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong pass_Y)))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x Y x x x)) (n12_x Y (tri x x x) x x))) (tie_trans tie_refl
    tie_meet (n12_x Y (tri (tri x x x) x x) Y (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri Y Y (tri
    Y Y w))))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x
    x x) x x Y) (n23_x (tri x x x) x x Y)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x Y)) (n23_x x x x (tri x
    x Y)))))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at2 tie_refl tie_cong pass_Y))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (n12_x (tri Y x x) x x x) (n23_x (tri Y x x) x x x)) (tie_trans tie_refl tie_meet (n12_x Y x x
    (tri x x x)) (n23_x Y x x (tri x x x))))) (n23_x Y Y (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x
    (tri x x (tri x x x)) (tri Y Y (tri Y Y w))))))) (tie_back tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) Y (tri
    x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y w))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_Y x (tri x x (tri x x x)) Y (tri x (tri x x (tri x x
    x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y w))))))) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) Y) (Nesting.at3 tie_refl tie_cong (n23_x x x x
    Y)))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong pass_Y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (n12_x Y x x x)) (n12_x Y (tri x x x) x x))) (tie_trans tie_refl tie_meet (n12_x Y (tri (tri x x
    x) x x) Y (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y
    w)))))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x
    x) x x Y) (n23_x (tri x x x) x x Y)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x Y)) (n23_x x x x (tri x x
    Y))))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong pass_Y))))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri Y x x) x x x) (n23_x (tri Y x x) x x x)) (tie_trans
    tie_refl tie_meet (n12_x Y x x (tri x x x)) (n23_x Y x x (tri x x x))))) (n23_x Y Y (tri x x (tri x x x)) (tri x
    (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y w))))))))
    (tie_back tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) Y (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x
    x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y w))))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (n12_Y x (tri x x (tri x x x)) Y (tri x (tri x x (tri x x x)) (tri x (tri x x
    (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y w)))))))) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) Y) (Nesting.at3 tie_refl tie_cong (n23_x x x
    x Y))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong pass_Y))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (n12_x Y x x x)) (n12_x Y (tri x x x) x x))) (n12_x Y (tri (tri x x x) x
    x) Y (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x
    x x)) (tri Y Y (tri Y Y w)))))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) (tri
    (tri (tri x x x) x x) x Y) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x))
    (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y w)))))))) (tie_back tie_refl tie_meet (n12_Y x (tri x x (tri x x
    x)) (tri (tri (tri x x x) x x) x Y) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri
    x x x)) (tri x (tri x x (tri x x x)) (tri Y Y (tri Y Y w))))))))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) Y) (Nesting.at3 tie_refl tie_cong (n23_x x x
    x Y)))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x
    x) x x Y) (n23_x (tri x x x) x x Y)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x Y)) (n23_x x x x (tri x x
    Y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) Y (tri Y Y w))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (n12_Y x (tri x x (tri x x x)) Y (tri Y Y w))) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (n23_x x x (tri x x x) Y) (Nesting.at3 tie_refl tie_cong (n23_x x x x Y)))))))))) (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong pass_Y)))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x Y x x
    x)) (n12_x Y (tri x x x) x x))) (tie_trans tie_refl tie_meet (n12_x Y (tri (tri x x x) x x) Y (tri Y Y w))
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x Y)
    (n23_x (tri x x x) x x Y)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x Y)) (n23_x x x x (tri x x
    Y))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong pass_Y)))))
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri Y x x) x x x) (n23_x (tri
    Y x x) x x x)) (tie_trans tie_refl tie_meet (n12_x Y x x (tri x x x)) (n23_x Y x x (tri x x x))))) (n23_x Y Y (tri
    x x (tri x x x)) (tri Y Y w)))) (tie_back tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) Y (tri x (tri x x (tri
    x x x)) (tri Y Y w))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_Y x (tri x x (tri x x x)) Y
    (tri x (tri x x (tri x x x)) (tri Y Y w)))) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x
    (tri x x x) Y) (Nesting.at3 tie_refl tie_cong (n23_x x x x Y))))))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong pass_Y)))) (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x Y x x x)) (n12_x Y (tri x x x) x x)))
    (tie_trans tie_refl tie_meet (n12_x Y (tri (tri x x x) x x) Y (tri x (tri x x (tri x x x)) (tri Y Y w)))
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x Y)
    (n23_x (tri x x x) x x Y)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x Y)) (n23_x x x x (tri x x
    Y))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong pass_Y)))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (n12_x (tri Y x x) x x x) (n23_x (tri Y x x) x x x)) (tie_trans tie_refl
    tie_meet (n12_x Y x x (tri x x x)) (n23_x Y x x (tri x x x))))) (n23_x Y Y (tri x x (tri x x x)) (tri x (tri x x
    (tri x x x)) (tri Y Y w))))) (tie_back tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) Y (tri x (tri x x (tri x x
    x)) (tri x (tri x x (tri x x x)) (tri Y Y w)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_Y
    x (tri x x (tri x x x)) Y (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri Y Y w))))) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) Y) (Nesting.at3 tie_refl tie_cong (n23_x x x
    x Y)))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    pass_Y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x Y x x x)) (n12_x
    Y (tri x x x) x x))) (n12_x Y (tri (tri x x x) x x) Y (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x))
    (tri Y Y w)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_Y x (tri x x (tri x x x)) (tri (tri
    (tri x x x) x x) x Y) (tri x (tri x x (tri x x x)) (tri x (tri x x (tri x x x)) (tri Y Y w))))) (tie_back tie_refl
    tie_meet (n12_Y x (tri x x (tri x x x)) (tri (tri (tri x x x) x x) x Y) (tri x (tri x x (tri x x x)) (tri x (tri x
    x (tri x x x)) (tri Y Y w))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (n23_x x x (tri x x x) Y) (Nesting.at3 tie_refl tie_cong (n23_x x x x Y)))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x Y)
    (n23_x (tri x x x) x x Y)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x Y)) (n23_x x x x (tri x x Y)))))
    (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (n23_Y x (tri x x (tri x x x)) Y w)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_Y x
    (tri x x (tri x x x)) Y w)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) Y)
    (Nesting.at3 tie_refl tie_cong (n23_x x x x Y)))))))))))) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong pass_Y))))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x Y x x x)) (n12_x Y (tri x x
    x) x x))) (n12_x Y (tri (tri x x x) x x) Y w))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_Y x
    (tri x x (tri x x x)) (tri (tri (tri x x x) x x) x Y) w)) (tie_back tie_refl tie_meet (n12_Y x (tri x x (tri x x
    x)) (tri (tri (tri x x x) x x) x Y) w)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (n23_x x x (tri x x x) Y) (Nesting.at3 tie_refl tie_cong (n23_x x x x Y)))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x
    x) x x Y) (n23_x (tri x x x) x x Y)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x Y)) (tie_trans tie_refl
    tie_meet (n23_x x x x (tri x x Y)) (sqF_x_y Y))))) (Nesting.at1 tie_refl tie_cong (sqF_x_y Y)))))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (sqF_x_y Y)) (Nesting.at1 tie_refl tie_cong (sqF_x_y Y)))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (sqF_x_y Y)) (Nesting.at1 tie_refl tie_cong (sqF_x_y
    Y)))))))))

include tie_refl tie_meet tie_cong n12_x n12_X n12_Y n23_x n23_X n23_Y sqF_x_y pass_X pass_Y sqfr_B in
/-- the same square behind every word -/
theorem lapstep_SB (w : Word) :
    R (tri (tri (tri w (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X)))) (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X)))) (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X))))
      (tri (tri (tri w (tri y y (tri y y (tri y y Y))) (tri y y (tri y y (tri y y Y)))) (tri y y (tri y y (tri y y Y))) (tri y y (tri y y (tri y y Y)))) (tri y y (tri y y (tri y y Y))) (tri y y (tri y y (tri y y Y)))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong pass_X) (Nesting.at3
    tie_refl tie_cong pass_X)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong pass_X) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    pass_X) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong pass_X) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong pass_X) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri X x x) x x x) (n23_x (tri
    X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x x)) (n23_x X x x (tri x x x))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_back tie_refl tie_meet (n23_X w
    (tri X x (tri x x (tri x x x))) (tri (tri x x x) x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (n12_X w (tri X x (tri x x (tri x x x))) (tri (tri x x x) x x) x)) (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (n23_x w X (tri x x (tri x x x)) X) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X)))))))))))))
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl
    tie_cong pass_X)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (n23_X w X (tri (tri x x x) x x) x)) (tie_back tie_refl tie_meet (n12_X w X (tri (tri x x x) x x) x))))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (n12_x (tri X x x) x x x) (n23_x (tri X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x
    x)) (n23_x X x x (tri x x x))))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n23_X (tri (tri (tri w X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri X x (tri x x (tri x x x)))
    (tri (tri x x x) x x) x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_X (tri (tri (tri w X X)
    (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri X x (tri x x (tri x x x))) (tri (tri x x x) x x) x))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x (tri (tri (tri w X X) (tri (tri x x x) x x) x)
    (tri (tri x x x) x x) x) X (tri x x (tri x x x)) X) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X)))))))))) (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong pass_X)))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x
    X (tri x x x) x x))) (tie_back tie_refl tie_meet (n23_X (tri (tri (tri w X X) (tri (tri x x x) x x) x) (tri (tri x
    x x) x x) x) X (tri (tri x x x) x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_X (tri
    (tri (tri w X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x)) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (n12_x (tri (tri w X X) (tri (tri x x x) x x) x) (tri (tri x x x) x
    x) X X) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x
    x) x x X) (n23_x (tri x x x) x x X)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x X)) (n23_x x x x (tri x x
    X))))))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong pass_X)))) (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri X x x) x x x) (n23_x (tri X x x) x
    x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x x)) (n23_x X x x (tri x x x))))) (tie_trans tie_refl
    tie_meet (n23_x (tri (tri w X X) (tri (tri x x x) x x) x) X (tri x x (tri x x x)) X) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x
    X))))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong
    pass_X)))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_back tie_refl tie_meet (n23_X
    (tri (tri w X X) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (n12_X (tri (tri w X X) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x)) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (n12_x (tri w X X) (tri (tri x x x) x x) X X) (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x X) (n23_x (tri x x x) x
    x X)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x X)) (n23_x x x x (tri x x X))))))))))))) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong pass_X))))) (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri X x
    x) x x x) (n23_x (tri X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x x)) (n23_x X x x (tri x x
    x))))) (tie_trans tie_refl tie_meet (n23_x (tri w X X) X (tri x x (tri x x x)) X) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong pass_X)))))
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (n23_X (tri w X X) X (tri (tri x x x) x x) x)) (tie_back tie_refl tie_meet (n12_X (tri w X X) X (tri (tri
    x x x) x x) x))))))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (n12_x (tri X x x) x x x) (n23_x (tri X x x) x x x)) (tie_trans tie_refl tie_meet
    (n12_x X x x (tri x x x)) (n23_x X x x (tri x x x))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_back
    tie_refl tie_meet (n23_X (tri (tri (tri (tri (tri (tri w X X) X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x)
    x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri X x (tri x x (tri x x x))) (tri (tri x x x) x x)
    x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n12_X (tri (tri (tri (tri (tri (tri w X X) X X) (tri (tri x x x) x
    x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri X x (tri x x (tri x x x)))
    (tri (tri x x x) x x) x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x (tri (tri (tri (tri
    (tri (tri w X X) X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x)
    x x) x) X (tri x x (tri x x x)) X) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x
    x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong pass_X)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_back tie_refl tie_meet (n23_X (tri (tri (tri (tri (tri
    (tri w X X) X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x)
    x) X (tri (tri x x x) x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_X (tri (tri (tri
    (tri (tri (tri w X X) X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x
    x x) x x) x) X (tri (tri x x x) x x) x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (n12_x (tri
    (tri (tri (tri (tri w X X) X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri
    (tri x x x) x x) X X) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (n12_x (tri x x x) x x X) (n23_x (tri x x x) x x X)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x X)) (n23_x
    x x x (tri x x X)))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong pass_X))) (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (n12_x (tri X x x) x x x) (n23_x (tri X x x) x x x)) (tie_trans tie_refl
    tie_meet (n12_x X x x (tri x x x)) (n23_x X x x (tri x x x))))) (tie_trans tie_refl tie_meet (n23_x (tri (tri (tri
    (tri (tri w X X) X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri x x (tri x
    x x)) X) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3
    tie_refl tie_cong (n23_x x x x X))))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong pass_X))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x
    x) x x))) (tie_back tie_refl tie_meet (n23_X (tri (tri (tri (tri (tri w X X) X X) (tri (tri x x x) x x) x) (tri
    (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (n12_X (tri (tri (tri (tri (tri w X X) X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x)
    (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (n12_x (tri (tri (tri (tri w X X) X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) X
    X) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x
    X) (n23_x (tri x x x) x x X)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x X)) (n23_x x x x (tri x x
    X))))))))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at2 tie_refl tie_cong pass_X)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (n12_x (tri X x x) x x x) (n23_x (tri X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x
    x)) (n23_x X x x (tri x x x))))) (tie_trans tie_refl tie_meet (n23_x (tri (tri (tri (tri w X X) X X) (tri (tri x x
    x) x x) x) (tri (tri x x x) x x) x) X (tri x x (tri x x x)) X) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X))))))))) (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong pass_X)))))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_back tie_refl
    tie_meet (n23_X (tri (tri (tri (tri w X X) X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri (tri x x
    x) x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_X (tri (tri (tri (tri w X X) X X) (tri
    (tri x x x) x x) x) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (n12_x (tri (tri (tri w X X) X X) (tri (tri x x x) x x) x) (tri (tri x x x) x x) X X)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x X)
    (n23_x (tri x x x) x x X)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x X)) (n23_x x x x (tri x x
    X)))))))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong pass_X)))))
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (n12_x (tri X x x) x x x) (n23_x (tri X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x
    (tri x x x)) (n23_x X x x (tri x x x))))) (tie_trans tie_refl tie_meet (n23_x (tri (tri (tri w X X) X X) (tri (tri
    x x x) x x) x) X (tri x x (tri x x x)) X) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x
    (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x X))))))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong pass_X))))) (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_back tie_refl tie_meet (n23_X (tri (tri (tri w
    X X) X X) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (n12_X (tri (tri (tri w X X) X X) (tri (tri x x x) x x) x) X (tri (tri x x x) x x) x)) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (n12_x (tri (tri w X X) X X) (tri (tri x x x) x x) X X)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri x x x) x x X)
    (n23_x (tri x x x) x x X)) (tie_trans tie_refl tie_meet (n12_x x x x (tri x x X)) (n23_x x x x (tri x x
    X)))))))))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl
    tie_cong pass_X)))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n12_x (tri X x
    x) x x x) (n23_x (tri X x x) x x x)) (tie_trans tie_refl tie_meet (n12_x X x x (tri x x x)) (n23_x X x x (tri x x
    x))))) (tie_trans tie_refl tie_meet (n23_x (tri (tri w X X) X X) X (tri x x (tri x x x)) X) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) X) (Nesting.at3 tie_refl tie_cong (n23_x x x x
    X))))))))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong pass_X))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (n12_x X x x x)) (n12_x X (tri x x x) x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n23_X (tri (tri w X X) X X) X (tri (tri x x x) x x) x)) (tie_back tie_refl tie_meet (n12_X (tri (tri w X X) X X)
    X (tri (tri x x x) x x) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (sqfr_B w)) (n12_Y (tri (tri w Y Y) Y Y) Y (tri (tri x x x) x x) x)) (tie_trans tie_refl tie_meet (n23_Y
    (tri (tri w Y Y) Y Y) Y (tri (tri x x x) x x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x Y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (n12_x Y x x x))))))))))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet pass_Y)))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y)))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x (tri (tri w Y Y) Y Y) Y (tri x x (tri x x x)) Y))
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x Y x (tri x x x) x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y x (tri x x x) x)) (tie_back tie_refl tie_meet
    (n12_x (tri Y x x) x x x)))))))))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet pass_Y))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x)
    Y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x x) Y)) (tie_back tie_refl
    tie_meet (n12_x (tri x x x) x x Y))))) (tie_back tie_refl tie_meet (n12_x (tri (tri w Y Y) Y Y) (tri (tri x x x) x
    x) Y Y)))) (n12_Y (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x x) x) Y (tri (tri x x x) x x) x)) (tie_trans
    tie_refl tie_meet (n23_Y (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x x) x) Y (tri (tri x x x) x x) x)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri x x x) x x))
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x x x))))))))))) (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet pass_Y))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y)))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x x) x) Y (tri x
    x (tri x x x)) Y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x Y
    x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y x (tri x x x) x)) (tie_back
    tie_refl tie_meet (n12_x (tri Y x x) x x x))))))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet pass_Y)))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl
    tie_meet (n23_x x x (tri x x x) Y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x
    x) Y)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x Y))))) (tie_back tie_refl tie_meet (n12_x (tri (tri (tri
    w Y Y) Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) Y Y)))) (n12_Y (tri (tri (tri (tri w Y Y) Y Y) (tri
    (tri x x x) x x) x) (tri (tri x x x) x x) x) Y (tri (tri x x x) x x) x)) (tie_trans tie_refl tie_meet (n23_Y (tri
    (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) Y (tri (tri x x x) x x) x)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri x x x) x x))
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x x x)))))))))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    pass_Y))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x (tri (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x
    x) x) (tri (tri x x x) x x) x) Y (tri x x (tri x x x)) Y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x)))
    (tie_back tie_refl tie_meet (n23_x Y x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x Y x (tri x x x) x)) (tie_back tie_refl tie_meet (n12_x (tri Y x x) x x x))))))))))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet pass_Y))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x Y)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x x x (tri x x x) Y)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x Y))))) (tie_back tie_refl tie_meet
    (n12_x (tri (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) Y
    Y)))) (n12_Y (tri (tri (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x
    x) x x) x) Y (tri (tri x x x) x x) x)) (tie_trans tie_refl tie_meet (n23_Y (tri (tri (tri (tri (tri w Y Y) Y Y)
    (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) Y (tri (tri x x x) x x) x) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri x x x) x x)) (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x x x))))))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet pass_Y))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y)))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x (tri (tri (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x x) x)
    (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) Y (tri x x (tri x x x)) Y)) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x Y x (tri x x x) x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x Y x (tri x x x) x)) (tie_back tie_refl tie_meet (n12_x (tri Y x x) x x
    x))))))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet pass_Y))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x x) Y)) (tie_back tie_refl tie_meet (n12_x (tri x
    x x) x x Y))))) (tie_back tie_refl tie_meet (n12_x (tri (tri (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x x) x)
    (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) Y Y)))) (n12_Y (tri (tri (tri (tri (tri
    (tri w Y Y) Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x)
    x) Y (tri (tri x x x) x x) x)) (tie_trans tie_refl tie_meet (n23_Y (tri (tri (tri (tri (tri (tri w Y Y) Y Y) (tri
    (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) Y (tri (tri x x x)
    x x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri x x
    x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x x x)))))))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet pass_Y)))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet
    (n23_x x x (tri x x x) Y)))) (tie_back tie_refl tie_meet (n23_x (tri (tri (tri (tri (tri (tri w Y Y) Y Y) (tri
    (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) Y (tri x x (tri x x
    x)) Y))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (n12_Y (tri (tri (tri (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x)
    x) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri Y x (tri x x (tri x x x))) (tri (tri x x x) x x) x)
    (n23_Y (tri (tri (tri (tri (tri (tri w Y Y) Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) (tri (tri x x
    x) x x) x) (tri (tri x x x) x x) x) (tri Y x (tri x x (tri x x x))) (tri (tri x x x) x x) x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x Y x (tri x x x)
    x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y x (tri x x x) x)) (tie_back tie_refl
    tie_meet (n12_x (tri Y x x) x x x))))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (n12_x Y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x
    x x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (n12_Y (tri w Y Y) Y (tri (tri x x x) x x) x) (tie_trans tie_refl tie_meet (n23_Y (tri w Y Y) Y (tri (tri x x x) x
    x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri x x x)
    x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x x x))))))))))) (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet pass_Y))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y)))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (n23_x (tri w Y Y) Y (tri x x (tri x x x)) Y)) (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x Y x (tri x x x) x))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (n12_x Y x (tri x x x) x)) (tie_back tie_refl tie_meet (n12_x (tri Y x x) x x
    x))))))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet pass_Y)))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x)
    Y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x x) Y)) (tie_back tie_refl
    tie_meet (n12_x (tri x x x) x x Y))))) (tie_back tie_refl tie_meet (n12_x (tri w Y Y) (tri (tri x x x) x x) Y
    Y)))) (n12_Y (tri (tri w Y Y) (tri (tri x x x) x x) x) Y (tri (tri x x x) x x) x)) (tie_trans tie_refl tie_meet
    (n23_Y (tri (tri w Y Y) (tri (tri x x x) x x) x) Y (tri (tri x x x) x x) x) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (n12_x Y x x x)))))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet pass_Y))))) (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x Y)))
    (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n23_x (tri (tri w Y Y) (tri (tri x x x) x x) x) Y (tri x x (tri x x x)) Y)) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x Y x (tri x x x) x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (n12_x Y x (tri x x x) x)) (tie_back tie_refl tie_meet (n12_x (tri Y x x) x x
    x))))))))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong
    (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet pass_Y))))) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (n12_x x x (tri x x x) Y)) (tie_back tie_refl tie_meet (n12_x (tri x x x) x x
    Y))))) (tie_back tie_refl tie_meet (n12_x (tri (tri w Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) Y Y))))
    (n12_Y (tri (tri (tri w Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) Y (tri (tri x x x) x x) x))
    (tie_trans tie_refl tie_meet (n23_Y (tri (tri (tri w Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) Y (tri
    (tri x x x) x x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x
    Y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x x x)))))))))
    (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet pass_Y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x x (tri x x x) Y)))) (tie_back tie_refl
    tie_meet (n23_x (tri (tri (tri w Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x) Y (tri x x (tri x x x))
    Y)))) (tie_trans tie_refl tie_meet (n12_Y (tri (tri (tri w Y Y) (tri (tri x x x) x x) x) (tri (tri x x x) x x) x)
    (tri Y x (tri x x (tri x x x))) (tri (tri x x x) x x) x) (n23_Y (tri (tri (tri w Y Y) (tri (tri x x x) x x) x)
    (tri (tri x x x) x x) x) (tri Y x (tri x x (tri x x x))) (tri (tri x x x) x x) x))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (n23_x x x x x))) (tie_back tie_refl tie_meet (n23_x Y x (tri x x x) x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y x (tri x x x) x)) (tie_back tie_refl tie_meet
    (n12_x (tri Y x x) x x x))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (n12_x Y x x x))))) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (n12_Y w Y (tri (tri x x x) x x) x) (tie_trans tie_refl tie_meet (n23_Y w Y (tri (tri x x x) x x) x)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (n12_x Y (tri x x x) x x))
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x x x))))))))))))) (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet pass_Y)))))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x Y))) (tie_back tie_refl tie_meet (n23_x x
    x (tri x x x) Y)))) (tie_back tie_refl tie_meet (n23_x w Y (tri x x (tri x x x)) Y)))) (tie_trans tie_refl
    tie_meet (n12_Y w (tri Y x (tri x x (tri x x x))) (tri (tri x x x) x x) x) (n23_Y w (tri Y x (tri x x (tri x x
    x))) (tri (tri x x x) x x) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (n23_x x x x x)))
    (tie_back tie_refl tie_meet (n23_x Y x (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (n12_x Y x (tri x x x) x)) (tie_back tie_refl tie_meet (n12_x (tri Y x x) x x x))))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (n12_x Y (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (n12_x Y x x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet pass_Y) (sqF_x_y Y)))) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet pass_Y) (sqF_x_y Y))))))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet pass_Y) (sqF_x_y Y)))
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet pass_Y) (sqF_x_y Y))))))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet pass_Y) (sqF_x_y Y))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet pass_Y) (sqF_x_y Y))))))))))

include tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_X pass_X pbF_x pbfr_F in
/-- the pull-back along the doubled word `X` of the frame, in front, holds along the doubled `x^6 X`: the second lap passes the first `X`, the pull-back along the doubled `x` takes the two laps off, and the frame's own takes `X X` off -/
theorem lapstep_pbF {u v : Word} (h : R (tri (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X))) u) (tri (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X))) v)) :
    R u v :=
  (pbfr_F (pbF_x (u := (tri X X u)) (v := (tri X X v)) (pbF_x (u := (tri x x (tri X X u))) (v := (tri x x (tri X X v))) (pbF_x (u := (tri x x (tri x x (tri X X u)))) (v := (tri x x (tri x x (tri X X v)))) (pbF_x (u := (tri x x (tri x x (tri x x (tri X X u))))) (v := (tri x x (tri x x (tri x x (tri X X v))))) (pbF_x (u := (tri x x (tri x x (tri x x (tri x x (tri X X u)))))) (v := (tri x x (tri x x (tri x x (tri x x (tri X X v)))))) (pbF_x (u := (tri x x (tri x x (tri x x (tri x x (tri x x (tri X X u))))))) (v := (tri x x (tri x x (tri x x (tri x x (tri x x (tri X X v))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x) x x (tri x x (tri x x (tri x x X))) u)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x) x x (tri x x (tri x x (tri x x X))) u)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_X n23_X x x (tri x x (tri x x (tri x x X))) u)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x X x (tri x x (tri x x X)) u)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x X) u)
    (tie_push tie_refl tie_cong (n23_x x x X u)))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_x n23_x n23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) n23_x n23_x) X x X u)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) (nest23_tri tie_refl tie_meet tie_cong n12_x n23_x n23_x) x x X u)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet n12_x n23_x x x X u))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet pass_X
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri X x x) x x x)
    (tie_lift_x tie_refl tie_meet n12_x n23_x X x x (tri x x x))))) (tie_refl X) (tie_refl u))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x) x x X u)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x) x x X u)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet n12_X n23_X x x X u))))))))))))
    (tie_trans tie_refl tie_meet h
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x) x x (tri x x (tri x x (tri x x X))) v)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x) x x (tri x x (tri x x (tri x x X))) v)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_X n23_X x x (tri x x (tri x x (tri x x X))) v)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x X x (tri x x (tri x x X)) v)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x X) v)
    (tie_push tie_refl tie_cong (n23_x x x X v)))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_x n23_x n23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) n23_x n23_x) X x X v)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) (nest23_tri tie_refl tie_meet tie_cong n12_x n23_x n23_x) x x X v)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet n12_x n23_x x x X v))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet pass_X
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri X x x) x x x)
    (tie_lift_x tie_refl tie_meet n12_x n23_x X x x (tri x x x))))) (tie_refl X) (tie_refl v))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x) x x X v)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x) x x X v)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet n12_X n23_X x x X v))))))))))))))))))))

include tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_X pass_X pbB_x pbfr_B in
/-- the same pull-back behind -/
theorem lapstep_pbB {u v : Word} (h : R (tri u (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X)))) (tri v (tri x x (tri x x (tri x x X))) (tri x x (tri x x (tri x x X))))) :
    R u v :=
  (pbfr_B (pbB_x (u := (tri u X X)) (v := (tri v X X)) (pbB_x (u := (tri (tri u X X) x x)) (v := (tri (tri v X X) x x)) (pbB_x (u := (tri (tri (tri u X X) x x) x x)) (v := (tri (tri (tri v X X) x x) x x)) (pbB_x (u := (tri (tri (tri (tri u X X) x x) x x) x x)) (v := (tri (tri (tri (tri v X X) x x) x x) x x)) (pbB_x (u := (tri (tri (tri (tri (tri u X X) x x) x x) x x) x x)) (v := (tri (tri (tri (tri (tri v X X) x x) x x) x x) x x)) (pbB_x (u := (tri (tri (tri (tri (tri (tri u X X) x x) x x) x x) x x) x x)) (v := (tri (tri (tri (tri (tri (tri v X X) x x) x x) x x) x x) x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n23_x u x (tri x x (tri x x X)) (tri x x (tri x x (tri x x X))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x X) (tri x x (tri x x (tri x x X))))
    (tie_push tie_refl tie_cong (n23_x x x X (tri x x (tri x x (tri x x X))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet pass_X
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri X x x) x x x)
    (tie_lift_x tie_refl tie_meet n12_x n23_x X x x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (n23_x u x (tri x x (tri x x X)) (tri X x (tri x x (tri x x x))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x X) (tri X x (tri x x (tri x x x))))
    (tie_push tie_refl tie_cong (n23_x x x X (tri X x (tri x x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl u) (tie_trans tie_refl tie_meet pass_X
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri X x x) x x x)
    (tie_lift_x tie_refl tie_meet n12_x n23_x X x x (tri x x x)))) (tie_refl (tri X x (tri x x (tri x x x)))))
    (tie_trans tie_refl tie_meet (n23_x u X (tri x x (tri x x x)) (tri X x (tri x x (tri x x x))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) (tri X x (tri x x (tri x x x))))
    (tie_push tie_refl tie_cong (n23_x x x x (tri X x (tri x x (tri x x x))))))))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x) x x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x) x x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet n12_X n23_X x x x (tri x x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet pass_X
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri X x x) x x x)
    (tie_lift_x tie_refl tie_meet n12_x n23_x X x x (tri x x x)))) (tie_refl x) (tie_refl (tri x x (tri x x x))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_x n23_x n23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) n23_x n23_x) X x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) (nest23_tri tie_refl tie_meet tie_cong n12_x n23_x n23_x) x x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet n12_x n23_x x x x (tri x x (tri x x x))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri (tri (tri (tri (tri u X X) x x) x x) x x) x x) x x x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri (tri (tri (tri u X X) x x) x x) x x) x x (tri x x x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri (tri (tri u X X) x x) x x) x x (tri x x (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri (tri u X X) x x) x x (tri x x (tri x x (tri x x x))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri u X X) x x (tri x x (tri x x (tri x x (tri x x x)))))
    (tie_lift_x tie_refl tie_meet n12_X n23_X u X x (tri x x (tri x x (tri x x (tri x x (tri x x x)))))))))))))))
    (tie_trans tie_refl tie_meet h
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (n23_x v x (tri x x (tri x x X)) (tri x x (tri x x (tri x x X))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x X) (tri x x (tri x x (tri x x X))))
    (tie_push tie_refl tie_cong (n23_x x x X (tri x x (tri x x (tri x x X))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet pass_X
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri X x x) x x x)
    (tie_lift_x tie_refl tie_meet n12_x n23_x X x x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (n23_x v x (tri x x (tri x x X)) (tri X x (tri x x (tri x x x))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x X) (tri X x (tri x x (tri x x x))))
    (tie_push tie_refl tie_cong (n23_x x x X (tri X x (tri x x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl v) (tie_trans tie_refl tie_meet pass_X
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri X x x) x x x)
    (tie_lift_x tie_refl tie_meet n12_x n23_x X x x (tri x x x)))) (tie_refl (tri X x (tri x x (tri x x x)))))
    (tie_trans tie_refl tie_meet (n23_x v X (tri x x (tri x x x)) (tri X x (tri x x (tri x x x))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (n23_x x x (tri x x x) (tri X x (tri x x (tri x x x))))
    (tie_push tie_refl tie_cong (n23_x x x x (tri X x (tri x x (tri x x x))))))))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) n23_x n23_x) x x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_X n23_x n23_x n23_X) (nest23_tri tie_refl tie_meet tie_cong n12_X n23_x n23_x) x x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet n12_X n23_X x x x (tri x x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet pass_X
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri X x x) x x x)
    (tie_lift_x tie_refl tie_meet n12_x n23_x X x x (tri x x x)))) (tie_refl x) (tie_refl (tri x x (tri x x x))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) n23_x n23_x (nest23_tri tie_refl tie_meet tie_cong n12_x n23_x n23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) n23_x n23_x) X x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong n12_x n12_x n23_x n23_x n23_x) (nest23_tri tie_refl tie_meet tie_cong n12_x n23_x n23_x) x x x (tri x x (tri x x x)))
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet n12_x n23_x x x x (tri x x (tri x x x))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri (tri (tri (tri (tri v X X) x x) x x) x x) x x) x x x)
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri (tri (tri (tri v X X) x x) x x) x x) x x (tri x x x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri (tri (tri v X X) x x) x x) x x (tri x x (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri (tri v X X) x x) x x (tri x x (tri x x (tri x x x))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet n12_x n23_x (tri v X X) x x (tri x x (tri x x (tri x x (tri x x x)))))
    (tie_lift_x tie_refl tie_meet n12_X n23_X v X x (tri x x (tri x x (tri x x (tri x x (tri x x x)))))))))))))))))))))))

end lapstep

/-! ## The scale 7: the frame of the letters behind the lap -/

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
/-- the clause `y.xxx ~ xxx.z` at the frame `(x^7, y^7, z^7)`, in front of every word: `lapstep_F` at the letters, one application -/
theorem scale7_F_yx (w : Word) :
    R (tri (tri y y (tri y y (tri y y y))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) w))
      (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri z z (tri z z (tri z z z))) w)) :=
  lapstep_F (X := x) (Y := y) (Z := z) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) (lap_passes_xx tie_refl tie_meet tie_N12_x tie_N23_x) (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x) tie_F_yxxx w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the same clause at that frame, behind every word: `lapstep_B` at the letters, one application -/
theorem scale7_B_yx (w : Word) :
    R (tri (tri w (tri y y (tri y y (tri y y y))) (tri x x (tri x x (tri x x x)))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))))
      (tri (tri w (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))) (tri x x (tri x x (tri x x x))) (tri z z (tri z z (tri z z z)))) :=
  lapstep_B (X := x) (Y := y) (Z := z) tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N12_z tie_N23_x tie_N23_x tie_N23_z (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x) (lap_passes_xx tie_refl tie_meet tie_N12_x tie_N23_x) (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x) (lap_passes_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x) (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z tie_pbB_x in
/-- the square `x^6 ~ y^6` at the frame `(x^7, y^7, z^7)`, in front of every word: `lapstep_SF` at the letters, one application -/
theorem scale7_SF_x_y (w : Word) :
    R (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) w)))
      (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) (tri (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y))) w))) :=
  lapstep_SF (X := x) (Y := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (lap_passes_xx tie_refl tie_meet tie_N12_x tie_N23_x) (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the same square at that frame, behind every word: `lapstep_SB` at the letters, one application -/
theorem scale7_SB_x_y (w : Word) :
    R (tri (tri (tri w (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))) (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))))
      (tri (tri (tri w (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y)))) (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y)))) (tri y y (tri y y (tri y y y))) (tri y y (tri y y (tri y y y)))) :=
  lapstep_SB (X := x) (Y := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N12_y tie_N23_x tie_N23_x tie_N23_y (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (lap_passes_xx tie_refl tie_meet tie_N12_x tie_N23_x) (lap_passes_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x) (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) w

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x in
/-- the pull-back along the doubled `x^7` in front: `lapstep_pbF` at the letters, one application -/
theorem scale7_pbF_x {u v : Word} (h : R (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) u) (tri (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))) v)) :
    R u v :=
  lapstep_pbF (X := x) tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x (lap_passes_xx tie_refl tie_meet tie_N12_x tie_N23_x) tie_pbF_x tie_pbF_x h

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_x in
/-- the pull-back along the doubled `x^7` behind: `lapstep_pbB` at the letters, one application -/
theorem scale7_pbB_x {u v : Word} (h : R (tri u (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x)))) (tri v (tri x x (tri x x (tri x x x))) (tri x x (tri x x (tri x x x))))) :
    R u v :=
  lapstep_pbB (X := x) tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x (lap_passes_xx tie_refl tie_meet tie_N12_x tie_N23_x) tie_pbB_x tie_pbB_x h

end

end Tristar3
