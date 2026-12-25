module

prelude
public import NativeJ
public import Q6Colour
public import Q6Cubes

/-!
# C1, and J at the frame of the cubes of each law

The frame of the cubes `(xxx, yyy, zzz)` of each law, and C1. Each rule of J (`NativeJ`) at that frame is a theorem
of the cube law and of the twin: the nesting is `colour_N12_*`, `colour_N23_*` and the pull-back `pbF3_*`, `pbB3_*` of
the kernel (`ternary/Q6Colour`, `ternary/Q6Cubes`, whose chains name only the nesting and the pull-back, so they are
read at the twin too), the cube clauses at the cube law are `colour_F_*`. The other
clauses at the cubes are written here: each turns a cube across a cube (`cube1_*`, `cube2_*`, three clause steps), and
three such turns make a clause at the cubes (`cubeF_tw_*`, `cubeTF_q6_*`, `cubeTF_tw_*`). A theorem of J then holds at
the cubes by one application, its frame given as `(x := xxx)`, `(y := yyy)`, `(z := zzz)` and each of its rules as one
of these theorems.

| theorem | what |
|---|---|
| `q6_c1` | C1, a derived rule of the cube law: from `xxx ~ yyy`, `x ~ y` (a closure to the count 9 with the tie of the cubes as its premise; its steps `c1_<n>`) |
| `cube1_tw_<c><a>`, `cube2_q6_<c><a>`, `cube2_tw_<c><a>` | the cube `ccc` across the cube `aaa`: `ccc.aaa ~ aaa.bbb` and `ccc.aaa ~ bbb.ccc`, `b` the third letter, in front of every word |
| `cubeTF_q6_<a><bbb>`, `cubeF_tw_<b><aaa>`, `cubeTF_tw_<a><bbb>` | the clauses with every letter its cube, `A.B.B.B.W ~ C.C.C.A.W` and `B.A.A.A.W ~ A.A.A.C.W` with `A = aaa` |
| `cubeheld_q6_<frame>_<F or B>_<PQ>_<RS>`, `cubeheld_tw_...` | each law, with no premise and nothing added, holds the cube image of each fold tie of two contexts, in front of every word and behind it: `Jheld_...` read at the frame of the cubes (54 each) |
| `q6_cubeframe_<frame>_<F or B>_<PQ>_<RS>` | the cube law with a cross tie read at the frame of the cubes, in front of every word there (or behind), ties two letters: `Jcross_...` read at that frame, then C1 (12) |

The premise of `q6_cubeframe_*` is the tie at the frame of the cubes. The tie at the letters' frame, pushed to the cubes,
is that premise: the push-forward of a premise along `a -> aaa` is no rule of the law, so it is the premise here, written
out. Whether the tie at the letters' frame alone gives it is not decided here.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

/-! ## The cube law -/

section q6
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

include tie_refl tie_meet in
/-- the cube law with `xxx ~ yyy`: `yyy ~ xxx` -/
theorem c1_1 (h_cubes : R (tri x x x) (tri y y y)) :
    R (tri y y y)
      (tri x x x) :=
  (tie_back tie_refl tie_meet h_cubes)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbB_x in
/-- the cube law with `xxx ~ yyy`: `xxxxx ~ xxxxy` -/
theorem c1_2 (h_cubes : R (tri x x x) (tri y y y)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (c1_1 tie_refl tie_meet h_cubes) (tie_refl x))
    (tie_N23_x x x x x))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y x x))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (c1_1 tie_refl tie_meet h_cubes))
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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x in
/-- the cube law with `xxx ~ yyy`: `xxx ~ xxy` -/
theorem c1_3 (h_cubes : R (tri x x x) (tri y y y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (c1_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbB_x h_cubes))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x in
/-- C1, a derived rule of the cube law: two cubes tied, `xxx ~ yyy`, tie the two letters (a closure to count 9 with the tie of the cubes as its one premise) -/
theorem q6_c1 (h_cubes : R (tri x x x) (tri y y y)) :
    R x
      y :=
  (tie_pbF_x (c1_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x h_cubes))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- the cube law: the cube `yyy` carried across the cube `xxx`, `yyyxxx.W ~ zzzyyy.W` -/
theorem cube2_q6_yx (W : Word) :
    R (tri y y (tri y x (tri x x W)))
      (tri z z (tri z y (tri y y W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x y y x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y x W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz in
/-- the cube law: the cube `zzz` carried across the cube `xxx`, `zzzxxx.W ~ yyyzzz.W` -/
theorem cube2_q6_zx (W : Word) :
    R (tri z z (tri z x (tri x x W)))
      (tri y y (tri y z (tri z z W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x z z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z x W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- the cube law: the cube `xxx` carried across the cube `yyy`, `xxxyyy.W ~ zzzxxx.W` -/
theorem cube2_q6_xy (W : Word) :
    R (tri x x (tri x y (tri y y W)))
      (tri z z (tri z x (tri x x W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y x x y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x y W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx W)))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz in
/-- the cube law: the cube `zzz` carried across the cube `yyy`, `zzzyyy.W ~ xxxzzz.W` -/
theorem cube2_q6_zy (W : Word) :
    R (tri z z (tri z y (tri y y W)))
      (tri x x (tri x z (tri z z W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y z z y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z y) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z y W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- the cube law: the cube `xxx` carried across the cube `zzz`, `xxxzzz.W ~ yyyxxx.W` -/
theorem cube2_q6_xz (W : Word) :
    R (tri x x (tri x z (tri z z W)))
      (tri y y (tri y x (tri x x W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z x x z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x z W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx W)))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- the cube law: the cube `yyy` carried across the cube `zzz`, `yyyzzz.W ~ xxxyyy.W` -/
theorem cube2_q6_yz (W : Word) :
    R (tri y y (tri y z (tri z z W)))
      (tri x x (tri x y (tri y y W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z y y z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y z) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y z W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy W)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx in
/-- the cube law, at the frame of its cubes: the twin clause `xyyy.W ~ zzzx.W` with every letter its cube -/
theorem cubeTF_q6_xyyy (W : Word) :
    R (tri (tri x x x) (tri y y y) (tri (tri y y y) (tri y y y) W))
      (tri (tri z z z) (tri z z z) (tri (tri z z z) (tri x x x) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y y) (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_y x y y (tri y y (tri y y (tri y y W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_q6_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx (tri y y (tri y y (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri x x (tri x y (tri y y y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y (tri y y y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z z)) (cube2_q6_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx y) (tie_refl (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z (tri z x (tri x x y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x (tri x x y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_q6_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x z x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) (tri z z (tri z x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z (tri z x (tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx in
/-- the cube law, at the frame of its cubes: the twin clause `xzzz.W ~ yyyx.W` with every letter its cube -/
theorem cubeTF_q6_xzzz (W : Word) :
    R (tri (tri x x x) (tri z z z) (tri (tri z z z) (tri z z z) W))
      (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri x x x) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z z) (tri z z (tri z z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_z x z z (tri z z (tri z z (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_q6_xz tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx (tri z z (tri z z (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x (tri x z (tri z z z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z (tri z z z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (cube2_q6_xz tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx z) (tie_refl (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y (tri y x (tri x x z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x (tri x x z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_q6_xz tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x y x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) (tri y y (tri y x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y (tri y x (tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy in
/-- the cube law, at the frame of its cubes: the twin clause `yxxx.W ~ zzzy.W` with every letter its cube -/
theorem cubeTF_q6_yxxx (W : Word) :
    R (tri (tri y y y) (tri x x x) (tri (tri x x x) (tri x x x) W))
      (tri (tri z z z) (tri z z z) (tri (tri z z z) (tri y y y) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x x) (tri x x (tri x x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_x y x x (tri x x (tri x x (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_q6_yx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy (tri x x (tri x x (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri y y (tri y x (tri x x x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x (tri x x x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z z)) (cube2_q6_yx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy x) (tie_refl (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z (tri z y (tri y y x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y (tri y y x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_q6_yx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y z y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) (tri z z (tri z y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z (tri z y (tri y y W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy in
/-- the cube law, at the frame of its cubes: the twin clause `yzzz.W ~ xxxy.W` with every letter its cube -/
theorem cubeTF_q6_yzzz (W : Word) :
    R (tri (tri y y y) (tri z z z) (tri (tri z z z) (tri z z z) W))
      (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri y y y) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z z) (tri z z (tri z z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_z y z z (tri z z (tri z z (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_q6_yz tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy (tri z z (tri z z (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y z (tri z z z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z (tri z z z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (cube2_q6_yz tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy z) (tie_refl (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x y (tri y y z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y (tri y y z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z z W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_q6_yz tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y x y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) (tri x x (tri x y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x (tri x y (tri y y W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz in
/-- the cube law, at the frame of its cubes: the twin clause `zxxx.W ~ yyyz.W` with every letter its cube -/
theorem cubeTF_q6_zxxx (W : Word) :
    R (tri (tri z z z) (tri x x x) (tri (tri x x x) (tri x x x) W))
      (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri z z z) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri x x x) (tri x x (tri x x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_x z x x (tri x x (tri x x (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_q6_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz (tri x x (tri x x (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z (tri z x (tri x x x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x (tri x x x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (cube2_q6_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz x) (tie_refl (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y (tri y z (tri z z x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z (tri z z x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_z z z x (tri x x W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_q6_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z y z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) (tri y y (tri y z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y (tri y z (tri z z W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz in
/-- the cube law, at the frame of its cubes: the twin clause `zyyy.W ~ xxxz.W` with every letter its cube -/
theorem cubeTF_q6_zyyy (W : Word) :
    R (tri (tri z z z) (tri y y y) (tri (tri y y y) (tri y y y) W))
      (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri z z z) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri y y y) (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_y z y y (tri y y (tri y y (tri y y W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_q6_zy tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz (tri y y (tri y y (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y (tri y y y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y (tri y y y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (cube2_q6_zy tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz y) (tie_refl (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x z (tri z z y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z (tri z z y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y y W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_q6_zy tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z x z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) (tri x x (tri x z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x (tri x z (tri z z W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z in
/-- the cube law: the cube image of the fold tie `XX ~ YY` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_F_XX_YY (W : Word) :
    R (tri (tri x x x) (tri x x x) W)
      (tri (tri y y y) (tri y y y) W) :=
  (Jheld_letter_F_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_y in
/-- the cube law: the cube image of the fold tie `XX ~ ZZ` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_F_XX_ZZ (W : Word) :
    R (tri (tri x x x) (tri x x x) W)
      (tri (tri z z z) (tri z z z) W) :=
  (Jheld_letter_F_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x in
/-- the cube law: the cube image of the fold tie `YY ~ ZZ` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_F_YY_ZZ (W : Word) :
    R (tri (tri y y y) (tri y y y) W)
      (tri (tri z z z) (tri z z z) W) :=
  (Jheld_letter_F_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z in
/-- the cube law: the cube image of the fold tie `YX ~ XZ` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_F_YX_XZ (W : Word) :
    R (tri (tri y y y) (tri x x x) W)
      (tri (tri x x x) (tri z z z) W) :=
  (Jheld_letter_F_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z in
/-- the cube law: the cube image of the fold tie `YX ~ ZY` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_F_YX_ZY (W : Word) :
    R (tri (tri y y y) (tri x x x) W)
      (tri (tri z z z) (tri y y y) W) :=
  (Jheld_letter_F_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y in
/-- the cube law: the cube image of the fold tie `XZ ~ ZY` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_F_XZ_ZY (W : Word) :
    R (tri (tri x x x) (tri z z z) W)
      (tri (tri z z z) (tri y y y) W) :=
  (Jheld_letter_F_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z in
/-- the cube law: the cube image of the fold tie `XY ~ YZ` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_F_XY_YZ (W : Word) :
    R (tri (tri x x x) (tri y y y) W)
      (tri (tri y y y) (tri z z z) W) :=
  (Jheld_letter_F_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y in
/-- the cube law: the cube image of the fold tie `XY ~ ZX` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_F_XY_ZX (W : Word) :
    R (tri (tri x x x) (tri y y y) W)
      (tri (tri z z z) (tri x x x) W) :=
  (Jheld_letter_F_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z in
/-- the cube law: the cube image of the fold tie `YZ ~ ZX` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_F_YZ_ZX (W : Word) :
    R (tri (tri y y y) (tri z z z) W)
      (tri (tri z z z) (tri x x x) W) :=
  (Jheld_letter_F_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XX ~ YY` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_B_XX_YY (W : Word) :
    R (tri W (tri x x x) (tri x x x))
      (tri W (tri y y y) (tri y y y)) :=
  (Jheld_letter_B_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XX ~ ZZ` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_B_XX_ZZ (W : Word) :
    R (tri W (tri x x x) (tri x x x))
      (tri W (tri z z z) (tri z z z)) :=
  (Jheld_letter_B_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YY ~ ZZ` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_B_YY_ZZ (W : Word) :
    R (tri W (tri y y y) (tri y y y))
      (tri W (tri z z z) (tri z z z)) :=
  (Jheld_letter_B_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YX ~ XZ` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_B_YX_XZ (W : Word) :
    R (tri W (tri y y y) (tri x x x))
      (tri W (tri x x x) (tri z z z)) :=
  (Jheld_letter_B_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YX ~ ZY` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_B_YX_ZY (W : Word) :
    R (tri W (tri y y y) (tri x x x))
      (tri W (tri z z z) (tri y y y)) :=
  (Jheld_letter_B_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XZ ~ ZY` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_B_XZ_ZY (W : Word) :
    R (tri W (tri x x x) (tri z z z))
      (tri W (tri z z z) (tri y y y)) :=
  (Jheld_letter_B_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XY ~ YZ` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_B_XY_YZ (W : Word) :
    R (tri W (tri x x x) (tri y y y))
      (tri W (tri y y y) (tri z z z)) :=
  (Jheld_letter_B_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XY ~ ZX` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_B_XY_ZX (W : Word) :
    R (tri W (tri x x x) (tri y y y))
      (tri W (tri z z z) (tri x x x)) :=
  (Jheld_letter_B_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YZ ~ ZX` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_letter_B_YZ_ZX (W : Word) :
    R (tri W (tri y y y) (tri z z z))
      (tri W (tri z z z) (tri x x x)) :=
  (Jheld_letter_B_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z in
/-- the cube law: the cube image of the fold tie `XX ~ YY` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_F_XX_YY (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri x x x) (tri x x x) (tri z z z)) W)
      (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x)) W) :=
  (Jheld_merge_F_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y in
/-- the cube law: the cube image of the fold tie `XX ~ ZZ` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_F_XX_ZZ (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri x x x) (tri x x x) (tri z z z)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y)) W) :=
  (Jheld_merge_F_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z in
/-- the cube law: the cube image of the fold tie `YY ~ ZZ` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_F_YY_ZZ (W : Word) :
    R (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y)) W) :=
  (Jheld_merge_F_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz in
/-- the cube law: the cube image of the fold tie `YX ~ XZ` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_F_YX_XZ (W : Word) :
    R (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri x x x) (tri x x x) (tri z z z)) W)
      (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri z z z) (tri z z z) (tri y y y)) W) :=
  (Jheld_merge_F_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the cube law: the cube image of the fold tie `YX ~ ZY` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_F_YX_ZY (W : Word) :
    R (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri x x x) (tri x x x) (tri z z z)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri y y y) (tri y y y) (tri x x x)) W) :=
  (Jheld_merge_F_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz in
/-- the cube law: the cube image of the fold tie `XZ ~ ZY` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_F_XZ_ZY (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri z z z) (tri z z z) (tri y y y)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri y y y) (tri y y y) (tri x x x)) W) :=
  (Jheld_merge_F_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z in
/-- the cube law: the cube image of the fold tie `XY ~ YZ` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_F_XY_YZ (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri x x x)) W)
      (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri y y y)) W) :=
  (Jheld_merge_F_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z in
/-- the cube law: the cube image of the fold tie `XY ~ ZX` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_F_XY_ZX (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri x x x)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri x x x) (tri x x x) (tri z z z)) W) :=
  (Jheld_merge_F_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z in
/-- the cube law: the cube image of the fold tie `YZ ~ ZX` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_F_YZ_ZX (W : Word) :
    R (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri y y y)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri x x x) (tri x x x) (tri z z z)) W) :=
  (Jheld_merge_F_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XX ~ YY` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_B_XX_YY (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri x x x) (tri x x x) (tri z z z)))
      (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x))) :=
  (Jheld_merge_B_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XX ~ ZZ` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_B_XX_ZZ (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri x x x) (tri x x x) (tri z z z)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y))) :=
  (Jheld_merge_B_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YY ~ ZZ` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_B_YY_ZZ (W : Word) :
    R (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y))) :=
  (Jheld_merge_B_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YX ~ XZ` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_B_YX_XZ (W : Word) :
    R (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri x x x) (tri x x x) (tri z z z)))
      (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri z z z) (tri z z z) (tri y y y))) :=
  (Jheld_merge_B_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YX ~ ZY` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_B_YX_ZY (W : Word) :
    R (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri x x x) (tri x x x) (tri z z z)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri y y y) (tri y y y) (tri x x x))) :=
  (Jheld_merge_B_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XZ ~ ZY` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_B_XZ_ZY (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri z z z) (tri z z z) (tri y y y)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri y y y) (tri y y y) (tri x x x))) :=
  (Jheld_merge_B_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XY ~ YZ` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_B_XY_YZ (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri x x x)))
      (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri y y y))) :=
  (Jheld_merge_B_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XY ~ ZX` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_B_XY_ZX (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri x x x)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri x x x) (tri x x x) (tri z z z))) :=
  (Jheld_merge_B_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YZ ~ ZX` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_merge_B_YZ_ZX (W : Word) :
    R (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri y y y)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri x x x) (tri x x x) (tri z z z))) :=
  (Jheld_merge_B_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z in
/-- the cube law: the cube image of the fold tie `XX ~ YY` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_F_XX_YY (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri x x x) (tri x x x) (tri y y y)) W)
      (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x)) W) :=
  (Jheld_mirror_F_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z in
/-- the cube law: the cube image of the fold tie `XX ~ ZZ` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_F_XX_ZZ (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri x x x) (tri x x x) (tri y y y)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z)) W) :=
  (Jheld_mirror_F_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y in
/-- the cube law: the cube image of the fold tie `YY ~ ZZ` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_F_YY_ZZ (W : Word) :
    R (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z)) W) :=
  (Jheld_mirror_F_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy in
/-- the cube law: the cube image of the fold tie `YX ~ XZ` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_F_YX_XZ (W : Word) :
    R (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri x x x) (tri x x x) (tri y y y)) W)
      (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri y y y) (tri y y y) (tri z z z)) W) :=
  (Jheld_mirror_F_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz in
/-- the cube law: the cube image of the fold tie `YX ~ ZY` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_F_YX_ZY (W : Word) :
    R (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri x x x) (tri x x x) (tri y y y)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri z z z) (tri z z z) (tri x x x)) W) :=
  (Jheld_mirror_F_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz in
/-- the cube law: the cube image of the fold tie `XZ ~ ZY` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_F_XZ_ZY (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri y y y) (tri y y y) (tri z z z)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri z z z) (tri z z z) (tri x x x)) W) :=
  (Jheld_mirror_F_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y in
/-- the cube law: the cube image of the fold tie `XY ~ YZ` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_F_XY_YZ (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri x x x)) W)
      (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri y y y) (tri y y y) (tri z z z)) W) :=
  (Jheld_mirror_F_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z in
/-- the cube law: the cube image of the fold tie `XY ~ ZX` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_F_XY_ZX (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri x x x)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri x x x) (tri x x x) (tri y y y)) W) :=
  (Jheld_mirror_F_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z in
/-- the cube law: the cube image of the fold tie `YZ ~ ZX` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_F_YZ_ZX (W : Word) :
    R (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri y y y) (tri y y y) (tri z z z)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri x x x) (tri x x x) (tri y y y)) W) :=
  (Jheld_mirror_F_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XX ~ YY` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_B_XX_YY (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri x x x) (tri x x x) (tri y y y)))
      (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x))) :=
  (Jheld_mirror_B_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XX ~ ZZ` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_B_XX_ZZ (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri x x x) (tri x x x) (tri y y y)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z))) :=
  (Jheld_mirror_B_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YY ~ ZZ` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_B_YY_ZZ (W : Word) :
    R (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z))) :=
  (Jheld_mirror_B_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YX ~ XZ` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_B_YX_XZ (W : Word) :
    R (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri x x x) (tri x x x) (tri y y y)))
      (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri y y y) (tri y y y) (tri z z z))) :=
  (Jheld_mirror_B_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YX ~ ZY` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_B_YX_ZY (W : Word) :
    R (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri x x x) (tri x x x) (tri y y y)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri z z z) (tri z z z) (tri x x x))) :=
  (Jheld_mirror_B_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XZ ~ ZY` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_B_XZ_ZY (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri y y y) (tri y y y) (tri z z z)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri z z z) (tri z z z) (tri x x x))) :=
  (Jheld_mirror_B_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XY ~ YZ` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_B_XY_YZ (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri x x x)))
      (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri y y y) (tri y y y) (tri z z z))) :=
  (Jheld_mirror_B_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `XY ~ ZX` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_B_XY_ZX (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri x x x)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri x x x) (tri x x x) (tri y y y))) :=
  (Jheld_mirror_B_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the cube law: the cube image of the fold tie `YZ ~ ZX` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_q6_mirror_B_YZ_ZX (W : Word) :
    R (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri y y y) (tri y y y) (tri z z z)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri x x x) (tri x x x) (tri y y y))) :=
  (Jheld_mirror_B_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_yz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the cross tie `XX ~ YZ` at the merge frame, in front of every word, read at the frame of the cubes: two letters tie (`Jcross_merge_F_XX_YZ` read at that frame, then C1) -/
theorem q6_cubeframe_merge_F_XX_YZ (hypc : ∀ (w : Word), R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri x x x) (tri x x x) (tri z z z)) w) (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri y y y)) w)) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_merge_F_XX_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (pbB3_y tie_refl tie_meet tie_N12_y tie_N23_y tie_pbB_y) (hypc (tri y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the cross tie `YY ~ ZX` at the merge frame, in front of every word, read at the frame of the cubes: two letters tie (`Jcross_merge_F_YY_ZX` read at that frame, then C1) -/
theorem q6_cubeframe_merge_F_YY_ZX (hypc : ∀ (w : Word), R (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x)) w) (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri x x x) (tri x x x) (tri z z z)) w)) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_merge_F_YY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the cross tie `ZZ ~ XY` at the merge frame, in front of every word, read at the frame of the cubes: two letters tie (`Jcross_merge_F_ZZ_XY` read at that frame, then C1) -/
theorem q6_cubeframe_merge_F_ZZ_XY (hypc : ∀ (w : Word), R (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y)) w) (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri x x x)) w)) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_merge_F_ZZ_XY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the cross tie `XX ~ YZ` at the merge frame, behind every word, read at the frame of the cubes: two letters tie (`Jcross_merge_B_XX_YZ` read at that frame, then C1) -/
theorem q6_cubeframe_merge_B_XX_YZ (hypc : ∀ (w : Word), R (tri w (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri x x x) (tri x x x) (tri z z z))) (tri w (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri y y y)))) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_merge_B_XX_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the cross tie `YY ~ ZX` at the merge frame, behind every word, read at the frame of the cubes: two letters tie (`Jcross_merge_B_YY_ZX` read at that frame, then C1) -/
theorem q6_cubeframe_merge_B_YY_ZX (hypc : ∀ (w : Word), R (tri w (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x))) (tri w (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri x x x) (tri x x x) (tri z z z)))) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_merge_B_YY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the cross tie `ZZ ~ XY` at the merge frame, behind every word, read at the frame of the cubes: two letters tie (`Jcross_merge_B_ZZ_XY` read at that frame, then C1) -/
theorem q6_cubeframe_merge_B_ZZ_XY (hypc : ∀ (w : Word), R (tri w (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y))) (tri w (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri x x x)))) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_merge_B_ZZ_XY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the cross tie `XX ~ YZ` at the mirror frame, in front of every word, read at the frame of the cubes: two letters tie (`Jcross_mirror_F_XX_YZ` read at that frame, then C1) -/
theorem q6_cubeframe_mirror_F_XX_YZ (hypc : ∀ (w : Word), R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri x x x) (tri x x x) (tri y y y)) w) (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri y y y) (tri y y y) (tri z z z)) w)) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_mirror_F_XX_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the cross tie `YY ~ ZX` at the mirror frame, in front of every word, read at the frame of the cubes: two letters tie (`Jcross_mirror_F_YY_ZX` read at that frame, then C1) -/
theorem q6_cubeframe_mirror_F_YY_ZX (hypc : ∀ (w : Word), R (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x)) w) (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri x x x) (tri x x x) (tri y y y)) w)) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_mirror_F_YY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the cross tie `ZZ ~ XY` at the mirror frame, in front of every word, read at the frame of the cubes: two letters tie (`Jcross_mirror_F_ZZ_XY` read at that frame, then C1) -/
theorem q6_cubeframe_mirror_F_ZZ_XY (hypc : ∀ (w : Word), R (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z)) w) (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri x x x)) w)) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_mirror_F_ZZ_XY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law with the cross tie `XX ~ YZ` at the mirror frame, behind every word, read at the frame of the cubes: two letters tie (`Jcross_mirror_B_XX_YZ` read at that frame, then C1) -/
theorem q6_cubeframe_mirror_B_XX_YZ (hypc : ∀ (w : Word), R (tri w (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri x x x) (tri x x x) (tri y y y))) (tri w (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri y y y) (tri y y y) (tri z z z)))) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_mirror_B_XX_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the cross tie `YY ~ ZX` at the mirror frame, behind every word, read at the frame of the cubes: two letters tie (`Jcross_mirror_B_YY_ZX` read at that frame, then C1) -/
theorem q6_cubeframe_mirror_B_YY_ZX (hypc : ∀ (w : Word), R (tri w (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x))) (tri w (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri x x x) (tri x x x) (tri y y y)))) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_mirror_B_YY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (cubeTF_q6_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the cross tie `ZZ ~ XY` at the mirror frame, behind every word, read at the frame of the cubes: two letters tie (`Jcross_mirror_B_ZZ_XY` read at that frame, then C1) -/
theorem q6_cubeframe_mirror_B_ZZ_XY (hypc : ∀ (w : Word), R (tri w (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z))) (tri w (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri x x x)))) :
    R x
      y :=
  (q6_c1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_x tie_pbB_x (Jcross_mirror_B_ZZ_XY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_xy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) (colour_F_xz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz) (cubeTF_q6_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx) (cubeTF_q6_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx) (cubeTF_q6_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy) (cubeTF_q6_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy) (cubeTF_q6_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) (hypc (tri y y y))))

end q6

/-! ## The twin -/

section tw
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
  (tie_TF_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri z z (tri z x w)))
  (tie_TF_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri y y (tri y x w)))
  (tie_TF_yxxx : ∀ (w : Word), R (tri y x (tri x x w)) (tri z z (tri z y w)))
  (tie_TF_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri x x (tri x y w)))
  (tie_TF_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri y y (tri y z w)))
  (tie_TF_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri x x (tri x z w)))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)
  (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (tri u x x) (tri v x x) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)
  (tie_pbB_z : ∀ {u v : Word}, R (tri u z z) (tri v z z) → R u v)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz in
/-- the twin: the cube `yyy` carried across the cube `xxx`, `yyyxxx.W ~ xxxzzz.W` -/
theorem cube1_tw_yx (W : Word) :
    R (tri y y (tri y x (tri x x W)))
      (tri x x (tri x z (tri z z W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_xzzz (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x z z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_TF_xyyy x)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y x W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_xzzz W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz in
/-- the twin: the cube `yyy` carried across the cube `xxx`, `yyyxxx.W ~ zzzyyy.W` -/
theorem cube2_tw_yx (W : Word) :
    R (tri y y (tri y x (tri x x W)))
      (tri z z (tri z y (tri y y W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_yxxx W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z y) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_TF_yzzz y) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y x x y W)))))
    (tie_TF_yxxx (tri y y W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz in
/-- the twin: the cube `zzz` carried across the cube `xxx`, `zzzxxx.W ~ xxxyyy.W` -/
theorem cube1_tw_zx (W : Word) :
    R (tri z z (tri z x (tri x x W)))
      (tri x x (tri x y (tri y y W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_xyyy (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x y y x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_TF_xzzz x)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z x W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_xyyy W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy in
/-- the twin: the cube `zzz` carried across the cube `xxx`, `zzzxxx.W ~ yyyzzz.W` -/
theorem cube2_tw_zx (W : Word) :
    R (tri z z (tri z x (tri x x W)))
      (tri y y (tri y z (tri z z W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_zxxx W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_TF_zyyy z) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z x x z W)))))
    (tie_TF_zxxx (tri z z W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz in
/-- the twin: the cube `xxx` carried across the cube `yyy`, `xxxyyy.W ~ yyyzzz.W` -/
theorem cube1_tw_xy (W : Word) :
    R (tri x x (tri x y (tri y y W)))
      (tri y y (tri y z (tri z z W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yzzz (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y z z y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_TF_yxxx y)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x y W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_yzzz W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz in
/-- the twin: the cube `xxx` carried across the cube `yyy`, `xxxyyy.W ~ zzzxxx.W` -/
theorem cube2_tw_xy (W : Word) :
    R (tri x x (tri x y (tri y y W)))
      (tri z z (tri z x (tri x x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_xyyy W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_TF_xzzz x) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x y y x W)))))
    (tie_TF_xyyy (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz in
/-- the twin: the cube `zzz` carried across the cube `yyy`, `zzzyyy.W ~ yyyxxx.W` -/
theorem cube1_tw_zy (W : Word) :
    R (tri z z (tri z y (tri y y W)))
      (tri y y (tri y x (tri x x W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y x x y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_TF_yzzz y)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z y) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z y W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_yxxx W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy in
/-- the twin: the cube `zzz` carried across the cube `yyy`, `zzzyyy.W ~ xxxzzz.W` -/
theorem cube2_tw_zy (W : Word) :
    R (tri z z (tri z y (tri y y W)))
      (tri x x (tri x z (tri z z W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_zyyy W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x z) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_TF_zxxx z) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z y y z W)))))
    (tie_TF_zyyy (tri z z W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy in
/-- the twin: the cube `xxx` carried across the cube `zzz`, `xxxzzz.W ~ zzzyyy.W` -/
theorem cube1_tw_xz (W : Word) :
    R (tri x x (tri x z (tri z z W)))
      (tri z z (tri z y (tri y y W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z y y z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_TF_zxxx z)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x z) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x z W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_zyyy W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz in
/-- the twin: the cube `xxx` carried across the cube `zzz`, `xxxzzz.W ~ yyyxxx.W` -/
theorem cube2_tw_xz (W : Word) :
    R (tri x x (tri x z (tri z z W)))
      (tri y y (tri y x (tri x x W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_xzzz W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y x W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_TF_xyyy x) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x z z x W)))))
    (tie_TF_xzzz (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy in
/-- the twin: the cube `yyy` carried across the cube `zzz`, `yyyzzz.W ~ zzzxxx.W` -/
theorem cube1_tw_yz (W : Word) :
    R (tri y y (tri y z (tri z z W)))
      (tri z z (tri z x (tri x x W))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zxxx (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z x x z W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_TF_zyyy z)) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y z W)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_zxxx W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz in
/-- the twin: the cube `yyy` carried across the cube `zzz`, `yyyzzz.W ~ xxxyyy.W` -/
theorem cube2_tw_yz (W : Word) :
    R (tri y y (tri y z (tri z z W)))
      (tri x x (tri x y (tri y y W))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_TF_yzzz W))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x y W))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_TF_yxxx y) (tie_refl W))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y z z y W)))))
    (tie_TF_yzzz (tri y y W))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz in
/-- the twin, at the frame of its cubes: the cube clause `yxxx.W ~ xxxz.W` with every letter its cube -/
theorem cubeF_tw_yxxx (W : Word) :
    R (tri (tri y y y) (tri x x x) (tri (tri x x x) (tri x x x) W))
      (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri z z z) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x x) (tri x x (tri x x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_x y x x (tri x x (tri x x (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube1_tw_yx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz (tri x x (tri x x (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z x (tri x x x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x (tri x x x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (cube1_tw_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz x) (tie_refl (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x y (tri y y x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y (tri y y x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube1_tw_yx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z x z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) (tri x x (tri x z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x (tri x z (tri z z W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz in
/-- the twin, at the frame of its cubes: the cube clause `zxxx.W ~ xxxy.W` with every letter its cube -/
theorem cubeF_tw_zxxx (W : Word) :
    R (tri (tri z z z) (tri x x x) (tri (tri x x x) (tri x x x) W))
      (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri y y y) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri x x x) (tri x x (tri x x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_x z x x (tri x x (tri x x (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube1_tw_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz (tri x x (tri x x (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x (tri x x x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x (tri x x x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (cube1_tw_yx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz x) (tie_refl (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x z (tri z z x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z (tri z z x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_z z z x (tri x x W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube1_tw_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y x y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) (tri x x (tri x y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x (tri x y (tri y y W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz in
/-- the twin, at the frame of its cubes: the cube clause `xyyy.W ~ yyyz.W` with every letter its cube -/
theorem cubeF_tw_xyyy (W : Word) :
    R (tri (tri x x x) (tri y y y) (tri (tri y y y) (tri y y y) W))
      (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri z z z) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y y) (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_y x y y (tri y y (tri y y (tri y y W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube1_tw_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz (tri y y (tri y y (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z (tri z y (tri y y y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y (tri y y y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (cube1_tw_zy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz y) (tie_refl (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y (tri y x (tri x x y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x (tri x x y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube1_tw_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z y z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) (tri y y (tri y z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y (tri y z (tri z z W))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz in
/-- the twin, at the frame of its cubes: the cube clause `zyyy.W ~ yyyx.W` with every letter its cube -/
theorem cubeF_tw_zyyy (W : Word) :
    R (tri (tri z z z) (tri y y y) (tri (tri y y y) (tri y y y) W))
      (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri x x x) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri y y y) (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_y z y y (tri y y (tri y y (tri y y W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube1_tw_zy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz (tri y y (tri y y (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x (tri x y (tri y y y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y (tri y y y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (cube1_tw_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz y) (tie_refl (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y (tri y z (tri z z y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z (tri z z y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y y W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube1_tw_zy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x y x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) (tri y y (tri y x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y (tri y x (tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy in
/-- the twin, at the frame of its cubes: the cube clause `xzzz.W ~ zzzy.W` with every letter its cube -/
theorem cubeF_tw_xzzz (W : Word) :
    R (tri (tri x x x) (tri z z z) (tri (tri z z z) (tri z z z) W))
      (tri (tri z z z) (tri z z z) (tri (tri z z z) (tri y y y) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z z) (tri z z (tri z z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_z x z z (tri z z (tri z z (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube1_tw_xz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy (tri z z (tri z z (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri y y (tri y z (tri z z z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z (tri z z z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z z)) (cube1_tw_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy z) (tie_refl (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z (tri z x (tri x x z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x (tri x x z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube1_tw_xz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y z y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) (tri z z (tri z y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z (tri z y (tri y y W))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy in
/-- the twin, at the frame of its cubes: the cube clause `yzzz.W ~ zzzx.W` with every letter its cube -/
theorem cubeF_tw_yzzz (W : Word) :
    R (tri (tri y y y) (tri z z z) (tri (tri z z z) (tri z z z) W))
      (tri (tri z z z) (tri z z z) (tri (tri z z z) (tri x x x) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z z) (tri z z (tri z z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_z y z z (tri z z (tri z z (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube1_tw_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy (tri z z (tri z z (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri x x (tri x z (tri z z z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z (tri z z z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z z)) (cube1_tw_xz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy z) (tie_refl (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z (tri z y (tri y y z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y (tri y y z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z z W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube1_tw_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x z x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) (tri z z (tri z x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z (tri z x (tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz in
/-- the twin, at the frame of its cubes: the twin clause `xyyy.W ~ zzzx.W` with every letter its cube -/
theorem cubeTF_tw_xyyy (W : Word) :
    R (tri (tri x x x) (tri y y y) (tri (tri y y y) (tri y y y) W))
      (tri (tri z z z) (tri z z z) (tri (tri z z z) (tri x x x) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y y) (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_y x y y (tri y y (tri y y (tri y y W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_tw_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz (tri y y (tri y y (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri x x (tri x y (tri y y y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y (tri y y y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z z)) (cube2_tw_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz y) (tie_refl (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z (tri z x (tri x x y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x (tri x x y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_tw_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x z x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) (tri z z (tri z x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z (tri z x (tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz in
/-- the twin, at the frame of its cubes: the twin clause `xzzz.W ~ yyyx.W` with every letter its cube -/
theorem cubeTF_tw_xzzz (W : Word) :
    R (tri (tri x x x) (tri z z z) (tri (tri z z z) (tri z z z) W))
      (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri x x x) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z z) (tri z z (tri z z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_z x z z (tri z z (tri z z (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_tw_xz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz (tri z z (tri z z (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x (tri x z (tri z z z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z (tri z z z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (cube2_tw_xz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz z) (tie_refl (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y (tri y x (tri x x z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x (tri x x z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_tw_xz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x y x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) (tri y y (tri y x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y (tri y x (tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz in
/-- the twin, at the frame of its cubes: the twin clause `yxxx.W ~ zzzy.W` with every letter its cube -/
theorem cubeTF_tw_yxxx (W : Word) :
    R (tri (tri y y y) (tri x x x) (tri (tri x x x) (tri x x x) W))
      (tri (tri z z z) (tri z z z) (tri (tri z z z) (tri y y y) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x x) (tri x x (tri x x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_x y x x (tri x x (tri x x (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_tw_yx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz (tri x x (tri x x (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri y y (tri y x (tri x x x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x (tri x x x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z z)) (cube2_tw_yx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz x) (tie_refl (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z (tri z y (tri y y x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y (tri y y x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x x W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_tw_yx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y z y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) (tri z z (tri z y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z (tri z y (tri y y W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz in
/-- the twin, at the frame of its cubes: the twin clause `yzzz.W ~ xxxy.W` with every letter its cube -/
theorem cubeTF_tw_yzzz (W : Word) :
    R (tri (tri y y y) (tri z z z) (tri (tri z z z) (tri z z z) W))
      (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri y y y) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z z z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z z) (tri z z (tri z z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_z y z z (tri z z (tri z z (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_tw_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz (tri z z (tri z z (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y z (tri z z z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z (tri z z z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (cube2_tw_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz z) (tie_refl (tri z z W)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x y (tri y y z))) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y (tri y y z)) (tri z z W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri z z W))
    (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z z W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_tw_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y x y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) (tri x x (tri x y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x (tri x y (tri y y W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy in
/-- the twin, at the frame of its cubes: the twin clause `zxxx.W ~ yyyz.W` with every letter its cube -/
theorem cubeTF_tw_zxxx (W : Word) :
    R (tri (tri z z z) (tri x x x) (tri (tri x x x) (tri x x x) W))
      (tri (tri y y y) (tri y y y) (tri (tri y y y) (tri z z z) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) W)
    (tie_push tie_refl tie_cong (tie_N23_x x x x W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri x x x) (tri x x (tri x x (tri x x W))))
    (tie_push tie_refl tie_cong (tie_N23_x z x x (tri x x (tri x x (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_tw_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy (tri x x (tri x x (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z (tri z x (tri x x x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x (tri x x x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (cube2_tw_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy x) (tie_refl (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y (tri y z (tri z z x))) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z (tri z z x)) (tri x x W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x W))
    (tie_push tie_refl tie_cong (tie_N23_z z z x (tri x x W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_tw_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z y z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) (tri y y (tri y z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y (tri y z (tri z z W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy in
/-- the twin, at the frame of its cubes: the twin clause `zyyy.W ~ xxxz.W` with every letter its cube -/
theorem cubeTF_tw_zyyy (W : Word) :
    R (tri (tri z z z) (tri y y y) (tri (tri y y y) (tri y y y) W))
      (tri (tri x x x) (tri x x x) (tri (tri x x x) (tri z z z) W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y y y) W)
    (tie_push tie_refl tie_cong (tie_N23_y y y y W))))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z (tri y y y) (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_N23_y z y y (tri y y (tri y y (tri y y W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (cube2_tw_zy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy (tri y y (tri y y (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y (tri y y y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y (tri y y y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (cube2_tw_zy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy y) (tie_refl (tri y y W)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x z (tri z z y))) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z (tri z z y)) (tri y y W))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z y) (tri y y W))
    (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y y W))))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (cube2_tw_zy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy W))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z z) W)
    (tie_push tie_refl tie_cong (tie_N23_z x z z W))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x x) (tri x x (tri x z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x (tri x z (tri z z W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_z in
/-- the twin: the cube image of the fold tie `XX ~ YY` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_F_XX_YY (W : Word) :
    R (tri (tri x x x) (tri x x x) W)
      (tri (tri y y y) (tri y y y) W) :=
  (Jheld_letter_F_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_y in
/-- the twin: the cube image of the fold tie `XX ~ ZZ` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_F_XX_ZZ (W : Word) :
    R (tri (tri x x x) (tri x x x) W)
      (tri (tri z z z) (tri z z z) W) :=
  (Jheld_letter_F_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x in
/-- the twin: the cube image of the fold tie `YY ~ ZZ` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_F_YY_ZZ (W : Word) :
    R (tri (tri y y y) (tri y y y) W)
      (tri (tri z z z) (tri z z z) W) :=
  (Jheld_letter_F_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- the twin: the cube image of the fold tie `YX ~ XZ` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_F_YX_XZ (W : Word) :
    R (tri (tri y y y) (tri x x x) W)
      (tri (tri x x x) (tri z z z) W) :=
  (Jheld_letter_F_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbF_z in
/-- the twin: the cube image of the fold tie `YX ~ ZY` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_F_YX_ZY (W : Word) :
    R (tri (tri y y y) (tri x x x) W)
      (tri (tri z z z) (tri y y y) W) :=
  (Jheld_letter_F_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_x tie_pbF_y in
/-- the twin: the cube image of the fold tie `XZ ~ ZY` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_F_XZ_ZY (W : Word) :
    R (tri (tri x x x) (tri z z z) W)
      (tri (tri z z z) (tri y y y) W) :=
  (Jheld_letter_F_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- the twin: the cube image of the fold tie `XY ~ YZ` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_F_XY_YZ (W : Word) :
    R (tri (tri x x x) (tri y y y) W)
      (tri (tri y y y) (tri z z z) W) :=
  (Jheld_letter_F_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_x tie_pbF_y in
/-- the twin: the cube image of the fold tie `XY ~ ZX` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_F_XY_ZX (W : Word) :
    R (tri (tri x x x) (tri y y y) W)
      (tri (tri z z z) (tri x x x) W) :=
  (Jheld_letter_F_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbF_z in
/-- the twin: the cube image of the fold tie `YZ ~ ZX` at the letters frame, in front of every word, a tie of the law (`Jheld_letter_F_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_F_YZ_ZX (W : Word) :
    R (tri (tri y y y) (tri z z z) W)
      (tri (tri z z z) (tri x x x) W) :=
  (Jheld_letter_F_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `XX ~ YY` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_B_XX_YY (W : Word) :
    R (tri W (tri x x x) (tri x x x))
      (tri W (tri y y y) (tri y y y)) :=
  (Jheld_letter_B_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_y tie_pbB_x in
/-- the twin: the cube image of the fold tie `XX ~ ZZ` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_B_XX_ZZ (W : Word) :
    R (tri W (tri x x x) (tri x x x))
      (tri W (tri z z z) (tri z z z)) :=
  (Jheld_letter_B_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbB_x in
/-- the twin: the cube image of the fold tie `YY ~ ZZ` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_B_YY_ZZ (W : Word) :
    R (tri W (tri y y y) (tri y y y))
      (tri W (tri z z z) (tri z z z)) :=
  (Jheld_letter_B_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_y tie_pbB_x in
/-- the twin: the cube image of the fold tie `YX ~ XZ` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_B_YX_XZ (W : Word) :
    R (tri W (tri y y y) (tri x x x))
      (tri W (tri x x x) (tri z z z)) :=
  (Jheld_letter_B_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `YX ~ ZY` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_B_YX_ZY (W : Word) :
    R (tri W (tri y y y) (tri x x x))
      (tri W (tri z z z) (tri y y y)) :=
  (Jheld_letter_B_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `XZ ~ ZY` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_B_XZ_ZY (W : Word) :
    R (tri W (tri x x x) (tri z z z))
      (tri W (tri z z z) (tri y y y)) :=
  (Jheld_letter_B_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `XY ~ YZ` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_B_XY_YZ (W : Word) :
    R (tri W (tri x x x) (tri y y y))
      (tri W (tri y y y) (tri z z z)) :=
  (Jheld_letter_B_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `XY ~ ZX` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_B_XY_ZX (W : Word) :
    R (tri W (tri x x x) (tri y y y))
      (tri W (tri z z z) (tri x x x)) :=
  (Jheld_letter_B_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbB_x in
/-- the twin: the cube image of the fold tie `YZ ~ ZX` at the letters frame, behind every word, a tie of the law (`Jheld_letter_B_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_letter_B_YZ_ZX (W : Word) :
    R (tri W (tri y y y) (tri z z z))
      (tri W (tri z z z) (tri x x x)) :=
  (Jheld_letter_B_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbF_z in
/-- the twin: the cube image of the fold tie `XX ~ YY` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_F_XX_YY (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri x x x) (tri x x x) (tri z z z)) W)
      (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x)) W) :=
  (Jheld_merge_F_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y in
/-- the twin: the cube image of the fold tie `XX ~ ZZ` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_F_XX_ZZ (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri x x x) (tri x x x) (tri z z z)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y)) W) :=
  (Jheld_merge_F_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- the twin: the cube image of the fold tie `YY ~ ZZ` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_F_YY_ZZ (W : Word) :
    R (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y)) W) :=
  (Jheld_merge_F_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy in
/-- the twin: the cube image of the fold tie `YX ~ XZ` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_F_YX_XZ (W : Word) :
    R (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri x x x) (tri x x x) (tri z z z)) W)
      (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri z z z) (tri z z z) (tri y y y)) W) :=
  (Jheld_merge_F_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz in
/-- the twin: the cube image of the fold tie `YX ~ ZY` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_F_YX_ZY (W : Word) :
    R (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri x x x) (tri x x x) (tri z z z)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri y y y) (tri y y y) (tri x x x)) W) :=
  (Jheld_merge_F_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (cubeF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy in
/-- the twin: the cube image of the fold tie `XZ ~ ZY` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_F_XZ_ZY (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri z z z) (tri z z z) (tri y y y)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri y y y) (tri y y y) (tri x x x)) W) :=
  (Jheld_merge_F_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbF_z in
/-- the twin: the cube image of the fold tie `XY ~ YZ` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_F_XY_YZ (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri x x x)) W)
      (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri y y y)) W) :=
  (Jheld_merge_F_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbF_z in
/-- the twin: the cube image of the fold tie `XY ~ ZX` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_F_XY_ZX (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri x x x)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri x x x) (tri x x x) (tri z z z)) W) :=
  (Jheld_merge_F_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- the twin: the cube image of the fold tie `YZ ~ ZX` at the merge frame, in front of every word, a tie of the law (`Jheld_merge_F_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_F_YZ_ZX (W : Word) :
    R (tri (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri y y y)) W)
      (tri (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri x x x) (tri x x x) (tri z z z)) W) :=
  (Jheld_merge_F_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `XX ~ YY` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_B_XX_YY (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri x x x) (tri x x x) (tri z z z)))
      (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x))) :=
  (Jheld_merge_B_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the twin: the cube image of the fold tie `XX ~ ZZ` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_B_XX_ZZ (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri x x x) (tri x x x) (tri z z z)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y))) :=
  (Jheld_merge_B_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `YY ~ ZZ` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_B_YY_ZZ (W : Word) :
    R (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y))) :=
  (Jheld_merge_B_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbB_x in
/-- the twin: the cube image of the fold tie `YX ~ XZ` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_B_YX_XZ (W : Word) :
    R (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri x x x) (tri x x x) (tri z z z)))
      (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri z z z) (tri z z z) (tri y y y))) :=
  (Jheld_merge_B_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbB_x in
/-- the twin: the cube image of the fold tie `YX ~ ZY` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_B_YX_ZY (W : Word) :
    R (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri x x x) (tri x x x) (tri z z z)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri y y y) (tri y y y) (tri x x x))) :=
  (Jheld_merge_B_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbB_x in
/-- the twin: the cube image of the fold tie `XZ ~ ZY` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_B_XZ_ZY (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri z z z) (tri z z z) (tri y y y)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri y y y) (tri y y y) (tri x x x))) :=
  (Jheld_merge_B_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `XY ~ YZ` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_B_XY_YZ (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri x x x)))
      (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri y y y))) :=
  (Jheld_merge_B_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `XY ~ ZX` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_B_XY_ZX (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri x x x)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri x x x) (tri x x x) (tri z z z))) :=
  (Jheld_merge_B_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `YZ ~ ZX` at the merge frame, behind every word, a tie of the law (`Jheld_merge_B_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_merge_B_YZ_ZX (W : Word) :
    R (tri W (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri y y y)))
      (tri W (tri (tri z z z) (tri z z z) (tri y y y)) (tri (tri x x x) (tri x x x) (tri z z z))) :=
  (Jheld_merge_B_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbF_z in
/-- the twin: the cube image of the fold tie `XX ~ YY` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_F_XX_YY (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri x x x) (tri x x x) (tri y y y)) W)
      (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x)) W) :=
  (Jheld_mirror_F_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- the twin: the cube image of the fold tie `XX ~ ZZ` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_F_XX_ZZ (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri x x x) (tri x x x) (tri y y y)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z)) W) :=
  (Jheld_mirror_F_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y in
/-- the twin: the cube image of the fold tie `YY ~ ZZ` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_F_YY_ZZ (W : Word) :
    R (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z)) W) :=
  (Jheld_mirror_F_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz in
/-- the twin: the cube image of the fold tie `YX ~ XZ` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_F_YX_XZ (W : Word) :
    R (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri x x x) (tri x x x) (tri y y y)) W)
      (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri y y y) (tri y y y) (tri z z z)) W) :=
  (Jheld_mirror_F_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy in
/-- the twin: the cube image of the fold tie `YX ~ ZY` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_F_YX_ZY (W : Word) :
    R (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri x x x) (tri x x x) (tri y y y)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri z z z) (tri z z z) (tri x x x)) W) :=
  (Jheld_mirror_F_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy in
/-- the twin: the cube image of the fold tie `XZ ~ ZY` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_F_XZ_ZY (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri y y y) (tri y y y) (tri z z z)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri z z z) (tri z z z) (tri x x x)) W) :=
  (Jheld_mirror_F_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y in
/-- the twin: the cube image of the fold tie `XY ~ YZ` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_F_XY_YZ (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri x x x)) W)
      (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri y y y) (tri y y y) (tri z z z)) W) :=
  (Jheld_mirror_F_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- the twin: the cube image of the fold tie `XY ~ ZX` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_F_XY_ZX (W : Word) :
    R (tri (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri x x x)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri x x x) (tri x x x) (tri y y y)) W) :=
  (Jheld_mirror_F_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- the twin: the cube image of the fold tie `YZ ~ ZX` at the mirror frame, in front of every word, a tie of the law (`Jheld_mirror_F_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_F_YZ_ZX (W : Word) :
    R (tri (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri y y y) (tri y y y) (tri z z z)) W)
      (tri (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri x x x) (tri x x x) (tri y y y)) W) :=
  (Jheld_mirror_F_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `XX ~ YY` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_XX_YY` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_B_XX_YY (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri x x x) (tri x x x) (tri y y y)))
      (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x))) :=
  (Jheld_mirror_B_XX_YY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `XX ~ ZZ` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_XX_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_B_XX_ZZ (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri x x x) (tri x x x) (tri y y y)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z))) :=
  (Jheld_mirror_B_XX_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the twin: the cube image of the fold tie `YY ~ ZZ` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_YY_ZZ` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_B_YY_ZZ (W : Word) :
    R (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z))) :=
  (Jheld_mirror_B_YY_ZZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbB_x in
/-- the twin: the cube image of the fold tie `YX ~ XZ` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_YX_XZ` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_B_YX_XZ (W : Word) :
    R (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri x x x) (tri x x x) (tri y y y)))
      (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri y y y) (tri y y y) (tri z z z))) :=
  (Jheld_mirror_B_YX_XZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbB_x in
/-- the twin: the cube image of the fold tie `YX ~ ZY` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_YX_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_B_YX_ZY (W : Word) :
    R (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri x x x) (tri x x x) (tri y y y)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri z z z) (tri z z z) (tri x x x))) :=
  (Jheld_mirror_B_YX_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbB_x in
/-- the twin: the cube image of the fold tie `XZ ~ ZY` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_XZ_ZY` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_B_XZ_ZY (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri y y y) (tri y y y) (tri z z z)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri z z z) (tri z z z) (tri x x x))) :=
  (Jheld_mirror_B_XZ_ZY (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the twin: the cube image of the fold tie `XY ~ YZ` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_XY_YZ` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_B_XY_YZ (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri x x x)))
      (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri y y y) (tri y y y) (tri z z z))) :=
  (Jheld_mirror_B_XY_YZ (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_xyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_xzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `XY ~ ZX` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_XY_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_B_XY_ZX (W : Word) :
    R (tri W (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri x x x)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri x x x) (tri x x x) (tri y y y))) :=
  (Jheld_mirror_B_XY_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the twin: the cube image of the fold tie `YZ ~ ZX` at the mirror frame, behind every word, a tie of the law (`Jheld_mirror_B_YZ_ZX` read at the frame of the cubes) -/
theorem cubeheld_tw_mirror_B_YZ_ZX (W : Word) :
    R (tri W (tri (tri z z z) (tri z z z) (tri x x x)) (tri (tri y y y) (tri y y y) (tri z z z)))
      (tri W (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri x x x) (tri x x x) (tri y y y))) :=
  (Jheld_mirror_B_YZ_ZX (x := (tri x x x)) (y := (tri y y y)) (z := (tri z z z)) tie_refl tie_meet tie_cong (colour_N12_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N12_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N12_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (cubeF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz) (cubeF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_yzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz) (cubeTF_tw_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (cubeTF_tw_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_TF_zyyy) (pbF3_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x) (pbF3_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z) (pbB3_x tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x) W)

end tw

end Tristar3
