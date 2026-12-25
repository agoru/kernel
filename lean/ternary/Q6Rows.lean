module

prelude
public import Q6

/-!
# The rows of the cube law, closed ties

Closed ties in every context (a word `W` after an even count of letters, two words `P W` after an odd one),
each written as a chain of cube steps and square steps. At the square law two links of the square are rules of
`Prelude3` and its other links theorems of `Q6`; at the pull law all are theorems of `Q6`.

* **The twist**: a cube `aaa` carries a word `u` of the place row (the nine `aab`, `aba`, `abb` with `ab` one of `xy`,
  `yz`, `zx`, and the nine' with `ab` one of `yx`, `zy`, `xz`) across it, each letter turned by the duality in which
  `a` is self-dual: `aaa.u ~ u'.aaa`, the nine and the nine' exchanged.
* **The turn** `T = xxx.yyy` moves `x` to `y`, `y` to `z`, `z` to `x`, letter by letter and on the place row; its
  mirror `T' = yyy.xxx` moves them back.
* **The closings**: the square is central, `a^6.c ~ c.a^6` for each letter `a` and each other letter `c`;
  `T.T.T ~ xxxxxx.yyyyyy.zzzzzz` by cube steps alone, `~ x^18` with the square; `T.T' ~ T'.T ~ x^12`; `T.T ~ x^6.T'`
  and `T'.T' ~ x^6.T`.
* **The hub ties at count 6**: words of count 6, each tied by its chain to `x^6`, `T` or `T'`. Each tie says that
  pair holds, and no more: no statement here says the list is a whole class.

That the three are apart is proved in the bridge (`Path3`). Which words are tied to them, and that no other
word is, was read on strings by the generator that found these chains, outside Lean,
not here.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (Word.tri (Word.tri a b x) d e) (Word.tri a (Word.tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (Word.tri (Word.tri a b y) d e) (Word.tri a (Word.tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (Word.tri (Word.tri a b z) d e) (Word.tri a (Word.tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (Word.tri a (Word.tri b x d) e) (Word.tri a b (Word.tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (Word.tri a (Word.tri b y d) e) (Word.tri a b (Word.tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (Word.tri a (Word.tri b z d) e) (Word.tri a b (Word.tri z d e)))
  (tie_F_yxxx : ∀ (w : Word), R (Word.tri y x (Word.tri x x w)) (Word.tri x x (Word.tri x z w)))
  (tie_F_zxxx : ∀ (w : Word), R (Word.tri z x (Word.tri x x w)) (Word.tri x x (Word.tri x y w)))
  (tie_F_xyyy : ∀ (w : Word), R (Word.tri x y (Word.tri y y w)) (Word.tri y y (Word.tri y z w)))
  (tie_F_zyyy : ∀ (w : Word), R (Word.tri z y (Word.tri y y w)) (Word.tri y y (Word.tri y x w)))
  (tie_F_xzzz : ∀ (w : Word), R (Word.tri x z (Word.tri z z w)) (Word.tri z z (Word.tri z y w)))
  (tie_F_yzzz : ∀ (w : Word), R (Word.tri y z (Word.tri z z w)) (Word.tri z z (Word.tri z x w)))
  (tie_pbF_x : ∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v)
  (tie_pbF_y : ∀ {u v : Word}, R (Word.tri y y u) (Word.tri y y v) → R u v)
  (tie_pbF_z : ∀ {u v : Word}, R (Word.tri z z u) (Word.tri z z v) → R u v)
  (tie_pbB_x : ∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (Word.tri u y y) (Word.tri v y y) → R u v)
  (tie_pbB_z : ∀ {u v : Word}, R (Word.tri u z z) (Word.tri v z z) → R u v)

/-! ## The twist: a cube carries a word of the place row across it, each letter turned by the cube's duality -/

include tie_refl tie_meet tie_cong tie_F_zxxx in
/-- `xxx.xxy ~ xxz.xxx` -/
theorem twist_x_xxy (W : Word) :
    R (Word.tri x x (Word.tri x x (Word.tri x y W)))
      (Word.tri x x (Word.tri z x (Word.tri x x W))) :=
  tie_push tie_refl tie_cong (tie_F_xxxy tie_refl tie_meet tie_F_zxxx _)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx in
/-- `xxx.yyz ~ zzy.xxx` -/
theorem twist_x_yyz (W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y z W)))
      (Word.tri z z (Word.tri y x (Word.tri x x W))) :=
  tie_meet (tie_F_zxxx (Word.tri y z W)) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x z W)) (tie_meet (tie_N23_x z x (Word.tri x y z) W) (tie_meet (tie_meet (tie_N23_x z z (Word.tri x x z) W) (tie_cong (tie_refl z) (tie_F_zxxx z) (tie_refl W))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x z W) (tie_refl (Word.tri x (Word.tri x x z) W))) (tie_meet (tie_F_yxxx W) (tie_refl (Word.tri y x (Word.tri x x W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- `xxx.zzx ~ yyx.xxx` -/
theorem twist_x_zzx (W : Word) :
    R (Word.tri x x (Word.tri x z (Word.tri z x W)))
      (Word.tri y y (Word.tri x x (Word.tri x x W))) :=
  tie_meet (tie_F_yxxx (Word.tri z x W)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x W)) (tie_meet (tie_N23_x y x (Word.tri x z x) W) (tie_meet (tie_meet (tie_N23_x y y (Word.tri x x x) W) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- `xxx.xyx ~ xzx.xxx` -/
theorem twist_x_xyx (W : Word) :
    R (Word.tri x x (Word.tri x x (Word.tri y x W)))
      (Word.tri x z (Word.tri x x (Word.tri x x W))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y x x x W)) (tie_meet (tie_N23_x x x (Word.tri x y x) W) (tie_meet (tie_meet (tie_N23_x x z (Word.tri x x x) W) (tie_cong (tie_refl x) (tie_F_zxxx x) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_x x x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- `xxx.yzy ~ zyz.xxx` -/
theorem twist_x_yzy (W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri z y W)))
      (Word.tri z y (Word.tri z x (Word.tri x x W))) :=
  tie_meet (tie_F_zxxx (Word.tri z y W)) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_z x x y W)) (tie_meet (tie_N23_x z x (Word.tri x z y) W) (tie_meet (tie_meet (tie_N23_x z y (Word.tri x x y) W) (tie_cong (tie_refl z) (tie_F_yxxx y) (tie_refl W))) (tie_cong (tie_refl z) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x y W) (tie_refl (Word.tri x (Word.tri x x y) W))) (tie_meet (tie_F_zxxx W) (tie_refl (Word.tri z x (Word.tri x x W)))))))))

include tie_refl tie_meet tie_cong tie_F_yxxx in
/-- `xxx.zxz ~ yxy.xxx` -/
theorem twist_x_zxz (W : Word) :
    R (Word.tri x x (Word.tri x z (Word.tri x z W)))
      (Word.tri y x (Word.tri y x (Word.tri x x W))) :=
  tie_meet (tie_F_yxxx (Word.tri x z W)) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_F_yxxx W) (tie_refl (Word.tri y x (Word.tri x x W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- `xxx.xyy ~ xzz.xxx` -/
theorem twist_x_xyy (W : Word) :
    R (Word.tri x x (Word.tri x x (Word.tri y y W)))
      (Word.tri x z (Word.tri z x (Word.tri x x W))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y x x y W)) (tie_meet (tie_N23_x x x (Word.tri x y y) W) (tie_meet (tie_meet (tie_N23_x x z (Word.tri x x y) W) (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y W) (tie_refl (Word.tri x (Word.tri x x y) W))) (tie_meet (tie_F_zxxx W) (tie_refl (Word.tri z x (Word.tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- `xxx.yzz ~ zyy.xxx` -/
theorem twist_x_yzz (W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri z z W)))
      (Word.tri z y (Word.tri y x (Word.tri x x W))) :=
  tie_meet (tie_F_zxxx (Word.tri z z W)) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_z x x z W)) (tie_meet (tie_N23_x z x (Word.tri x z z) W) (tie_meet (tie_meet (tie_N23_x z y (Word.tri x x z) W) (tie_cong (tie_refl z) (tie_F_yxxx z) (tie_refl W))) (tie_cong (tie_refl z) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z W) (tie_refl (Word.tri x (Word.tri x x z) W))) (tie_meet (tie_F_yxxx W) (tie_refl (Word.tri y x (Word.tri x x W)))))))))

include tie_refl tie_meet tie_F_yxxx in
/-- `xxx.zxx ~ yxx.xxx` -/
theorem twist_x_zxx (W : Word) :
    R (Word.tri x x (Word.tri x z (Word.tri x x W)))
      (Word.tri y x (Word.tri x x (Word.tri x x W))) :=
  tie_F_xxxz tie_refl tie_meet tie_F_yxxx _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- `xxx.yyx ~ zzx.xxx`: `twist_x_zzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem twist_x_yyx (W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y x W)))
      (Word.tri z z (Word.tri x x (Word.tri x x W))) :=
  twist_x_zzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- `xxx.zzy ~ yyz.xxx`: `twist_x_yyz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem twist_x_zzy (W : Word) :
    R (Word.tri x x (Word.tri x z (Word.tri z y W)))
      (Word.tri y y (Word.tri z x (Word.tri x x W))) :=
  twist_x_yyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_zxxx tie_F_yxxx W

include tie_refl tie_meet tie_cong tie_F_yxxx in
/-- `xxx.xxz ~ xxy.xxx`: `twist_x_xxy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem twist_x_xxz (W : Word) :
    R (Word.tri x x (Word.tri x x (Word.tri x z W)))
      (Word.tri x x (Word.tri y x (Word.tri x x W))) :=
  twist_x_xxy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_F_yxxx W

include tie_refl tie_meet tie_cong tie_F_zxxx in
/-- `xxx.yxy ~ zxz.xxx`: `twist_x_zxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem twist_x_yxy (W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri x y W)))
      (Word.tri z x (Word.tri z x (Word.tri x x W))) :=
  twist_x_zxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_F_zxxx W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx in
/-- `xxx.zyz ~ yzy.xxx`: `twist_x_yzy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem twist_x_zyz (W : Word) :
    R (Word.tri x x (Word.tri x z (Word.tri y z W)))
      (Word.tri y z (Word.tri y x (Word.tri x x W))) :=
  twist_x_yzy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx tie_F_yxxx W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- `xxx.xzx ~ xyx.xxx`: `twist_x_xyx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem twist_x_xzx (W : Word) :
    R (Word.tri x x (Word.tri x x (Word.tri z x W)))
      (Word.tri x y (Word.tri x x (Word.tri x x W))) :=
  twist_x_xyx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx W

include tie_refl tie_meet tie_F_zxxx in
/-- `xxx.yxx ~ zxx.xxx` -/
theorem twist_x_yxx (W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri x x W)))
      (Word.tri z x (Word.tri x x (Word.tri x x W))) :=
  tie_F_xxxy tie_refl tie_meet tie_F_zxxx _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx in
/-- `xxx.zyy ~ yzz.xxx`: `twist_x_yzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem twist_x_zyy (W : Word) :
    R (Word.tri x x (Word.tri x z (Word.tri y y W)))
      (Word.tri y z (Word.tri z x (Word.tri x x W))) :=
  twist_x_yzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx tie_F_yxxx W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- `xxx.xzz ~ xyy.xxx`: `twist_x_xyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem twist_x_xzz (W : Word) :
    R (Word.tri x x (Word.tri x x (Word.tri z z W)))
      (Word.tri x y (Word.tri y x (Word.tri x x W))) :=
  twist_x_xyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- `yyy.xxy ~ zzy.yyy`: `twist_x_zzx` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem twist_y_xxy (W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri x y W)))
      (Word.tri z z (Word.tri y y (Word.tri y y W))) :=
  twist_x_zzx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy W

include tie_refl tie_meet tie_cong tie_F_xyyy in
/-- `yyy.yyz ~ yyx.yyy`: `twist_x_xxy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem twist_y_yyz (W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri y z W)))
      (Word.tri y y (Word.tri x y (Word.tri y y W))) :=
  twist_x_xxy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_F_xyyy W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- `yyy.zzx ~ xxz.yyy`: `twist_x_yyz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem twist_y_zzx (W : Word) :
    R (Word.tri y y (Word.tri y z (Word.tri z x W)))
      (Word.tri x x (Word.tri z y (Word.tri y y W))) :=
  twist_x_yyz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_zyyy tie_F_xyyy W

include tie_refl tie_meet tie_cong tie_F_zyyy in
/-- `yyy.xyx ~ zyz.yyy`: `twist_x_zxz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem twist_y_xyx (W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri y x W)))
      (Word.tri z y (Word.tri z y (Word.tri y y W))) :=
  twist_x_zxz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_F_zyyy W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- `yyy.yzy ~ yxy.yyy`: `twist_x_xyx` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem twist_y_yzy (W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri z y W)))
      (Word.tri y x (Word.tri y y (Word.tri y y W))) :=
  twist_x_xyx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy in
/-- `yyy.zxz ~ xzx.yyy`: `twist_x_yzy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem twist_y_zxz (W : Word) :
    R (Word.tri y y (Word.tri y z (Word.tri x z W)))
      (Word.tri x z (Word.tri x y (Word.tri y y W))) :=
  twist_x_yzy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy tie_F_xyyy W

include tie_refl tie_meet tie_F_zyyy in
/-- `yyy.xyy ~ zyy.yyy` -/
theorem twist_y_xyy (W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri y y W)))
      (Word.tri z y (Word.tri y y (Word.tri y y W))) :=
  tie_F_yyyx tie_refl tie_meet tie_F_zyyy _

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- `yyy.yzz ~ yxx.yyy`: `twist_x_xyy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem twist_y_yzz (W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri z z W)))
      (Word.tri y x (Word.tri x y (Word.tri y y W))) :=
  twist_x_xyy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy in
/-- `yyy.zxx ~ xzz.yyy`: `twist_x_yzz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem twist_y_zxx (W : Word) :
    R (Word.tri y y (Word.tri y z (Word.tri x x W)))
      (Word.tri x z (Word.tri z y (Word.tri y y W))) :=
  twist_x_yzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy tie_F_xyyy W

include tie_refl tie_meet tie_cong tie_F_zyyy in
/-- `yyy.yyx ~ yyz.yyy`: `twist_x_xxy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem twist_y_yyx (W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri y x W)))
      (Word.tri y y (Word.tri z y (Word.tri y y W))) :=
  twist_x_xxy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_F_zyyy W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- `yyy.zzy ~ xxy.yyy`: `twist_x_zzx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem twist_y_zzy (W : Word) :
    R (Word.tri y y (Word.tri y z (Word.tri z y W)))
      (Word.tri x x (Word.tri y y (Word.tri y y W))) :=
  twist_x_zzx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy in
/-- `yyy.xxz ~ zzx.yyy`: `twist_x_yyz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem twist_y_xxz (W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri x z W)))
      (Word.tri z z (Word.tri x y (Word.tri y y W))) :=
  twist_x_yyz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_xyyy tie_F_zyyy W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- `yyy.yxy ~ yzy.yyy`: `twist_x_xyx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem twist_y_yxy (W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri x y W)))
      (Word.tri y z (Word.tri y y (Word.tri y y W))) :=
  twist_x_xyx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy W

include tie_refl tie_meet tie_cong tie_F_xyyy in
/-- `yyy.zyz ~ xyx.yyy`: `twist_x_zxz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem twist_y_zyz (W : Word) :
    R (Word.tri y y (Word.tri y z (Word.tri y z W)))
      (Word.tri x y (Word.tri x y (Word.tri y y W))) :=
  twist_x_zxz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_F_xyyy W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- `yyy.xzx ~ zxz.yyy`: `twist_x_yzy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem twist_y_xzx (W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri z x W)))
      (Word.tri z x (Word.tri z y (Word.tri y y W))) :=
  twist_x_yzy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- `yyy.yxx ~ yzz.yyy`: `twist_x_xyy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem twist_y_yxx (W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri x x W)))
      (Word.tri y z (Word.tri z y (Word.tri y y W))) :=
  twist_x_xyy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy W

include tie_refl tie_meet tie_F_xyyy in
/-- `yyy.zyy ~ xyy.yyy` -/
theorem twist_y_zyy (W : Word) :
    R (Word.tri y y (Word.tri y z (Word.tri y y W)))
      (Word.tri x y (Word.tri y y (Word.tri y y W))) :=
  tie_F_yyyz tie_refl tie_meet tie_F_xyyy _

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- `yyy.xzz ~ zxx.yyy`: `twist_x_yzz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem twist_y_xzz (W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri z z W)))
      (Word.tri z x (Word.tri x y (Word.tri y y W))) :=
  twist_x_yzz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- `zzz.xxy ~ yyx.zzz`: `twist_x_yyz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem twist_z_xxy (W : Word) :
    R (Word.tri z z (Word.tri z x (Word.tri x y W)))
      (Word.tri y y (Word.tri x z (Word.tri z z W))) :=
  twist_x_yyz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_xzzz tie_F_yzzz W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz in
/-- `zzz.yyz ~ xxz.zzz`: `twist_x_zzx` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem twist_z_yyz (W : Word) :
    R (Word.tri z z (Word.tri z y (Word.tri y z W)))
      (Word.tri x x (Word.tri z z (Word.tri z z W))) :=
  twist_x_zzx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_xzzz W

include tie_refl tie_meet tie_cong tie_F_yzzz in
/-- `zzz.zzx ~ zzy.zzz`: `twist_x_xxy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem twist_z_zzx (W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri z x W)))
      (Word.tri z z (Word.tri y z (Word.tri z z W))) :=
  twist_x_xxy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_F_yzzz W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- `zzz.xyx ~ yxy.zzz`: `twist_x_yzy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem twist_z_xyx (W : Word) :
    R (Word.tri z z (Word.tri z x (Word.tri y x W)))
      (Word.tri y x (Word.tri y z (Word.tri z z W))) :=
  twist_x_yzy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_xzzz tie_F_yzzz W

include tie_refl tie_meet tie_cong tie_F_xzzz in
/-- `zzz.yzy ~ xzx.zzz`: `twist_x_zxz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem twist_z_yzy (W : Word) :
    R (Word.tri z z (Word.tri z y (Word.tri z y W)))
      (Word.tri x z (Word.tri x z (Word.tri z z W))) :=
  twist_x_zxz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_F_xzzz W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz in
/-- `zzz.zxz ~ zyz.zzz`: `twist_x_xyx` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem twist_z_zxz (W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri x z W)))
      (Word.tri z y (Word.tri z z (Word.tri z z W))) :=
  twist_x_xyx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_yzzz W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- `zzz.xyy ~ yxx.zzz`: `twist_x_yzz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem twist_z_xyy (W : Word) :
    R (Word.tri z z (Word.tri z x (Word.tri y y W)))
      (Word.tri y x (Word.tri x z (Word.tri z z W))) :=
  twist_x_yzz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_xzzz tie_F_yzzz W

include tie_refl tie_meet tie_F_xzzz in
/-- `zzz.yzz ~ xzz.zzz` -/
theorem twist_z_yzz (W : Word) :
    R (Word.tri z z (Word.tri z y (Word.tri z z W)))
      (Word.tri x z (Word.tri z z (Word.tri z z W))) :=
  tie_F_zzzy tie_refl tie_meet tie_F_xzzz _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz in
/-- `zzz.zxx ~ zyy.zzz`: `twist_x_xyy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem twist_z_zxx (W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri x x W)))
      (Word.tri z y (Word.tri y z (Word.tri z z W))) :=
  twist_x_xyy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_yzzz W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- `zzz.yyx ~ xxy.zzz`: `twist_x_yyz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem twist_z_yyx (W : Word) :
    R (Word.tri z z (Word.tri z y (Word.tri y x W)))
      (Word.tri x x (Word.tri y z (Word.tri z z W))) :=
  twist_x_yyz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_yzzz tie_F_xzzz W

include tie_refl tie_meet tie_cong tie_F_xzzz in
/-- `zzz.zzy ~ zzx.zzz`: `twist_x_xxy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem twist_z_zzy (W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri z y W)))
      (Word.tri z z (Word.tri x z (Word.tri z z W))) :=
  twist_x_xxy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_F_xzzz W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz in
/-- `zzz.xxz ~ yyz.zzz`: `twist_x_zzx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem twist_z_xxz (W : Word) :
    R (Word.tri z z (Word.tri z x (Word.tri x z W)))
      (Word.tri y y (Word.tri z z (Word.tri z z W))) :=
  twist_x_zzx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_yzzz W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- `zzz.yxy ~ xyx.zzz`: `twist_x_yzy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem twist_z_yxy (W : Word) :
    R (Word.tri z z (Word.tri z y (Word.tri x y W)))
      (Word.tri x y (Word.tri x z (Word.tri z z W))) :=
  twist_x_yzy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_yzzz tie_F_xzzz W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz in
/-- `zzz.zyz ~ zxz.zzz`: `twist_x_xyx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem twist_z_zyz (W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri y z W)))
      (Word.tri z x (Word.tri z z (Word.tri z z W))) :=
  twist_x_xyx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_xzzz W

include tie_refl tie_meet tie_cong tie_F_yzzz in
/-- `zzz.xzx ~ yzy.zzz`: `twist_x_zxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem twist_z_xzx (W : Word) :
    R (Word.tri z z (Word.tri z x (Word.tri z x W)))
      (Word.tri y z (Word.tri y z (Word.tri z z W))) :=
  twist_x_zxz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_F_yzzz W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- `zzz.yxx ~ xyy.zzz`: `twist_x_yzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem twist_z_yxx (W : Word) :
    R (Word.tri z z (Word.tri z y (Word.tri x x W)))
      (Word.tri x y (Word.tri y z (Word.tri z z W))) :=
  twist_x_yzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_yzzz tie_F_xzzz W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz in
/-- `zzz.zyy ~ zxx.zzz`: `twist_x_xyy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem twist_z_zyy (W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri y y W)))
      (Word.tri z x (Word.tri x z (Word.tri z z W))) :=
  twist_x_xyy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_xzzz W

include tie_refl tie_meet tie_F_yzzz in
/-- `zzz.xzz ~ yzz.zzz` -/
theorem twist_z_xzz (W : Word) :
    R (Word.tri z z (Word.tri z x (Word.tri z z W)))
      (Word.tri y z (Word.tri z z (Word.tri z z W))) :=
  tie_F_zzzx tie_refl tie_meet tie_F_yzzz _

/-! ## The turn `T = xxx.yyy` and its mirror `T' = yyy.xxx` -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zyyy in
/-- the turn moves `x` to `y`: `T.x ~ y.T` -/
theorem turn_T_x (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x P W))))
      (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W)))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y x P) W) (tie_meet (tie_meet (tie_N23_y x z (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_zyyy P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y y y P W)))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x y y P W)))) (tie_meet (tie_F_yxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W))))))

include tie_refl tie_meet tie_F_zxxx in
/-- the turn moves `y` to `z`: `T.y ~ z.T` -/
theorem turn_T_y (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y P W))))
      (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W)))) :=
  tie_F_xxxy tie_refl tie_meet tie_F_zxxx _

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- the turn moves `z` to `x`: `T.z ~ x.T` -/
theorem turn_T_z (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z P W))))
      (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y P W)))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y P W)) (tie_meet (tie_N23_y x y (Word.tri y z P) W) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_xyyy P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y P W)))))

include tie_refl tie_meet tie_F_zyyy in
/-- the mirror turn moves `x` to `z`: `T'.x ~ z.T'` -/
theorem turn_T'_x (P W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri x x (Word.tri x P W))))
      (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x P W)))) :=
  tie_F_yyyx tie_refl tie_meet tie_F_zyyy _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy in
/-- the mirror turn moves `y` to `x`: `turn_T_x` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_y (P W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri x x (Word.tri y P W))))
      (Word.tri x y (Word.tri y y (Word.tri x x (Word.tri x P W)))) :=
  turn_T_x (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_xyyy tie_F_zxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- the mirror turn moves `z` to `y`: `turn_T_z` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem turn_T'_z (P W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri x x (Word.tri z P W))))
      (Word.tri y y (Word.tri y y (Word.tri x x (Word.tri x P W)))) :=
  turn_T_z (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy in
/-- on the place row: `T.xxy ~ yyz.T` -/
theorem turn_T_xxy (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x x (Word.tri y P W)))))
      (Word.tri y y (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y x x) (Word.tri y P W)) (tie_meet (tie_meet (tie_N23_y x z (Word.tri y y x) (Word.tri y P W)) (tie_cong (tie_refl x) (tie_F_zyyy x) (tie_refl (Word.tri y P W)))) (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y x (Word.tri y P W)) (tie_refl (Word.tri y (Word.tri y y x) (Word.tri y P W)))) (tie_meet (tie_F_zyyy (Word.tri y P W)) (tie_refl (Word.tri z y (Word.tri y y (Word.tri y P W))))))))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x y y x (Word.tri y P W))))) (tie_meet (tie_F_yxxx (Word.tri z y (Word.tri y y (Word.tri y P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x y (Word.tri y y (Word.tri y P W)))) (tie_meet (tie_N23_x y x (Word.tri x z y) (Word.tri y y (Word.tri y P W))) (tie_meet (tie_meet (tie_N23_x y y (Word.tri x x y) (Word.tri y y (Word.tri y P W))) (tie_cong (tie_refl y) (tie_F_yxxx y) (tie_refl (Word.tri y y (Word.tri y P W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y (Word.tri y P W))))) (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- on the place row: `T.yyz ~ zzx.T` -/
theorem turn_T_yyz (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri z P W)))))
      (Word.tri z z (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y y (Word.tri z P W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (Word.tri y y (Word.tri z P W)))) (tie_meet (tie_N23_x z x (Word.tri x y y) (Word.tri y y (Word.tri z P W))) (tie_meet (tie_meet (tie_N23_x z z (Word.tri x x y) (Word.tri y y (Word.tri z P W))) (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (Word.tri y y (Word.tri z P W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri z P W))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y (Word.tri z P W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y P W)) (tie_meet (tie_N23_y x y (Word.tri y z P) W) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_xyyy P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y P W)))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy in
/-- on the place row: `T.zzx ~ xxy.T` -/
theorem turn_T_zzx (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z (Word.tri x P W)))))
      (Word.tri x x (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (Word.tri x P W))) (tie_meet (tie_N23_y x y (Word.tri y z z) (Word.tri x P W)) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y z) (Word.tri x P W)) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (Word.tri x P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_F_xyyy (Word.tri x P W)) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x y y P W)) (tie_meet (tie_N23_y x y (Word.tri y x P) W) (tie_meet (tie_meet (tie_N23_y x z (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_zyyy P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y y y P W)))))) (tie_meet (tie_N23_y y y z (Word.tri x P W)) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri x P W)))))) (tie_meet (tie_F_yxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_F_zyyy in
/-- on the place row: `T.xyx ~ yzy.T` -/
theorem turn_T_xyx (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x y (Word.tri x P W)))))
      (Word.tri y z (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y x (Word.tri y x P)) W) (tie_meet (tie_cong (tie_refl x) (tie_F_zyyy (Word.tri y x P)) (tie_refl W)) (tie_N23_y x z (Word.tri y y (Word.tri y x P)) W))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_x y y (Word.tri y x P) W) (tie_refl (Word.tri y (Word.tri y x (Word.tri y x P)) W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x y P W)))))) (tie_meet (tie_F_yxxx (Word.tri y (Word.tri y y (Word.tri y x P)) W)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_y x x (Word.tri y y (Word.tri y x P)) W)) (tie_meet (tie_N23_x y x (Word.tri x y (Word.tri y y (Word.tri y x P))) W) (tie_meet (tie_meet (tie_N23_x y z (Word.tri x x (Word.tri y y (Word.tri y x P))) W) (tie_cong (tie_refl y) (tie_F_zxxx (Word.tri y y (Word.tri y x P))) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x (Word.tri y y (Word.tri y x P)) W) (tie_refl (Word.tri x (Word.tri x x (Word.tri y y (Word.tri y x P))) W))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y y y P W)) (tie_meet (tie_N23_y x z (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_zyyy P) (tie_refl W))))) (tie_meet (tie_F_yxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W)))))))))))))

include tie_refl tie_meet tie_cong tie_F_zxxx tie_F_xyyy in
/-- on the place row: `T.yzy ~ zxz.T` -/
theorem turn_T_yzy (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y z (Word.tri y P W)))))
      (Word.tri z x (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl y) (tie_F_xyyy (Word.tri y P W)))) (tie_meet (tie_F_zxxx (Word.tri x y (Word.tri y y (Word.tri y P W)))) (tie_cong (tie_refl z) (tie_refl x) (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy in
/-- on the place row: `T.zxz ~ xyx.T` -/
theorem turn_T_zxz (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z x (Word.tri z P W)))))
      (Word.tri x y (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri z x (Word.tri z P W)))) (tie_meet (tie_N12_x x x y (Word.tri y y (Word.tri z x (Word.tri z P W)))) (tie_meet (tie_cong (tie_refl (Word.tri x x x)) (tie_refl y) (tie_N23_z y y x (Word.tri z P W))) (tie_meet (tie_N23_y (Word.tri x x x) y (Word.tri y z x) (Word.tri z P W)) (tie_meet (tie_meet (tie_N23_y (Word.tri x x x) x (Word.tri y y x) (Word.tri z P W)) (tie_cong (tie_refl (Word.tri x x x)) (tie_F_xyyy x) (tie_refl (Word.tri z P W)))) (tie_meet (tie_cong (tie_refl (Word.tri x x x)) (tie_refl x) (tie_meet (tie_meet (tie_F_zyyy (Word.tri z P W)) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_z y y P W)) (tie_meet (tie_N23_y z y (Word.tri y z P) W) (tie_meet (tie_cong (tie_refl z) (tie_F_xyyy P) (tie_refl W)) (tie_N23_y z x (Word.tri y y P) W))))) (tie_meet (tie_N23_y y y x (Word.tri z P W)) (tie_refl (Word.tri y (Word.tri y y x) (Word.tri z P W)))))) (tie_meet (tie_meet (tie_N12_x x x (Word.tri x z x) (Word.tri y (Word.tri y y P) W)) (tie_N23_z (Word.tri x x x) x x (Word.tri y (Word.tri y y P) W))) (tie_meet (tie_meet (tie_N23_x x y (Word.tri x x x) (Word.tri y y (Word.tri y P W))) (tie_cong (tie_refl x) (tie_F_yxxx x) (tie_meet (tie_N23_y y y P W) (tie_refl (Word.tri y (Word.tri y y P) W))))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x x x x (Word.tri y y (Word.tri y P W)))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_F_zyyy in
/-- on the place row: `T.xyy ~ yzz.T` -/
theorem turn_T_xyy (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x y (Word.tri y P W)))))
      (Word.tri y z (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y x y) (Word.tri y P W)) (tie_meet (tie_meet (tie_N23_y x z (Word.tri y y y) (Word.tri y P W)) (tie_cong (tie_refl x) (tie_F_zyyy y) (tie_refl (Word.tri y P W)))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y y y y (Word.tri y P W))))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x y y y (Word.tri y P W))))) (tie_meet (tie_F_yxxx (Word.tri y y (Word.tri y y (Word.tri y P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_y x x y (Word.tri y y (Word.tri y P W)))) (tie_meet (tie_N23_x y x (Word.tri x y y) (Word.tri y y (Word.tri y P W))) (tie_meet (tie_meet (tie_N23_x y z (Word.tri x x y) (Word.tri y y (Word.tri y P W))) (tie_cong (tie_refl y) (tie_F_zxxx y) (tie_refl (Word.tri y y (Word.tri y P W))))) (tie_cong (tie_refl y) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y (Word.tri y P W))))) (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- on the place row: `T.yzz ~ zxx.T` -/
theorem turn_T_yzz (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y z (Word.tri z P W)))))
      (Word.tri z x (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl y) (tie_F_xyyy (Word.tri z P W)))) (tie_meet (tie_F_zxxx (Word.tri x y (Word.tri y y (Word.tri z P W)))) (tie_cong (tie_refl z) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y P W)) (tie_meet (tie_N23_y x y (Word.tri y z P) W) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_xyyy P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y P W))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy in
/-- on the place row: `T.zxx ~ xyy.T` -/
theorem turn_T_zxx (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z x (Word.tri x P W)))))
      (Word.tri x y (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri z x (Word.tri x P W)))) (tie_meet (tie_N12_x x x y (Word.tri y y (Word.tri z x (Word.tri x P W)))) (tie_meet (tie_cong (tie_refl (Word.tri x x x)) (tie_refl y) (tie_N23_z y y x (Word.tri x P W))) (tie_meet (tie_N23_y (Word.tri x x x) y (Word.tri y z x) (Word.tri x P W)) (tie_meet (tie_meet (tie_N23_y (Word.tri x x x) x (Word.tri y y x) (Word.tri x P W)) (tie_cong (tie_refl (Word.tri x x x)) (tie_F_xyyy x) (tie_refl (Word.tri x P W)))) (tie_meet (tie_cong (tie_refl (Word.tri x x x)) (tie_refl x) (tie_meet (tie_meet (tie_F_zyyy (Word.tri x P W)) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x y y P W)) (tie_meet (tie_N23_y z y (Word.tri y x P) W) (tie_refl (Word.tri z (Word.tri y y (Word.tri y x P)) W))))) (tie_meet (tie_N23_y y y x (Word.tri x P W)) (tie_refl (Word.tri y (Word.tri y y x) (Word.tri x P W)))))) (tie_meet (tie_meet (tie_N12_x x x (Word.tri x z (Word.tri y y (Word.tri y x P))) W) (tie_N23_z (Word.tri x x x) x (Word.tri y y (Word.tri y x P)) W)) (tie_meet (tie_meet (tie_N23_x x y (Word.tri x x (Word.tri y y (Word.tri y x P))) W) (tie_cong (tie_refl x) (tie_F_yxxx (Word.tri y y (Word.tri y x P))) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x (Word.tri y y (Word.tri y x P)) W) (tie_refl (Word.tri x (Word.tri x x (Word.tri y y (Word.tri y x P))) W))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y y y P W)) (tie_meet (tie_N23_y x z (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_zyyy P) (tie_refl W))))) (tie_meet (tie_F_yxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_F_zyyy in
/-- on the place row: `T.yyx ~ zzy.T` -/
theorem turn_T_yyx (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri x P W)))))
      (Word.tri z z (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y y (Word.tri x P W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x x z (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri x (Word.tri x y z) (Word.tri y y (Word.tri y P W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y (Word.tri y x P) W) (tie_meet (tie_meet (tie_N23_y y z (Word.tri y y P) W) (tie_cong (tie_refl y) (tie_F_zyyy P) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl z) (tie_N23_y y y P W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x y y P W)))))) (tie_meet (tie_N23_x z x (Word.tri x y z) (Word.tri y y (Word.tri y P W))) (tie_meet (tie_meet (tie_N23_x z z (Word.tri x x z) (Word.tri y y (Word.tri y P W))) (tie_cong (tie_refl z) (tie_F_zxxx z) (tie_refl (Word.tri y y (Word.tri y P W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x z (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri x (Word.tri x x z) (Word.tri y y (Word.tri y P W))))) (tie_meet (tie_F_yxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W)))))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- on the place row: `T.zzy ~ xxz.T` -/
theorem turn_T_zzy (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z (Word.tri y P W)))))
      (Word.tri x x (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (Word.tri y P W))) (tie_meet (tie_N23_y x y (Word.tri y z z) (Word.tri y P W)) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y z) (Word.tri y P W)) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (Word.tri y P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_F_xyyy (Word.tri y P W)) (tie_refl (Word.tri x y (Word.tri y y (Word.tri y P W))))) (tie_meet (tie_N23_y y y z (Word.tri y P W)) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri y P W)))))) (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy in
/-- on the place row: `T.xxz ~ yyx.T` -/
theorem turn_T_xxz (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x x (Word.tri z P W)))))
      (Word.tri y y (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y x x) (Word.tri z P W)) (tie_meet (tie_meet (tie_N23_y x z (Word.tri y y x) (Word.tri z P W)) (tie_cong (tie_refl x) (tie_F_zyyy x) (tie_refl (Word.tri z P W)))) (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y x (Word.tri z P W)) (tie_refl (Word.tri y (Word.tri y y x) (Word.tri z P W)))) (tie_meet (tie_F_zyyy (Word.tri z P W)) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_z y y P W)) (tie_meet (tie_N23_y z y (Word.tri y z P) W) (tie_refl (Word.tri z (Word.tri y y (Word.tri y z P)) W))))))))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x y y x (Word.tri z P W))))) (tie_meet (tie_F_yxxx (Word.tri z (Word.tri y y (Word.tri y z P)) W)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x x (Word.tri y (Word.tri y y P) W)) (tie_refl (Word.tri x (Word.tri x z x) (Word.tri y (Word.tri y y P) W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_y z x (Word.tri y y P) W) (tie_cong (tie_refl z) (tie_F_xyyy P) (tie_refl W)))))) (tie_meet (tie_N23_x y x (Word.tri x z x) (Word.tri y (Word.tri y y P) W)) (tie_meet (tie_meet (tie_N23_x y y (Word.tri x x x) (Word.tri y y (Word.tri y P W))) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_meet (tie_N23_y y y P W) (tie_refl (Word.tri y (Word.tri y y P) W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x (Word.tri y y (Word.tri y P W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy in
/-- on the place row: `T.yxy ~ zyz.T` -/
theorem turn_T_yxy (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y x (Word.tri y P W)))))
      (Word.tri z y (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl y) (tie_F_zyyy (Word.tri y P W)))) (tie_meet (tie_F_zxxx (Word.tri z y (Word.tri y y (Word.tri y P W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_z x x y (Word.tri y y (Word.tri y P W)))) (tie_meet (tie_N23_x z x (Word.tri x z y) (Word.tri y y (Word.tri y P W))) (tie_meet (tie_meet (tie_N23_x z y (Word.tri x x y) (Word.tri y y (Word.tri y P W))) (tie_cong (tie_refl z) (tie_F_yxxx y) (tie_refl (Word.tri y y (Word.tri y P W))))) (tie_cong (tie_refl z) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y (Word.tri y P W))))) (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- on the place row: `T.zyz ~ xzx.T` -/
theorem turn_T_zyz (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z y (Word.tri z P W)))))
      (Word.tri x z (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y z (Word.tri y z P)) W) (tie_refl (Word.tri x (Word.tri y y (Word.tri y z (Word.tri y z P))) W))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_z y y (Word.tri y z P) W) (tie_refl (Word.tri y (Word.tri y z (Word.tri y z P)) W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z z y P W)))))) (tie_meet (tie_N23_x x x (Word.tri y y (Word.tri y z (Word.tri y z P))) W) (tie_meet (tie_meet (tie_N23_x x z (Word.tri x x (Word.tri y y (Word.tri y z P))) W) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y z P))) (tie_refl (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y z P)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_F_xyyy (Word.tri y z P)))) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x (Word.tri y y (Word.tri y z P)) W) (tie_refl (Word.tri x (Word.tri x x (Word.tri y y (Word.tri y z P))) W))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_xyyy P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y P W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_xyyy tie_F_zyyy in
/-- on the place row: `T.xzx ~ yxy.T` -/
theorem turn_T_xzx (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x z (Word.tri x P W)))))
      (Word.tri y x (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y x z) (Word.tri x P W)) (tie_meet (tie_meet (tie_N23_y x z (Word.tri y y z) (Word.tri x P W)) (tie_cong (tie_refl x) (tie_F_zyyy z) (tie_refl (Word.tri x P W)))) (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y z (Word.tri x P W)) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri x P W)))) (tie_meet (tie_F_xyyy (Word.tri x P W)) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x y y P W)) (tie_meet (tie_N23_y x y (Word.tri y x P) W) (tie_meet (tie_meet (tie_N23_y x z (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_zyyy P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y y y P W)))))))))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x y y z (Word.tri x P W))))) (tie_meet (tie_F_yxxx (Word.tri x z (Word.tri y y (Word.tri y P W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_F_yxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy in
/-- on the place row: `T.yxx ~ zyy.T` -/
theorem turn_T_yxx (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y x (Word.tri x P W)))))
      (Word.tri z y (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl y) (tie_F_zyyy (Word.tri x P W)))) (tie_meet (tie_F_zxxx (Word.tri z y (Word.tri y y (Word.tri x P W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_z x x y (Word.tri y y (Word.tri x P W)))) (tie_meet (tie_N23_x z x (Word.tri x z y) (Word.tri y y (Word.tri x P W))) (tie_meet (tie_meet (tie_N23_x z y (Word.tri x x y) (Word.tri y y (Word.tri x P W))) (tie_cong (tie_refl z) (tie_F_yxxx y) (tie_refl (Word.tri y y (Word.tri x P W))))) (tie_cong (tie_refl z) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri x P W))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y (Word.tri x P W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y x P) W) (tie_meet (tie_meet (tie_N23_y x z (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_zyyy P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y y y P W)))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x y y P W)))) (tie_meet (tie_F_yxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y P W)))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- on the place row: `T.zyy ~ xzz.T` -/
theorem turn_T_zyy (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z y (Word.tri y P W)))))
      (Word.tri x z (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y z y) (Word.tri y P W)) (tie_refl (Word.tri x (Word.tri y y (Word.tri y z y)) (Word.tri y P W)))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y y (Word.tri y P W))))) (tie_meet (tie_N23_x x x (Word.tri y y (Word.tri y z y)) (Word.tri y P W)) (tie_meet (tie_meet (tie_N23_x x z (Word.tri x x (Word.tri y y y)) (Word.tri y P W)) (tie_cong (tie_refl x) (tie_meet (tie_meet (tie_F_zxxx (Word.tri y y y)) (tie_refl (Word.tri z x (Word.tri x x (Word.tri y y y))))) (tie_cong (tie_refl x) (tie_refl x) (tie_F_xyyy y))) (tie_refl (Word.tri y P W)))) (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y x y y (Word.tri y P W))) (tie_meet (tie_N23_x x x (Word.tri y y y) (Word.tri y P W)) (tie_refl (Word.tri x (Word.tri x x (Word.tri y y y)) (Word.tri y P W))))) (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y P W))) (tie_refl (Word.tri z x (Word.tri x x (Word.tri y y (Word.tri y P W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy in
/-- on the place row: `T.xzz ~ yxx.T` -/
theorem turn_T_xzz (P W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x z (Word.tri z P W)))))
      (Word.tri y x (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y x z) (Word.tri z P W)) (tie_meet (tie_meet (tie_N23_y x z (Word.tri y y z) (Word.tri z P W)) (tie_cong (tie_refl x) (tie_F_zyyy z) (tie_refl (Word.tri z P W)))) (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y z (Word.tri z P W)) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri z P W)))) (tie_meet (tie_F_xyyy (Word.tri z P W)) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y P W)) (tie_meet (tie_N23_y x y (Word.tri y z P) W) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y P) W) (tie_cong (tie_refl x) (tie_F_xyyy P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y P W)))))))))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x y y z (Word.tri z P W))))) (tie_meet (tie_F_yxxx (Word.tri x x (Word.tri y y (Word.tri y P W)))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y P W)))))))

/-! ## The closings at the centre -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx in
/-- the square is central: `xxxxxx.y ~ y.xxxxxx` -/
theorem square_central_y (P W : Word) :
    R (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri y P W))))
      (Word.tri y x (Word.tri x x (Word.tri x x (Word.tri x P W)))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_x x x (Word.tri x y P) W) (tie_meet (tie_meet (tie_N23_x x z (Word.tri x x P) W) (tie_cong (tie_refl x) (tie_F_zxxx P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_x x x P W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y x x P W)))) (tie_meet (tie_F_yxxx (Word.tri x x (Word.tri x P W))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri x x (Word.tri x P W))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the square is central: `square_central_y` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem square_central_z (P W : Word) :
    R (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri z P W))))
      (Word.tri z x (Word.tri x x (Word.tri x x (Word.tri x P W)))) :=
  square_central_y (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_zxxx tie_F_yxxx P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy in
/-- and so is the square of `y`: `square_central_y` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
application -/
theorem square_y_central_x (P W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri x P W))))
      (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y P W)))) :=
  square_central_y (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_xyyy tie_F_zyyy P W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- and so is the square of `y`: `square_central_y` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`,
`z` as `x`), one application -/
theorem square_y_central_z (P W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri z P W))))
      (Word.tri z y (Word.tri y y (Word.tri y y (Word.tri y P W)))) :=
  square_central_y (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_zyyy tie_F_xyyy P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- and so is the square of `z`: `square_central_y` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`,
`z` as `y`), one application -/
theorem square_z_central_x (P W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri x P W))))
      (Word.tri x z (Word.tri z z (Word.tri z z (Word.tri z P W)))) :=
  square_central_y (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_xzzz tie_F_yzzz P W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- and so is the square of `z`: `square_central_y` read at the relabelling `swap_xz` (`x` and `z` exchanged), one
application -/
theorem square_z_central_y (P W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri y P W))))
      (Word.tri y z (Word.tri z z (Word.tri z z (Word.tri z P W)))) :=
  square_central_y (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_yzzz tie_F_xzzz P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy in
/-- three turns are the three squares, by cube steps alone: `T.T.T ~ xxxxxx.yyyyyy.zzzzzz` -/
theorem turn_cubed (W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))))))
      (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri z z (Word.tri z z (Word.tri z z W))))))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yxxx (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_meet (tie_N23_x y x (Word.tri x z y) (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W))))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx y) (tie_refl (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_N23_x y y (Word.tri x x y) (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W))))))))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_N23_y x y (Word.tri y x x) (Word.tri x x (Word.tri y y (Word.tri y z W)))) (tie_meet (tie_cong (tie_refl x) (tie_F_zyyy x) (tie_refl (Word.tri x x (Word.tri y y (Word.tri y z W))))) (tie_N23_y x z (Word.tri y y x) (Word.tri x x (Word.tri y y (Word.tri y z W)))))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_x y y x (Word.tri x x (Word.tri y y (Word.tri y z W)))) (tie_refl (Word.tri y (Word.tri y x x) (Word.tri x x (Word.tri y y (Word.tri y z W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y z W)) (tie_meet (tie_meet (tie_N23_y x y (Word.tri y z z) W) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W)) (tie_N23_y x x (Word.tri y y z) W))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z W))))))))) (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y x (Word.tri x x (Word.tri y y (Word.tri y z W)))) (tie_refl (Word.tri y (Word.tri y y x) (Word.tri x x (Word.tri y y (Word.tri y z W)))))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl x) (tie_cong (tie_refl x) (tie_refl x) (tie_F_xyyy W)))) (tie_meet (tie_F_zyyy (Word.tri x x (Word.tri x y (Word.tri y y W)))) (tie_refl (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))))))))) (tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z W)))))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z W)))))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))))) (tie_meet (tie_meet (tie_N23_x x x (Word.tri x z y) (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z W)))))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx y) (tie_refl (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z W))))))) (tie_N23_x x y (Word.tri x x y) (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z W)))))) (tie_refl (Word.tri x (Word.tri x z y) (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_F_zyyy (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z W))))) (tie_refl (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri z z W)))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_F_xyyy (Word.tri z z (Word.tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (Word.tri z z W))) (tie_meet (tie_N23_y x y (Word.tri y z z) (Word.tri z z W)) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (Word.tri z z W))) (tie_N23_y x x (Word.tri y y z) (Word.tri z z W)))))) (tie_meet (tie_N23_y y y z (Word.tri z z (Word.tri z z W))) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri z z (Word.tri z z W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (Word.tri z z W)) (tie_refl (Word.tri y (Word.tri y y z) (Word.tri z z W)))) (tie_meet (tie_F_xyyy (Word.tri z z W)) (tie_refl (Word.tri x y (Word.tri y y (Word.tri z z W))))))))) (tie_meet (tie_meet (tie_N23_y y y (Word.tri y z z) (Word.tri z z (Word.tri z z W))) (tie_meet (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (Word.tri z z (Word.tri z z W)))) (tie_N23_y y x (Word.tri y y z) (Word.tri z z (Word.tri z z W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z y y z (Word.tri z z (Word.tri z z W)))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- and the cube of the square: `T.T.T ~ x^18` -/
theorem turn_cubed_P (W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))))))
      (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x W))))))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yxxx (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_meet (tie_N23_x y x (Word.tri x z y) (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W))))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx y) (tie_refl (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_N23_x y y (Word.tri x x y) (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W))))))))) (tie_meet (tie_N23_x x x z (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_refl (Word.tri x (Word.tri x x z) (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W))))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))))) (tie_meet (tie_meet (tie_N23_x x x (Word.tri x z z) (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W))))))) (tie_N23_x x y (Word.tri x x z) (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_refl (Word.tri x (Word.tri x z z) (Word.tri z y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_xzzz (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (Word.tri x x (Word.tri x y (Word.tri y y W))))) (tie_meet (tie_N23_z x z (Word.tri z y y) (Word.tri x x (Word.tri x y (Word.tri y y W)))) (tie_meet (tie_meet (tie_N23_z x x (Word.tri z z y) (Word.tri x x (Word.tri x y (Word.tri y y W)))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (Word.tri x x (Word.tri x y (Word.tri y y W)))) (tie_refl (Word.tri z (Word.tri z z y) (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_meet (tie_F_xzzz (Word.tri x x (Word.tri x y (Word.tri y y W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y y W))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (Word.tri y y W))) (tie_meet (tie_N23_x z x (Word.tri x y y) (Word.tri y y W)) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (Word.tri y y W))) (tie_N23_x z z (Word.tri x x y) (Word.tri y y W)))))) (tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri y y W))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y (Word.tri y y W)))))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x x x y (Word.tri y y W))))) (tie_meet (tie_meet (tie_N23_x x x (Word.tri x y y) (Word.tri y y (Word.tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (Word.tri y y (Word.tri y y W)))) (tie_N23_x x z (Word.tri x x y) (Word.tri y y (Word.tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x x y (Word.tri y y (Word.tri y y W))) (tie_refl (Word.tri x (Word.tri x y y) (Word.tri y y (Word.tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- the turn and its mirror close at the square of the centre: `T.T' ~ x^12` -/
theorem loop_TT' (W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri y y (Word.tri y x (Word.tri x x W))))))
      (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_y x y y (Word.tri y y (Word.tri y x (Word.tri x x W)))) (tie_meet (tie_N12_y x y y (Word.tri y y (Word.tri y x (Word.tri x x W)))) (tie_meet (tie_N23_y (Word.tri x y y) y y (Word.tri y x (Word.tri x x W))) (tie_meet (tie_N12_y (Word.tri x y y) y y (Word.tri y x (Word.tri x x W))) (tie_meet (tie_N23_y (Word.tri (Word.tri x y y) y y) y x (Word.tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (Word.tri x x (Word.tri x x (Word.tri x x W)))) (tie_meet (tie_N23_x (Word.tri x x x) x x (Word.tri x x (Word.tri x x W))) (tie_meet (tie_N12_x (Word.tri x x x) x x (Word.tri x x (Word.tri x x W))) (tie_meet (tie_N23_x (Word.tri (Word.tri x x x) x x) x x (Word.tri x x W)) (tie_meet (tie_N12_x (Word.tri (Word.tri x x x) x x) x x (Word.tri x x W)) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (Word.tri x x W))) (tie_N12_y (Word.tri (Word.tri x y y) y y) y x (Word.tri x x W)))))))) (tie_N23_x x x x (Word.tri x x (Word.tri x x (Word.tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- in either order: `T'.T ~ x^12` -/
theorem loop_T'T (W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y W))))))
      (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (Word.tri x x (Word.tri x y (Word.tri y y W)))) (tie_refl (Word.tri x (Word.tri x x z) (Word.tri x x (Word.tri x y (Word.tri y y W)))))) (tie_meet (tie_F_yxxx (Word.tri x x (Word.tri x y (Word.tri y y W)))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y W))))))))) (tie_meet (tie_meet (tie_F_yxxx (Word.tri z z (Word.tri x x (Word.tri x y (Word.tri y y W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (Word.tri x x (Word.tri x y (Word.tri y y W))))) (tie_meet (tie_N23_x y x (Word.tri x z z) (Word.tri x x (Word.tri x y (Word.tri y y W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (Word.tri x x (Word.tri x y (Word.tri y y W))))) (tie_N23_x y y (Word.tri x x z) (Word.tri x x (Word.tri x y (Word.tri y y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_F_zxxx (Word.tri y y (Word.tri y y W))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (Word.tri y y W))) (tie_meet (tie_N23_x z x (Word.tri x y y) (Word.tri y y W)) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (Word.tri y y W))) (tie_N23_x z z (Word.tri x x y) (Word.tri y y W)))))) (tie_meet (tie_N23_x x x y (Word.tri y y (Word.tri y y W))) (tie_refl (Word.tri x (Word.tri x x y) (Word.tri y y (Word.tri y y W)))))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x x x y (Word.tri y y W))))) (tie_meet (tie_meet (tie_N23_x x x (Word.tri x y y) (Word.tri y y (Word.tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (Word.tri y y (Word.tri y y W)))) (tie_N23_x x z (Word.tri x x y) (Word.tri y y (Word.tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x x y (Word.tri y y (Word.tri y y W))) (tie_refl (Word.tri x (Word.tri x y y) (Word.tri y y (Word.tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- two turns are the centre and the mirror turn: `T.T ~ x^6.T'` -/
theorem loop_TT (W : Word) :
    R (Word.tri x x (Word.tri x y (Word.tri y y (Word.tri x x (Word.tri x y (Word.tri y y W))))))
      (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri y y (Word.tri y x (Word.tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl z) (tie_F_zyyy W))) (tie_meet (tie_F_yxxx (Word.tri z y (Word.tri y y W))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x y (Word.tri y y W))) (tie_meet (tie_N23_x y x (Word.tri x z y) (Word.tri y y W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx y) (tie_refl (Word.tri y y W))) (tie_N23_x y y (Word.tri x x y) (Word.tri y y W))))))) (tie_meet (tie_N23_x x x z (Word.tri y y (Word.tri y x W))) (tie_refl (Word.tri x (Word.tri x x z) (Word.tri y y (Word.tri y x W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x y (Word.tri y y W))))) (tie_meet (tie_meet (tie_N23_x x x (Word.tri x z z) (Word.tri y y (Word.tri y x W))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (Word.tri y y (Word.tri y x W)))) (tie_N23_x x y (Word.tri x x z) (Word.tri y y (Word.tri y x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (Word.tri y y (Word.tri y x W))) (tie_refl (Word.tri x (Word.tri x z z) (Word.tri y y (Word.tri y x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_N23_y y y x W)) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x y y x W)) (tie_meet (tie_N23_y z y (Word.tri y x x) W) (tie_meet (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl W)) (tie_N23_y z z (Word.tri y y x) W)))) (tie_F_zyyy (Word.tri x x W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz in
/-- and `T'.T' ~ x^6.T` -/
theorem loop_T'T' (W : Word) :
    R (Word.tri y y (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y x (Word.tri x x W))))))
      (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x y (Word.tri y y W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (Word.tri y y (Word.tri y x (Word.tri x x W)))) (tie_refl (Word.tri x (Word.tri x x z) (Word.tri y y (Word.tri y x (Word.tri x x W)))))) (tie_meet (tie_F_yxxx (Word.tri y y (Word.tri y x (Word.tri x x W)))) (tie_refl (Word.tri y x (Word.tri x x (Word.tri y y (Word.tri y x (Word.tri x x W))))))))) (tie_meet (tie_meet (tie_F_yxxx (Word.tri z z (Word.tri y y (Word.tri y x (Word.tri x x W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (Word.tri y y (Word.tri y x (Word.tri x x W))))) (tie_meet (tie_N23_x y x (Word.tri x z z) (Word.tri y y (Word.tri y x (Word.tri x x W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (Word.tri y y (Word.tri y x (Word.tri x x W))))) (tie_N23_x y y (Word.tri x x z) (Word.tri y y (Word.tri y x (Word.tri x x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (Word.tri y x (Word.tri x x W)))) (tie_meet (tie_N23_z x z (Word.tri z y y) (Word.tri y x (Word.tri x x W))) (tie_meet (tie_meet (tie_N23_z x x (Word.tri z z y) (Word.tri y x (Word.tri x x W))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (Word.tri y x (Word.tri x x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (Word.tri y x (Word.tri x x W))) (tie_refl (Word.tri z (Word.tri z z y) (Word.tri y x (Word.tri x x W))))) (tie_meet (tie_F_xzzz (Word.tri y x (Word.tri x x W))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z x (Word.tri x x W))) (tie_meet (tie_N23_z x z (Word.tri z y x) (Word.tri x x W)) (tie_meet (tie_meet (tie_N23_z x x (Word.tri z z x) (Word.tri x x W)) (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl (Word.tri x x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z x (Word.tri x x W)) (tie_refl (Word.tri z (Word.tri z z x) (Word.tri x x W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y W) (tie_refl (Word.tri x (Word.tri x x y) W))) (tie_meet (tie_F_zxxx W) (tie_refl (Word.tri z x (Word.tri x x W)))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y W)) (tie_meet (tie_N23_x z x (Word.tri x y y) W) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl W)) (tie_N23_x z z (Word.tri x x y) W)))) (tie_F_zxxx (Word.tri y y W)))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `y^12 ~ x^12`, two squares -/
theorem tie_S12_y (W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y W))))))
      (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z _)
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z _))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `z^12 ~ x^12`, two squares: `tie_S12_y` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem tie_S12_z (W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z W))))))
      (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x W)))))) :=
  tie_S12_y (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

/-! ## The hub classes at count 6: the square, the turn and the mirror turn -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyyyyy ~ xxxxxx` -/
theorem hub6_yyyyyy (W : Word) :
    R (Word.tri y y (Word.tri y y (Word.tri y y W)))
      (Word.tri x x (Word.tri x x (Word.tri x x W))) :=
  tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzzzzz ~ xxxxxx` -/
theorem hub6_zzzzzz (W : Word) :
    R (Word.tri z z (Word.tri z z (Word.tri z z W)))
      (Word.tri x x (Word.tri x x (Word.tri x x W))) :=
  tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y _

include tie_refl tie_meet tie_cong tie_F_xyyy in
/-- `xxyyyz ~ xxxyyy` -/
theorem hub6_xxyyyz (W : Word) :
    R (Word.tri x x (Word.tri y y (Word.tri y z W)))
      (Word.tri x x (Word.tri x y (Word.tri y y W))) :=
  tie_push tie_refl tie_cong (tie_F_yyyz tie_refl tie_meet tie_F_xyyy _)

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- `xyyyzz ~ xxxyyy` -/
theorem hub6_xyyyzz (W : Word) :
    R (Word.tri x y (Word.tri y y (Word.tri z z W)))
      (Word.tri x x (Word.tri x y (Word.tri y y W))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z W)) (tie_meet (tie_N23_y x y (Word.tri y z z) W) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y z) W) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z W) (tie_refl (Word.tri y (Word.tri y y z) W))) (tie_meet (tie_F_xyyy W) (tie_refl (Word.tri x y (Word.tri y y W))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- `yyyzzz ~ xxxyyy` -/
theorem hub6_yyyzzz (W : Word) :
    R (Word.tri y y (Word.tri y z (Word.tri z z W)))
      (Word.tri x x (Word.tri x y (Word.tri y y W))) :=
  tie_meet (tie_F_xyyy (Word.tri z z W)) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z W)) (tie_meet (tie_N23_y x y (Word.tri y z z) W) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y z) W) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z W) (tie_refl (Word.tri y (Word.tri y y z) W))) (tie_meet (tie_F_xyyy W) (tie_refl (Word.tri x y (Word.tri y y W)))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz in
/-- `yyzzzx ~ xxxyyy` -/
theorem hub6_yyzzzx (W : Word) :
    R (Word.tri y y (Word.tri z z (Word.tri z x W)))
      (Word.tri x x (Word.tri x y (Word.tri y y W))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_F_yzzz W)) (tie_meet (tie_F_xyyy (Word.tri z z W)) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z W)) (tie_meet (tie_N23_y x y (Word.tri y z z) W) (tie_meet (tie_meet (tie_N23_y x x (Word.tri y y z) W) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z W) (tie_refl (Word.tri y (Word.tri y y z) W))) (tie_meet (tie_F_xyyy W) (tie_refl (Word.tri x y (Word.tri y y W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx tie_F_yzzz in
/-- `yzzzxx ~ xxxyyy` -/
theorem hub6_yzzzxx (W : Word) :
    R (Word.tri y z (Word.tri z z (Word.tri x x W)))
      (Word.tri x x (Word.tri x y (Word.tri y y W))) :=
  tie_meet (tie_meet (tie_F_yzzz (Word.tri x x W)) (tie_refl (Word.tri y z (Word.tri z z (Word.tri x x W))))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y W) (tie_refl (Word.tri x (Word.tri x x y) W))) (tie_meet (tie_F_zxxx W) (tie_refl (Word.tri z x (Word.tri x x W)))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y W)) (tie_meet (tie_N23_x z x (Word.tri x y y) W) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl W)) (tie_N23_x z z (Word.tri x x y) W)))) (tie_F_zxxx (Word.tri y y W))))

include tie_F_zxxx in
/-- `zxxxyy ~ xxxyyy` -/
theorem hub6_zxxxyy (W : Word) :
    R (Word.tri z x (Word.tri x x (Word.tri y y W)))
      (Word.tri x x (Word.tri x y (Word.tri y y W))) :=
  tie_F_zxxx _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- `zzxxxy ~ xxxyyy` -/
theorem hub6_zzxxxy (W : Word) :
    R (Word.tri z z (Word.tri x x (Word.tri x y W)))
      (Word.tri x x (Word.tri x y (Word.tri y y W))) :=
  tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x x x y W)) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y W)) (tie_meet (tie_N23_x z x (Word.tri x y y) W) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl W)) (tie_N23_x z z (Word.tri x x y) W)))) (tie_F_zxxx (Word.tri y y W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- `zzzxxx ~ xxxyyy` -/
theorem hub6_zzzxxx (W : Word) :
    R (Word.tri z z (Word.tri z x (Word.tri x x W)))
      (Word.tri x x (Word.tri x y (Word.tri y y W))) :=
  tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y W) (tie_refl (Word.tri x (Word.tri x x y) W))) (tie_meet (tie_F_zxxx W) (tie_refl (Word.tri z x (Word.tri x x W)))))) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y W)) (tie_meet (tie_N23_x z x (Word.tri x y y) W) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl W)) (tie_N23_x z z (Word.tri x x y) W)))) (tie_F_zxxx (Word.tri y y W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- `xxxzzz ~ yyyxxx`: `hub6_yyyzzz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub6_xxxzzz (W : Word) :
    R (Word.tri x x (Word.tri x z (Word.tri z z W)))
      (Word.tri y y (Word.tri y x (Word.tri x x W))) :=
  hub6_yyyzzz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `xxzzzy ~ yyyxxx`: `hub6_yyzzzx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub6_xxzzzy (W : Word) :
    R (Word.tri x x (Word.tri z z (Word.tri z y W)))
      (Word.tri y y (Word.tri y x (Word.tri x x W))) :=
  hub6_yyzzzx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy tie_F_xzzz in
/-- `xzzzyy ~ yyyxxx`: `hub6_yzzzxx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub6_xzzzyy (W : Word) :
    R (Word.tri x z (Word.tri z z (Word.tri y y W)))
      (Word.tri y y (Word.tri y x (Word.tri x x W))) :=
  hub6_yzzzxx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy tie_F_xzzz W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- `yxxxzz ~ yyyxxx`: `hub6_xyyyzz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub6_yxxxzz (W : Word) :
    R (Word.tri y x (Word.tri x x (Word.tri z z W)))
      (Word.tri y y (Word.tri y x (Word.tri x x W))) :=
  hub6_xyyyzz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx W

include tie_refl tie_meet tie_cong tie_F_yxxx in
/-- `yyxxxz ~ yyyxxx`: `hub6_xxyyyz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub6_yyxxxz (W : Word) :
    R (Word.tri y y (Word.tri x x (Word.tri x z W)))
      (Word.tri y y (Word.tri y x (Word.tri x x W))) :=
  hub6_xxyyyz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_F_yxxx W

include tie_F_zyyy in
/-- `zyyyxx ~ yyyxxx` -/
theorem hub6_zyyyxx (W : Word) :
    R (Word.tri z y (Word.tri y y (Word.tri x x W)))
      (Word.tri y y (Word.tri y x (Word.tri x x W))) :=
  tie_F_zyyy _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- `zzyyyx ~ yyyxxx`: `hub6_zzxxxy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub6_zzyyyx (W : Word) :
    R (Word.tri z z (Word.tri y y (Word.tri y x W)))
      (Word.tri y y (Word.tri y x (Word.tri x x W))) :=
  hub6_zzxxxy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- `zzzyyy ~ yyyxxx`: `hub6_zzzxxx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub6_zzzyyy (W : Word) :
    R (Word.tri z z (Word.tri z y (Word.tri y y W)))
      (Word.tri y y (Word.tri y x (Word.tri x x W))) :=
  hub6_zzzxxx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy W

end

end Tristar3

#print axioms Tristar3.twist_x_xxy
#print axioms Tristar3.twist_x_yyz
#print axioms Tristar3.twist_x_zzx
#print axioms Tristar3.twist_x_xyx
#print axioms Tristar3.twist_x_yzy
#print axioms Tristar3.twist_x_zxz
#print axioms Tristar3.twist_x_xyy
#print axioms Tristar3.twist_x_yzz
#print axioms Tristar3.twist_x_zxx
#print axioms Tristar3.twist_x_yyx
#print axioms Tristar3.twist_x_zzy
#print axioms Tristar3.twist_x_xxz
#print axioms Tristar3.twist_x_yxy
#print axioms Tristar3.twist_x_zyz
#print axioms Tristar3.twist_x_xzx
#print axioms Tristar3.twist_x_yxx
#print axioms Tristar3.twist_x_zyy
#print axioms Tristar3.twist_x_xzz
#print axioms Tristar3.twist_y_xxy
#print axioms Tristar3.twist_y_yyz
#print axioms Tristar3.twist_y_zzx
#print axioms Tristar3.twist_y_xyx
#print axioms Tristar3.twist_y_yzy
#print axioms Tristar3.twist_y_zxz
#print axioms Tristar3.twist_y_xyy
#print axioms Tristar3.twist_y_yzz
#print axioms Tristar3.twist_y_zxx
#print axioms Tristar3.twist_y_yyx
#print axioms Tristar3.twist_y_zzy
#print axioms Tristar3.twist_y_xxz
#print axioms Tristar3.twist_y_yxy
#print axioms Tristar3.twist_y_zyz
#print axioms Tristar3.twist_y_xzx
#print axioms Tristar3.twist_y_yxx
#print axioms Tristar3.twist_y_zyy
#print axioms Tristar3.twist_y_xzz
#print axioms Tristar3.twist_z_xxy
#print axioms Tristar3.twist_z_yyz
#print axioms Tristar3.twist_z_zzx
#print axioms Tristar3.twist_z_xyx
#print axioms Tristar3.twist_z_yzy
#print axioms Tristar3.twist_z_zxz
#print axioms Tristar3.twist_z_xyy
#print axioms Tristar3.twist_z_yzz
#print axioms Tristar3.twist_z_zxx
#print axioms Tristar3.twist_z_yyx
#print axioms Tristar3.twist_z_zzy
#print axioms Tristar3.twist_z_xxz
#print axioms Tristar3.twist_z_yxy
#print axioms Tristar3.twist_z_zyz
#print axioms Tristar3.twist_z_xzx
#print axioms Tristar3.twist_z_yxx
#print axioms Tristar3.twist_z_zyy
#print axioms Tristar3.twist_z_xzz
#print axioms Tristar3.turn_T_x
#print axioms Tristar3.turn_T_y
#print axioms Tristar3.turn_T_z
#print axioms Tristar3.turn_T'_x
#print axioms Tristar3.turn_T'_y
#print axioms Tristar3.turn_T'_z
#print axioms Tristar3.turn_T_xxy
#print axioms Tristar3.turn_T_yyz
#print axioms Tristar3.turn_T_zzx
#print axioms Tristar3.turn_T_xyx
#print axioms Tristar3.turn_T_yzy
#print axioms Tristar3.turn_T_zxz
#print axioms Tristar3.turn_T_xyy
#print axioms Tristar3.turn_T_yzz
#print axioms Tristar3.turn_T_zxx
#print axioms Tristar3.turn_T_yyx
#print axioms Tristar3.turn_T_zzy
#print axioms Tristar3.turn_T_xxz
#print axioms Tristar3.turn_T_yxy
#print axioms Tristar3.turn_T_zyz
#print axioms Tristar3.turn_T_xzx
#print axioms Tristar3.turn_T_yxx
#print axioms Tristar3.turn_T_zyy
#print axioms Tristar3.turn_T_xzz
#print axioms Tristar3.square_central_y
#print axioms Tristar3.square_central_z
#print axioms Tristar3.square_y_central_x
#print axioms Tristar3.square_y_central_z
#print axioms Tristar3.square_z_central_x
#print axioms Tristar3.square_z_central_y
#print axioms Tristar3.turn_cubed
#print axioms Tristar3.turn_cubed_P
#print axioms Tristar3.loop_TT'
#print axioms Tristar3.loop_T'T
#print axioms Tristar3.loop_TT
#print axioms Tristar3.loop_T'T'
#print axioms Tristar3.tie_S12_y
#print axioms Tristar3.tie_S12_z
#print axioms Tristar3.hub6_yyyyyy
#print axioms Tristar3.hub6_zzzzzz
#print axioms Tristar3.hub6_xxyyyz
#print axioms Tristar3.hub6_xyyyzz
#print axioms Tristar3.hub6_yyyzzz
#print axioms Tristar3.hub6_yyzzzx
#print axioms Tristar3.hub6_yzzzxx
#print axioms Tristar3.hub6_zxxxyy
#print axioms Tristar3.hub6_zzxxxy
#print axioms Tristar3.hub6_zzzxxx
#print axioms Tristar3.hub6_xxxzzz
#print axioms Tristar3.hub6_xxzzzy
#print axioms Tristar3.hub6_xzzzyy
#print axioms Tristar3.hub6_yxxxzz
#print axioms Tristar3.hub6_yyxxxz
#print axioms Tristar3.hub6_zyyyxx
#print axioms Tristar3.hub6_zzyyyx
#print axioms Tristar3.hub6_zzzyyy
