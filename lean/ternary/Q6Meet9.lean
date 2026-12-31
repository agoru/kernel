module

prelude
public import Q6

/-!
# The pairs of count 9 that the cube law and its twin both tie, closed ties of the cube law

Over `Q6`, whose law is in `Prelude3` (the cube clauses and the pull-backs, assumed there). No tie below uses the
square. Nothing here is assumed.

The cube law writes `aaa.b ~ c.aaa`, its twin `a.bbb ~ ccc.a` (`c` the third letter), both with the square. Each ties
`aaa.bbb ~ ccc.aaa`, a cube passing a cube. On the strings of count 9 a computation gives: the cube law and the twin
each have 11583 classes, their meet 18999 and a cube passing a cube with the square 19047, and the pairs that both laws
tie and that a cube passing a cube with the square does not tie are 48. Each is two strings that are tied to no other
string by a cube passing a cube with the square. The relabellings of the letters, each with and without reading the
string backwards, carry the 48 onto themselves in four orbits of twelve. Here each of the 48 is a closed tie
(`meet9_<u>_<v>`), in every context after it, by cube steps (P1). That the twin ties the 48 and that the cube passing a
cube with the square does not are computed, not statements here. A tie of the meet of the two laws is a tie of each.
That these 48 are the whole of what the meet adds at count 9 to a cube passing a cube with the square is computed, and
is no statement here; each tie says that its pair holds, and no more.

Each chain of single steps applies a cube clause or the square at its place, and the words go from one bracketing
to the next by the nestings at letters; a lift or a nesting at a written word is written out as steps at letters.
Each tie says that its pair holds, and no more.
Each step is a cube clause or the square at its place.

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

/-! ## The orbit of `xxxyxxxyy ~ zxxxzzxxx` under the twelve maps -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- `xxxyxxxyy ~ zxxxzzxxx`, in every context `U W` after it: 3 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxxyxxxyy_zxxxzzxxx (U W : Word) :
    R (tri x x (tri x y (tri x x (tri x y (tri y U W)))))
      (tri z x (tri x x (tri z z (tri x x (tri x U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x (tri x y (tri y U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx U)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x U) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x U W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- `xxxyyxxxy ~ zzxxxzxxx`, in every context `U W` after it: 3 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxxyyxxxy_zzxxxzxxx (U W : Word) :
    R (tri x x (tri x y (tri y x (tri x x (tri y U W)))))
      (tri z z (tri x x (tri x z (tri x x (tri x U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y x (tri x x (tri y U W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x x (tri x x (tri y U W)))))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y x) (tri x x (tri y U W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl (tri x x (tri y U W))))) (tie_N23_x z z (tri x x x) (tri x x (tri y U W)))) (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x (tri y U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x y U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx U)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x z (tri x x U) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x U W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- `xxxzxxxzz ~ yxxxyyxxx`, in every context `U W` after it: `meet9_xxxyxxxyy_zxxxzzxxx` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxxzxxxzz_yxxxyyxxx (U W : Word) :
    R (tri x x (tri x z (tri x x (tri x z (tri z U W)))))
      (tri y x (tri x x (tri y y (tri x x (tri x U W))))) :=
  meet9_xxxyxxxyy_zxxxzzxxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx in
/-- `xxxzzxxxz ~ yyxxxyxxx`, in every context `U W` after it: `meet9_xxxyyxxxy_zzxxxzxxx` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxxzzxxxz_yyxxxyxxx (U W : Word) :
    R (tri x x (tri x z (tri z x (tri x x (tri z U W)))))
      (tri y y (tri x x (tri x y (tri x x (tri x U W))))) :=
  meet9_xxxyyxxxy_zzxxxzxxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx U W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- `xxyyyxyyy ~ yyyzzyyyz`, in every context `U W` after it: 3 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxyyyxyyy_yyyzzyyyz (U W : Word) :
    R (tri x x (tri y y (tri y x (tri y y (tri y U W)))))
      (tri y y (tri y z (tri z y (tri y y (tri z U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri y y (tri y U W))))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y x) (tri y y (tri y U W))))) (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl (tri y y (tri y U W))))) (tie_N23_y x y (tri y z x) (tri y y (tri y U W)))) (tie_push tie_refl tie_cong (tie_N23_z y y x (tri y y (tri y U W))))) (tie_F_xyyy (tri z x (tri y y (tri y U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z x (tri y y U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_xyyy U) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y z U) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y U W))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz in
/-- `xxzzzxzzz ~ zzzyyzzzy`, in every context `U W` after it: `meet9_xxyyyxyyy_yyyzzyyyz` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxzzzxzzz_zzzyyzzzy (U W : Word) :
    R (tri x x (tri z z (tri z x (tri z z (tri z U W)))))
      (tri z z (tri z y (tri y z (tri z z (tri y U W))))) :=
  meet9_xxyyyxyyy_yyyzzyyyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_xzzz U W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- `xyyyxxyyy ~ yyyzyyyzz`, in every context `U W` after it: 3 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xyyyxxyyy_yyyzyyyzz (U W : Word) :
    R (tri x y (tri y y (tri x x (tri y y (tri y U W)))))
      (tri y y (tri y z (tri y y (tri y z (tri z U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy (tri x x (tri y y (tri y U W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xyyy U) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x y (tri y z U) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y U W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z U W))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz in
/-- `xzzzxxzzz ~ zzzyzzzyy`, in every context `U W` after it: `meet9_xyyyxxyyy_yyyzyyyzz` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xzzzxxzzz_zzzyzzzyy (U W : Word) :
    R (tri x z (tri z z (tri x x (tri z z (tri z U W)))))
      (tri z z (tri z y (tri z z (tri z y (tri y U W))))) :=
  meet9_xyyyxxyyy_yyyzyyyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_xzzz U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- `yyyxxyyyx ~ zzyyyzyyy`, in every context `U W` after it: `meet9_xxxyyxxxy_zzxxxzxxx` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem meet9_yyyxxyyyx_zzyyyzyyy (U W : Word) :
    R (tri y y (tri y x (tri x y (tri y y (tri x U W)))))
      (tri z z (tri y y (tri y z (tri y y (tri y U W))))) :=
  meet9_xxxyyxxxy_zzxxxzxxx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- `yyyxyyyxx ~ zyyyzzyyy`, in every context `U W` after it: `meet9_xxxyxxxyy_zxxxzzxxx` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem meet9_yyyxyyyxx_zyyyzzyyy (U W : Word) :
    R (tri y y (tri y x (tri y y (tri y x (tri x U W)))))
      (tri z y (tri y y (tri z z (tri y y (tri y U W))))) :=
  meet9_xxxyxxxyy_zxxxzzxxx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zyyy U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz in
/-- `yyzzzyzzz ~ zzzxxzzzx`, in every context `U W` after it: `meet9_xxyyyxyyy_yyyzzyyyz` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem meet9_yyzzzyzzz_zzzxxzzzx (U W : Word) :
    R (tri y y (tri z z (tri z y (tri z z (tri z U W)))))
      (tri z z (tri z x (tri x z (tri z z (tri x U W))))) :=
  meet9_xxyyyxyyy_yyyzzyyyz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_yzzz U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz in
/-- `yzzzyyzzz ~ zzzxzzzxx`, in every context `U W` after it: `meet9_xyyyxxyyy_yyyzyyyzz` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem meet9_yzzzyyzzz_zzzxzzzxx (U W : Word) :
    R (tri y z (tri z z (tri y y (tri z z (tri z U W)))))
      (tri z z (tri z x (tri z z (tri z x (tri x U W))))) :=
  meet9_xyyyxxyyy_yyyzyyyzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_yzzz U W

/-! ## The orbit of `xxxyxxxzz ~ yxxxzzyyy` under the twelve maps -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `xxxyxxxzz ~ yxxxzzyyy`, in every context `U W` after it: 5 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxxyxxxzz_yxxxzzyyy (U W : Word) :
    R (tri x x (tri x y (tri x x (tri x z (tri z U W)))))
      (tri y x (tri x x (tri z z (tri y y (tri y U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z U W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x z) (tri z U W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z U W))))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x z z) (tri z U W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xzzz U) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x z (tri z y U) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z U W)))))
  (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz (tri y U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y (tri y U W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z y) (tri y U W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri y U W))))) (tie_push tie_refl tie_cong (tie_N23_z x z (tri z y y) (tri y U W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y (tri y U W)))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z (tri y y (tri y U W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz in
/-- `xxxyyzzzx ~ yyzzzxzzz`, in every context `U W` after it: 5 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxxyyzzzx_yyzzzxzzz (U W : Word) :
    R (tri x x (tri x y (tri y z (tri z z (tri x U W)))))
      (tri y y (tri z z (tri z x (tri z z (tri z U W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri z z (tri z U W))) (tie_refl (tri y (tri y y z) (tri z z (tri z U W))))) (tie_meet (tie_F_xyyy (tri z z (tri z U W))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_z y z (tri z x U) W) (tie_meet (tie_meet (tie_N23_z y y (tri z z U) W) (tie_cong (tie_refl y) (tie_F_yzzz U) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z z z U W)))) (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z U W))))))) (tie_meet (tie_meet (tie_F_xyyy (tri z z (tri z z (tri z U W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri z z (tri z U W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri z z (tri z U W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z z (tri z U W)))) (tie_N23_y x x (tri y y z) (tri z z (tri z U W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_F_yzzz (tri z z (tri z U W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- `xxxzxxxyy ~ zxxxyyzzz`, in every context `U W` after it: `meet9_xxxyxxxzz_yxxxzzyyy` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxxzxxxyy_zxxxyyzzz (U W : Word) :
    R (tri x x (tri x z (tri x x (tri x y (tri y U W)))))
      (tri z x (tri x x (tri y y (tri z z (tri z U W))))) :=
  meet9_xxxyxxxzz_yxxxzzyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xyyy U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `xxxzzyyyx ~ zzyyyxyyy`, in every context `U W` after it: `meet9_xxxyyzzzx_yyzzzxzzz` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxxzzyyyx_zzyyyxyyy (U W : Word) :
    R (tri x x (tri x z (tri z y (tri y y (tri x U W)))))
      (tri z z (tri y y (tri y x (tri y y (tri y U W))))) :=
  meet9_xxxyyzzzx_yyzzzxzzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_xzzz tie_F_zyyy U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- `xxyyyzyyy ~ zzzxxyyyz`, in every context `U W` after it: 5 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxyyyzyyy_zzzxxyyyz (U W : Word) :
    R (tri x x (tri y y (tri y z (tri y y (tri y U W)))))
      (tri z z (tri z x (tri x y (tri y y (tri z U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri y y (tri y U W))))) (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y y (tri y U W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y (tri y U W)))))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri y y (tri y U W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y (tri y U W))))) (tie_N23_x z z (tri x x y) (tri y y (tri y U W)))) (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y (tri y U W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xyyy U) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x y (tri y z U) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y U W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `xxzzzyzzz ~ yyyxxzzzy`, in every context `U W` after it: `meet9_xxyyyzyyy_zzzxxyyyz` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxzzzyzzz_yyyxxzzzy (U W : Word) :
    R (tri x x (tri z z (tri z y (tri z z (tri z U W)))))
      (tri y y (tri y x (tri x z (tri z z (tri y U W))))) :=
  meet9_xxyyyzyyy_zzzxxyyyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz in
/-- `xyyyzzxxx ~ yyyxyyyzz`, in every context `U W` after it: 5 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xyyyzzxxx_yyyxyyyzz (U W : Word) :
    R (tri x y (tri y y (tri z z (tri x x (tri x U W)))))
      (tri y y (tri y x (tri y y (tri y z (tri z U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy (tri z z (tri x x (tri x U W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x (tri x U W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x x) (tri x U W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_refl (tri x U W))))) (tie_push tie_refl tie_cong (tie_N23_z y y (tri z z x) (tri x U W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z x (tri x U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri x U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz U))
  (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y (tri z z U) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri z U W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri z U W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri z U W))))) (tie_push tie_refl tie_cong (tie_N23_y y x (tri y y z) (tri z U W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z U W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `xzzzyyxxx ~ zzzxzzzyy`, in every context `U W` after it: `meet9_xyyyzzxxx_yyyxyyyzz` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xzzzyyxxx_zzzxzzzyy (U W : Word) :
    R (tri x z (tri z z (tri y y (tri x x (tri x U W)))))
      (tri z z (tri z x (tri z z (tri z y (tri y U W))))) :=
  meet9_xyyyzzxxx_yyyxyyyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_xzzz tie_F_zyyy U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- `yyxxxzxxx ~ zzzyyxxxz`, in every context `U W` after it: `meet9_xxyyyzyyy_zzzxxyyyz` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem meet9_yyxxxzxxx_zzzyyxxxz (U W : Word) :
    R (tri y y (tri x x (tri x z (tri x x (tri x U W)))))
      (tri z z (tri z y (tri y x (tri x x (tri z U W))))) :=
  meet9_xxyyyzyyy_zzzxxyyyz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_yxxx U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- `yyyzyyyxx ~ zyyyxxzzz`, in every context `U W` after it: `meet9_xxxyxxxzz_yxxxzzyyy` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem meet9_yyyzyyyxx_zyyyxxzzz (U W : Word) :
    R (tri y y (tri y z (tri y y (tri y x (tri x U W)))))
      (tri z y (tri y y (tri x x (tri z z (tri z U W))))) :=
  meet9_xxxyxxxzz_yxxxzzyyy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_yxxx U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz in
/-- `yyyzzxxxy ~ zzxxxyxxx`, in every context `U W` after it: `meet9_xxxyyzzzx_yyzzzxzzz` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem meet9_yyyzzxxxy_zzxxxyxxx (U W : Word) :
    R (tri y y (tri y z (tri z x (tri x x (tri y U W)))))
      (tri z z (tri x x (tri x y (tri x x (tri x U W))))) :=
  meet9_xxxyyzzzx_yyzzzxzzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_N23_x tie_F_yzzz tie_F_zxxx U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz in
/-- `yzzzxxyyy ~ zzzyzzzxx`, in every context `U W` after it: `meet9_xyyyzzxxx_yyyxyyyzz` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem meet9_yzzzxxyyy_zzzyzzzxx (U W : Word) :
    R (tri y z (tri z z (tri x x (tri y y (tri y U W)))))
      (tri z z (tri z y (tri z z (tri z x (tri x U W))))) :=
  meet9_xyyyzzxxx_yyyxyyyzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_N23_x tie_F_yzzz tie_F_zxxx U W

/-! ## The orbit of `xxxyyxxxz ~ yyxxxzyyy` under the twelve maps -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- `xxxyyxxxz ~ yyxxxzyyy`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxxyyxxxz_yyxxxzyyy (U W : Word) :
    R (tri x x (tri x y (tri y x (tri x x (tri z U W)))))
      (tri y y (tri x x (tri x z (tri y y (tri y U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx U)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x U) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x (tri x U W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y x x) (tri x U W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet
  (tie_F_zyyy x)) (tie_refl (tri x U W))))) (tie_push tie_refl tie_cong (tie_N23_y x z (tri y y x) (tri x U W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y x (tri x U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri x U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy U)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z (tri y y U) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y U W))))) (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z (tri y y (tri y U W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri y y (tri y U W)))))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri y y (tri y U W))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri y y (tri y U W))))) (tie_N23_x y y (tri x x z) (tri y y (tri y U W))))
    (tie_push tie_refl tie_cong (tie_N23_x x x z (tri y y (tri y U W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz in
/-- `xxxyzzzxx ~ yzzzxxzzz`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxxyzzzxx_yzzzxxzzz (U W : Word) :
    R (tri x x (tri x y (tri z z (tri z x (tri x U W)))))
      (tri y z (tri z z (tri x x (tri z z (tri z U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri x U W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x U) W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz U)) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y (tri z z U) W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z U W)))) (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri z z (tri z U W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri z z (tri z U W))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri z z (tri z U W)))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri z z (tri z U W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri z z (tri z U W))) (tie_push tie_refl tie_cong (tie_N23_x x x y (tri z z (tri z U W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri z z (tri z U W)))))
    (tie_back tie_refl tie_meet (tie_F_yzzz (tri x x (tri z z (tri z U W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy in
/-- `xxxzyyyxx ~ zyyyxxyyy`, in every context `U W` after it: `meet9_xxxyzzzxx_yzzzxxzzz` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxxzyyyxx_zyyyxxyyy (U W : Word) :
    R (tri x x (tri x z (tri y y (tri y x (tri x U W)))))
      (tri z y (tri y y (tri x x (tri y y (tri y U W))))) :=
  meet9_xxxyzzzxx_yzzzxxzzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_zyyy U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz in
/-- `xxxzzxxxy ~ zzxxxyzzz`, in every context `U W` after it: `meet9_xxxyyxxxz_yyxxxzyyy` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxxzzxxxy_zzxxxyzzz (U W : Word) :
    R (tri x x (tri x z (tri z x (tri x x (tri y U W)))))
      (tri z z (tri x x (tri x y (tri z z (tri z U W))))) :=
  meet9_xxxyyxxxz_yyxxxzyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yzzz U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- `xxyyyzxxx ~ yyyxxyyyz`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxyyyzxxx_yyyxxyyyz (U W : Word) :
    R (tri x x (tri y y (tri y z (tri x x (tri x U W)))))
      (tri y y (tri y x (tri x y (tri y y (tri z U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri x x (tri x U W))))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri x x (tri x U W))))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri x x (tri x U W))))) (tie_N23_y x y (tri y z z) (tri x x (tri x U W)))) (tie_push tie_refl tie_cong (tie_N23_z y y z (tri x x (tri x U W))))) (tie_F_xyyy (tri z z (tri x x (tri x U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zxxx U) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z x (tri x y U) W)))) (tie_push
  tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y U W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y z (tri x x y) (tri y U W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_zxxx y) (tie_refl (tri y U W))))) (tie_push tie_refl tie_cong (tie_N23_x y x (tri x y y) (tri y U W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y U W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y U) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xyyy U) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x y (tri y z U) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y U W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `xxzzzyxxx ~ zzzxxzzzy`, in every context `U W` after it: `meet9_xxyyyzxxx_yyyxxyyyz` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxzzzyxxx_zzzxxzzzy (U W : Word) :
    R (tri x x (tri z z (tri z y (tri x x (tri x U W)))))
      (tri z z (tri z x (tri x z (tri z z (tri y U W))))) :=
  meet9_xxyyyzxxx_yyyxxyyyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz in
/-- `xyyyzzyyy ~ zzzxyyyzz`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xyyyzzyyy_zzzxyyyzz (U W : Word) :
    R (tri x y (tri y y (tri z z (tri y y (tri y U W)))))
      (tri z z (tri z x (tri y y (tri y z (tri z U W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy (tri z z (tri y y (tri y U W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz (tri y y (tri y U W)))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri y y (tri y U W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri y y (tri y U W)))) (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri y y (tri y U W))))) (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) (tri y y (tri y U W))) (tie_push tie_refl tie_cong (tie_N23_x z z x (tri y y (tri y U W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yzzz (tri x x (tri y y (tri y U W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y U W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y U) W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xyyy U) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x y (tri y z U) W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y U W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z U W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `xzzzyyzzz ~ yyyxzzzyy`, in every context `U W` after it: `meet9_xyyyzzyyy_zzzxyyyzz` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xzzzyyzzz_yyyxzzzyy (U W : Word) :
    R (tri x z (tri z z (tri y y (tri z z (tri z U W)))))
      (tri y y (tri y x (tri z z (tri z y (tri y U W))))) :=
  meet9_xyyyzzyyy_zzzxyyyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_xzzz tie_F_zyyy U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `yxxxzzxxx ~ zzzyxxxzz`, in every context `U W` after it: `meet9_xyyyzzyyy_zzzxyyyzz` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem meet9_yxxxzzxxx_zzzyxxxzz (U W : Word) :
    R (tri y x (tri x x (tri z z (tri x x (tri x U W)))))
      (tri z z (tri z y (tri x x (tri x z (tri z U W))))) :=
  meet9_xyyyzzyyy_zzzxyyyzz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- `yyyzxxxyy ~ zxxxyyxxx`, in every context `U W` after it: `meet9_xxxyzzzxx_yzzzxxzzz` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem meet9_yyyzxxxyy_zxxxyyxxx (U W : Word) :
    R (tri y y (tri y z (tri x x (tri x y (tri y U W)))))
      (tri z x (tri x x (tri y y (tri x x (tri x U W))))) :=
  meet9_xxxyzzzxx_yzzzxxzzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_N23_x tie_F_xyyy tie_F_zxxx U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `yyyzzyyyx ~ zzyyyxzzz`, in every context `U W` after it: `meet9_xxxyyxxxz_yyxxxzyyy` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem meet9_yyyzzyyyx_zzyyyxzzz (U W : Word) :
    R (tri y y (tri y z (tri z y (tri y y (tri x U W)))))
      (tri z z (tri y y (tri y x (tri z z (tri z U W))))) :=
  meet9_xxxyyxxxz_yyxxxzyyy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xzzz U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz in
/-- `yyzzzxyyy ~ zzzyyzzzx`, in every context `U W` after it: `meet9_xxyyyzxxx_yyyxxyyyz` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem meet9_yyzzzxyyy_zzzyyzzzx (U W : Word) :
    R (tri y y (tri z z (tri z x (tri y y (tri y U W)))))
      (tri z z (tri z y (tri y z (tri z z (tri x U W))))) :=
  meet9_xxyyyzxxx_yyyxxyyyz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_N23_x tie_F_xyyy tie_F_yzzz U W

/-! ## The orbit of `xxxyyzzzy ~ zzyyyzxxx` under the twelve maps -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- `xxxyyzzzy ~ zzyyyzxxx`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxxyyzzzy_zzyyyzxxx (U W : Word) :
    R (tri x x (tri x y (tri y z (tri z z (tri y U W)))))
      (tri z z (tri y y (tri y z (tri x x (tri x U W))))) :=
  tie_meet (tie_F_zxxx (tri y z (tri z z (tri y U W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x z (tri z z (tri y U W)))) (tie_meet (tie_N23_x z x (tri x y z) (tri z z (tri y U W))) (tie_meet (tie_meet (tie_N23_x z z (tri x x z) (tri z z (tri y U W))) (tie_cong (tie_refl z) (tie_F_zxxx z) (tie_refl (tri z z (tri y U W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x z (tri z z (tri y U W))) (tie_refl (tri x (tri x x z) (tri z z (tri y U W))))) (tie_meet (tie_F_yxxx (tri z z (tri y U W))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri y U W))) (tie_meet (tie_N23_x y x (tri x z z) (tri y U W)) (tie_meet (tie_meet (tie_N23_x y y (tri x x z) (tri y U W)) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri y U W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri y U W)) (tie_refl (tri x (tri x x z) (tri y U W)))) (tie_meet (tie_F_yxxx (tri y U W)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_y x x U W)) (tie_meet (tie_N23_x y x (tri x y U) W) (tie_meet (tie_meet (tie_N23_x y z (tri x x U) W) (tie_cong (tie_refl y) (tie_F_zxxx U) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x x x U W)))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- `xxxyzzzyy ~ zyyyzzxxx`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxxyzzzyy_zyyyzzxxx (U W : Word) :
    R (tri x x (tri x y (tri z z (tri z y (tri y U W)))))
      (tri z y (tri y y (tri z z (tri x x (tri x U W))))) :=
  tie_meet (tie_F_zxxx (tri z z (tri z y (tri y U W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_z x x z (tri z y (tri y U W)))) (tie_meet (tie_N23_x z x (tri x z z) (tri z y (tri y U W))) (tie_meet (tie_meet (tie_N23_x z y (tri x x z) (tri z y (tri y U W))) (tie_cong (tie_refl z) (tie_F_yxxx z) (tie_refl (tri z y (tri y U W))))) (tie_cong (tie_refl z) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z y (tri y U W))) (tie_refl (tri x (tri x x z) (tri z y (tri y U W))))) (tie_meet (tie_F_yxxx (tri z y (tri y U W))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x y (tri y U W))) (tie_meet (tie_N23_x y x (tri x z y) (tri y U W)) (tie_meet (tie_meet (tie_N23_x y y (tri x x y) (tri y U W)) (tie_cong (tie_refl y) (tie_F_yxxx y) (tie_refl (tri y U W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x y (tri y U W)) (tie_refl (tri x (tri x x y) (tri y U W)))) (tie_meet (tie_F_zxxx (tri y U W)) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x U W)) (tie_meet (tie_N23_x z x (tri x y U) W) (tie_meet (tie_meet (tie_N23_x z z (tri x x U) W) (tie_cong (tie_refl z) (tie_F_zxxx U) (tie_refl W))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x x x U W)))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- `xxxzyyyzz ~ yzzzyyxxx`, in every context `U W` after it: `meet9_xxxyzzzyy_zyyyzzxxx` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxxzyyyzz_yzzzyyxxx (U W : Word) :
    R (tri x x (tri x z (tri y y (tri y z (tri z U W)))))
      (tri y z (tri z z (tri y y (tri x x (tri x U W))))) :=
  meet9_xxxyzzzyy_zyyyzzxxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- `xxxzzyyyz ~ yyzzzyxxx`, in every context `U W` after it: `meet9_xxxyyzzzy_zzyyyzxxx` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxxzzyyyz_yyzzzyxxx (U W : Word) :
    R (tri x x (tri x z (tri z y (tri y y (tri z U W)))))
      (tri y y (tri z z (tri z y (tri x x (tri x U W))))) :=
  meet9_xxxyyzzzy_zzyyyzxxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- `xxyyyxzzz ~ zzzyyxxxy`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xxyyyxzzz_zzzyyxxxy (U W : Word) :
    R (tri x x (tri y y (tri y x (tri z z (tri z U W)))))
      (tri z z (tri z y (tri y x (tri x x (tri y U W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri x x (tri y U W))) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x (tri y U W))) (tie_meet (tie_N23_z y z (tri z x x) (tri y U W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri y U W))) (tie_N23_z y y (tri z z x) (tri y U W)))))) (tie_meet (tie_N23_z z z x (tri x x (tri y U W))) (tie_refl (tri z (tri z z x) (tri x x (tri y U W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri y U W)) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_y z z U W)) (tie_meet (tie_N23_z y z (tri z y U) W) (tie_meet (tie_cong (tie_refl y) (tie_F_xzzz U) (tie_refl W)) (tie_N23_z y x (tri z z U) W))))) (tie_meet (tie_N23_z z z x (tri y U W)) (tie_refl (tri z (tri z z x) (tri y U W))))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z z z U W)))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z x (tri x x (tri y U W)))) (tie_meet (tie_N23_z x z (tri z y x) (tri x x (tri y U W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl (tri x x (tri y U W)))) (tie_N23_z x x (tri z z x) (tri x x (tri y U W)))))) (tie_F_xzzz (tri y x (tri x x (tri y U W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- `xxzzzxyyy ~ yyyzzxxxz`, in every context `U W` after it: `meet9_xxyyyxzzz_zzzyyxxxy` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xxzzzxyyy_yyyzzxxxz (U W : Word) :
    R (tri x x (tri z z (tri z x (tri y y (tri y U W)))))
      (tri y y (tri y z (tri z x (tri x x (tri z U W))))) :=
  meet9_xxyyyxzzz_zzzyyxxxy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_xyyy tie_F_zyyy U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- `xyyyxxzzz ~ zzzyxxxyy`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
passing a cube with the square does not (in a model) -/
theorem meet9_xyyyxxzzz_zzzyxxxyy (U W : Word) :
    R (tri x y (tri y y (tri x x (tri z z (tri z U W)))))
      (tri z z (tri z y (tri x x (tri x y (tri y U W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri x y (tri y U W))) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z y (tri y U W))) (tie_meet (tie_N23_z y z (tri z x y) (tri y U W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz y) (tie_refl (tri y U W))) (tie_N23_z y y (tri z z y) (tri y U W)))))) (tie_meet (tie_N23_z z z x (tri x y (tri y U W))) (tie_refl (tri z (tri z z x) (tri x y (tri y U W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_xzzz (tri y U W)) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z U W)) (tie_meet (tie_N23_z x z (tri z y U) W) (tie_meet (tie_cong (tie_refl x) (tie_F_xzzz U) (tie_refl W)) (tie_N23_z x x (tri z z U) W))))) (tie_meet (tie_N23_z z z y (tri y U W)) (tie_refl (tri z (tri z z y) (tri y U W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z U W)))))) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_x z z x (tri x y (tri y U W)))) (tie_meet (tie_N23_z x z (tri z x x) (tri x y (tri y U W))) (tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl (tri x y (tri y U W)))) (tie_N23_z x y (tri z z x) (tri x y (tri y U W)))))) (tie_F_xzzz (tri x x (tri x y (tri y U W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- `xzzzxxyyy ~ yyyzxxxzz`, in every context `U W` after it: `meet9_xyyyxxzzz_zzzyxxxyy` read at the relabelling
`swap_yz` (`y` and `z` exchanged), one application -/
theorem meet9_xzzzxxyyy_yyyzxxxzz (U W : Word) :
    R (tri x z (tri z z (tri x x (tri y y (tri y U W)))))
      (tri y y (tri y z (tri x x (tri x z (tri z U W))))) :=
  meet9_xyyyxxzzz_zzzyxxxyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_xyyy tie_F_zyyy U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- `yxxxyyzzz ~ zzzxyyyxx`, in every context `U W` after it: `meet9_xyyyxxzzz_zzzyxxxyy` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem meet9_yxxxyyzzz_zzzxyyyxx (U W : Word) :
    R (tri y x (tri x x (tri y y (tri z z (tri z U W)))))
      (tri z z (tri z x (tri y y (tri y x (tri x U W))))) :=
  meet9_xyyyxxzzz_zzzyxxxyy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_yzzz tie_F_xzzz U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz in
/-- `yyxxxyzzz ~ zzzxxyyyx`, in every context `U W` after it: `meet9_xxyyyxzzz_zzzyyxxxy` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem meet9_yyxxxyzzz_zzzxxyyyx (U W : Word) :
    R (tri y y (tri x x (tri x y (tri z z (tri z U W)))))
      (tri z z (tri z x (tri x y (tri y y (tri x U W))))) :=
  meet9_xxyyyxzzz_zzzyyxxxy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_yzzz tie_F_xzzz U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- `yyyxxzzzx ~ zzxxxzyyy`, in every context `U W` after it: `meet9_xxxyyzzzy_zzyyyzxxx` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem meet9_yyyxxzzzx_zzxxxzyyy (U W : Word) :
    R (tri y y (tri y x (tri x z (tri z z (tri x U W)))))
      (tri z z (tri x x (tri x z (tri y y (tri y U W))))) :=
  meet9_xxxyyzzzy_zzyyyzxxx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy U W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- `yyyxzzzxx ~ zxxxzzyyy`, in every context `U W` after it: `meet9_xxxyzzzyy_zyyyzzxxx` read at the relabelling
`swap_xy` (`x` and `y` exchanged), one application -/
theorem meet9_yyyxzzzxx_zxxxzzyyy (U W : Word) :
    R (tri y y (tri y x (tri z z (tri z x (tri x U W)))))
      (tri z x (tri x x (tri z z (tri y y (tri y U W))))) :=
  meet9_xxxyzzzyy_zyyyzzxxx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy U W

end

end Tristar3

#print axioms Tristar3.meet9_xxxyxxxyy_zxxxzzxxx
#print axioms Tristar3.meet9_xxxyyxxxy_zzxxxzxxx
#print axioms Tristar3.meet9_xxxzxxxzz_yxxxyyxxx
#print axioms Tristar3.meet9_xxxzzxxxz_yyxxxyxxx
#print axioms Tristar3.meet9_xxyyyxyyy_yyyzzyyyz
#print axioms Tristar3.meet9_xxzzzxzzz_zzzyyzzzy
#print axioms Tristar3.meet9_xyyyxxyyy_yyyzyyyzz
#print axioms Tristar3.meet9_xzzzxxzzz_zzzyzzzyy
#print axioms Tristar3.meet9_yyyxxyyyx_zzyyyzyyy
#print axioms Tristar3.meet9_yyyxyyyxx_zyyyzzyyy
#print axioms Tristar3.meet9_yyzzzyzzz_zzzxxzzzx
#print axioms Tristar3.meet9_yzzzyyzzz_zzzxzzzxx
#print axioms Tristar3.meet9_xxxyxxxzz_yxxxzzyyy
#print axioms Tristar3.meet9_xxxyyzzzx_yyzzzxzzz
#print axioms Tristar3.meet9_xxxzxxxyy_zxxxyyzzz
#print axioms Tristar3.meet9_xxxzzyyyx_zzyyyxyyy
#print axioms Tristar3.meet9_xxyyyzyyy_zzzxxyyyz
#print axioms Tristar3.meet9_xxzzzyzzz_yyyxxzzzy
#print axioms Tristar3.meet9_xyyyzzxxx_yyyxyyyzz
#print axioms Tristar3.meet9_xzzzyyxxx_zzzxzzzyy
#print axioms Tristar3.meet9_yyxxxzxxx_zzzyyxxxz
#print axioms Tristar3.meet9_yyyzyyyxx_zyyyxxzzz
#print axioms Tristar3.meet9_yyyzzxxxy_zzxxxyxxx
#print axioms Tristar3.meet9_yzzzxxyyy_zzzyzzzxx
#print axioms Tristar3.meet9_xxxyyxxxz_yyxxxzyyy
#print axioms Tristar3.meet9_xxxyzzzxx_yzzzxxzzz
#print axioms Tristar3.meet9_xxxzyyyxx_zyyyxxyyy
#print axioms Tristar3.meet9_xxxzzxxxy_zzxxxyzzz
#print axioms Tristar3.meet9_xxyyyzxxx_yyyxxyyyz
#print axioms Tristar3.meet9_xxzzzyxxx_zzzxxzzzy
#print axioms Tristar3.meet9_xyyyzzyyy_zzzxyyyzz
#print axioms Tristar3.meet9_xzzzyyzzz_yyyxzzzyy
#print axioms Tristar3.meet9_yxxxzzxxx_zzzyxxxzz
#print axioms Tristar3.meet9_yyyzxxxyy_zxxxyyxxx
#print axioms Tristar3.meet9_yyyzzyyyx_zzyyyxzzz
#print axioms Tristar3.meet9_yyzzzxyyy_zzzyyzzzx
#print axioms Tristar3.meet9_xxxyyzzzy_zzyyyzxxx
#print axioms Tristar3.meet9_xxxyzzzyy_zyyyzzxxx
#print axioms Tristar3.meet9_xxxzyyyzz_yzzzyyxxx
#print axioms Tristar3.meet9_xxxzzyyyz_yyzzzyxxx
#print axioms Tristar3.meet9_xxyyyxzzz_zzzyyxxxy
#print axioms Tristar3.meet9_xxzzzxyyy_yyyzzxxxz
#print axioms Tristar3.meet9_xyyyxxzzz_zzzyxxxyy
#print axioms Tristar3.meet9_xzzzxxyyy_yyyzxxxzz
#print axioms Tristar3.meet9_yxxxyyzzz_zzzxyyyxx
#print axioms Tristar3.meet9_yyxxxyzzz_zzzxxyyyx
#print axioms Tristar3.meet9_yyyxxzzzx_zzxxxzyyy
#print axioms Tristar3.meet9_yyyxzzzxx_zxxxzzyyy
