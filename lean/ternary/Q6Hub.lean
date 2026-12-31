module

prelude
public import Q6Rows

/-!
# The hub ties of the cube law at counts 9 and 12, closed ties

* **Count 9**: words of count 9, each tied to `x^9`, `y^9` or `z^9`, the power of one letter, by its own chain, none
  as the image of another.
* **Count 12**: words tied to `x^12` (the square of the centre, `~ T.T'`), each by its own chain: products of four
  cubes, products of two doubles and two mirror doubles (`D.D.D'.D'` and its three cyclic rotations), and products of
  two palindromes between a double and a mirror double (`A.D'.A.D` and its three cyclic rotations). The list, as
  written, is closed under the permutations of the three letters.

Each tie says that its pair holds, and no more: no statement here says a list is a whole class.

The doubles are `xxy`, `yyz`, `zzx`, `xyy`, `yzz`, `zxx`, the mirror doubles `yyx`, `zzy`, `xxz`, `yxx`, `zyy`, `xzz`,
the palindromes `aba`. That the hubs are apart is a separation in Q6, not stated here.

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

/-! ## The hub classes of `x^9`, `y^9` and `z^9` at count 9, each word by its own chain -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxxyyyyyy ~ x^9` -/
theorem hub9_xxxyyyyyy (P W : Word) :
    R (tri x x (tri x y (tri y y (tri y y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_y x y y (tri y y (tri y P W))) (tie_meet (tie_N12_y x y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri x y y) y y) y P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl P) (tie_refl W)) (tie_N12_y (tri (tri x y y) y y) y P W))))))) (tie_N23_x x x x (tri x x (tri x P W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxxzzzzzz ~ x^9`: `hub9_xxxyyyyyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xxxzzzzzz (P W : Word) :
    R (tri x x (tri x z (tri z z (tri z z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_xxxyyyyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxyyyyyyx ~ x^9` -/
theorem hub9_xxyyyyyyx (P W : Word) :
    R (tri x x (tri y y (tri y y (tri y y (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z _)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxyyyzyyy ~ x^9` -/
theorem hub9_xxyyyzyyy (P W : Word) :
    R (tri x x (tri y y (tri y z (tri y y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_xyyy (tri y y (tri y P W))) (tie_meet (tie_N23_y x y y (tri y y (tri y P W))) (tie_meet (tie_N12_y x y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri x y y) y y) y P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl P) (tie_refl W)) (tie_N12_y (tri (tri x y y) y y) y P W))))))) (tie_N23_x x x x (tri x x (tri x P W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxzzzyzzz ~ x^9`: `hub9_xxyyyzyyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xxzzzyzzz (P W : Word) :
    R (tri x x (tri z z (tri z y (tri z z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_xxyyyzyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxzzzzzzx ~ x^9`: `hub9_xxyyyyyyx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xxzzzzzzx (P W : Word) :
    R (tri x x (tri z z (tri z z (tri z z (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_xxyyyyyyx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xyyyyyyxx ~ x^9` -/
theorem hub9_xyyyyyyxx (P W : Word) :
    R (tri x y (tri y y (tri y y (tri y x (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_N23_y x y y (tri y y (tri y x (tri x P W)))) (tie_meet (tie_N12_y x y y (tri y y (tri y x (tri x P W)))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x (tri x P W))) (tie_meet (tie_N12_y (tri x y y) y y (tri y x (tri x P W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x P W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x P W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x P W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x P W)) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x P W))) (tie_N12_y (tri (tri x y y) y y) y x (tri x P W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x P W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xyyyzyyyx ~ x^9` -/
theorem hub9_xyyyzyyyx (P W : Word) :
    R (tri x y (tri y y (tri z y (tri y y (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y (tri y y x) (tri x P W)) (tie_refl (tri y (tri y y (tri y y x)) (tri x P W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y x (tri x P W)) (tie_refl (tri y (tri y y x) (tri x P W)))) (tie_meet (tie_F_zyyy (tri x P W)) (tie_refl (tri z y (tri y y (tri x P W))))))))) (tie_meet (tie_meet (tie_N23_x x x (tri x x (tri x x x)) (tri x P W)) (tie_meet (tie_cong (tie_refl x) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z x) (tie_refl (tri x P W))) (tie_N23_y x y (tri y y (tri y y x)) (tri x P W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_x x x (tri x x x) (tri x P W)) (tie_refl (tri x (tri x x (tri x x x)) (tri x P W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x x x (tri x P W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xyyyzzyyy ~ x^9` -/
theorem hub9_xyyyzzyyy (P W : Word) :
    R (tri x y (tri y y (tri z z (tri y y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y y (tri y P W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri y y (tri y P W))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y y (tri y P W))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y y (tri y P W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri y y (tri y P W))) (tie_refl (tri y (tri y y z) (tri y y (tri y P W))))) (tie_meet (tie_F_xyyy (tri y y (tri y P W))) (tie_meet (tie_N23_y x y y (tri y y (tri y P W))) (tie_meet (tie_N12_y x y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri x y y) y y) y P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl P) (tie_refl W)) (tie_N12_y (tri (tri x y y) y y) y P W))))))) (tie_N23_x x x x (tri x x (tri x P W))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xzzzyyzzz ~ x^9`: `hub9_xyyyzzyyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xzzzyyzzz (P W : Word) :
    R (tri x z (tri z z (tri y y (tri z z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_xyyyzzyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xzzzyzzzx ~ x^9`: `hub9_xyyyzyyyx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xzzzyzzzx (P W : Word) :
    R (tri x z (tri z z (tri y z (tri z z (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_xyyyzyyyx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xzzzzzzxx ~ x^9`: `hub9_xyyyyyyxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xzzzzzzxx (P W : Word) :
    R (tri x z (tri z z (tri z z (tri z x (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_xyyyyyyxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yxxxzzzzz ~ x^9` -/
theorem hub9_yxxxzzzzz (P W : Word) :
    R (tri y x (tri x x (tri z z (tri z z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z P W)))) (tie_refl (tri y x (tri x x (tri z z (tri z z (tri z P W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z P W))) (tie_meet (tie_N12_z x z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z P W))))))) (tie_N23_x x x x (tri x x (tri x P W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yxxzzzyzz ~ x^9` -/
theorem hub9_yxxzzzyzz (P W : Word) :
    R (tri y x (tri x z (tri z z (tri y z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z P W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x z (tri z y z) (tri z P W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z P W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z P W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z z (tri z P W))))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z P W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z P W))) (tie_meet (tie_N12_z x z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z P W))))))) (tie_N23_x x x x (tri x x (tri x P W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yxzzzyyzz ~ x^9` -/
theorem hub9_yxzzzyyzz (P W : Word) :
    R (tri y x (tri z z (tri z y (tri y z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z P W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z P W))) (tie_meet (tie_N23_z x z (tri z y z) (tri z P W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z P W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z P W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z z (tri z P W)))))) (tie_F_xzzz (tri y z (tri z P W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z P W))) (tie_meet (tie_N12_z x z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z P W))))))) (tie_N23_x x x x (tri x x (tri x P W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yyxxxzzzz ~ x^9` -/
theorem hub9_yyxxxzzzz (P W : Word) :
    R (tri y y (tri x x (tri x z (tri z z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z (tri z z (tri z P W)))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z (tri z P W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z P W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri z P W)))) (tie_N23_x y y (tri x x z) (tri z z (tri z P W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z P W))) (tie_meet (tie_N12_z x z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z P W))))))) (tie_N23_x x x x (tri x x (tri x P W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yyxxzzzyz ~ x^9` -/
theorem hub9_yyxxzzzyz (P W : Word) :
    R (tri y y (tri x x (tri z z (tri z y (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z (tri z P W))) (tie_refl (tri x (tri x x z) (tri z z (tri z P W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_F_xzzz (tri z P W))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z (tri z P W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z P W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri z P W)))) (tie_N23_x y y (tri x x z) (tri z z (tri z P W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z P W))) (tie_meet (tie_N12_z x z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z P W))))))) (tie_N23_x x x x (tri x x (tri x P W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yyxzzzyyz ~ x^9` -/
theorem hub9_yyxzzzyyz (P W : Word) :
    R (tri y y (tri x z (tri z z (tri y y (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_z x z (tri z y y) (tri z P W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri z P W)) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri z P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_F_xzzz (tri z P W)) (tie_refl (tri x z (tri z z (tri z P W))))) (tie_meet (tie_N23_z z z y (tri z P W)) (tie_refl (tri z (tri z z y) (tri z P W)))))) (tie_meet (tie_N23_x x x z (tri z z (tri z P W))) (tie_refl (tri x (tri x x z) (tri z z (tri z P W)))))))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (tri z P W))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z (tri z P W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z P W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri z P W)))) (tie_N23_x y y (tri x x z) (tri z z (tri z P W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z P W))) (tie_meet (tie_N12_z x z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet
    (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z P W))))))) (tie_N23_x x x x (tri x x (tri x P W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yyyxxxzzz ~ x^9` -/
theorem hub9_yyyxxxzzz (P W : Word) :
    R (tri y y (tri y x (tri x x (tri z z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z (tri z P W))) (tie_refl (tri x (tri x x z) (tri z z (tri z P W))))) (tie_meet (tie_F_yxxx (tri z z (tri z P W))) (tie_refl (tri y x (tri x x (tri z z (tri z P W)))))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z (tri z P W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z P W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri z P W)))) (tie_N23_x y y (tri x x z) (tri z z (tri z P W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z P W))) (tie_meet (tie_N12_z x z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z P W))))))) (tie_N23_x x x x (tri x x (tri x P W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yyyxxzzzy ~ x^9` -/
theorem hub9_yyyxxzzzy (P W : Word) :
    R (tri y y (tri y x (tri x z (tri z z (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z (tri z P W))) (tie_refl (tri x (tri x x z) (tri z z (tri z P W))))) (tie_meet (tie_F_yxxx (tri z z (tri z P W))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x z (tri z y P) W) (tie_meet (tie_meet (tie_N23_z x x (tri z z P) W) (tie_cong (tie_refl x) (tie_F_xzzz P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z P W)))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z P W))))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z (tri z P W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z P W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri z P W)))) (tie_N23_x y y (tri x x z) (tri z z (tri z P W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z P W))) (tie_meet (tie_N12_z x z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong
    (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z P W))))))) (tie_N23_x x x x (tri x x (tri x P W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- `yyyxzzzyy ~ x^9` -/
theorem hub9_yyyxzzzyy (P W : Word) :
    R (tri y y (tri y x (tri z z (tri z y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_N23_z y z (tri z y y) (tri y P W)) (tie_meet (tie_cong (tie_refl y) (tie_F_xzzz y) (tie_refl (tri y P W))) (tie_N23_z y x (tri z z y) (tri y P W)))) (tie_cong (tie_refl y) (tie_refl z) (tie_N23_y z z y (tri y P W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z z z y (tri y P W))))) (tie_meet (tie_F_xyyy (tri z z (tri y y (tri y P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y y (tri y P W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri y y (tri y P W))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y y (tri y P W))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y y (tri y P W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri y y (tri y P W))) (tie_refl (tri y (tri y y z) (tri y y (tri y P W))))) (tie_meet (tie_F_xyyy (tri y y (tri y P W))) (tie_meet (tie_N23_y x y y (tri y y (tri y P W))) (tie_meet (tie_N12_y x y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri x y y) y y) y P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong
    (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl P) (tie_refl W)) (tie_N12_y (tri (tri x y y) y y) y P W))))))) (tie_N23_x x x x (tri x x (tri x P W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyyyxxxzz ~ x^9` -/
theorem hub9_yyyyxxxzz (P W : Word) :
    R (tri y y (tri y y (tri x x (tri x z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W)))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyyyyxxxz ~ x^9` -/
theorem hub9_yyyyyxxxz (P W : Word) :
    R (tri y y (tri y y (tri y x (tri x x (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W)))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyyyyyxxx ~ x^9` -/
theorem hub9_yyyyyyxxx (P W : Word) :
    R (tri y y (tri y y (tri y y (tri x x (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z _

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yyyzyyyxx ~ x^9` -/
theorem hub9_yyyzyyyxx (P W : Word) :
    R (tri y y (tri y z (tri y y (tri y x (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_F_xyyy (tri y y (tri y x (tri x P W)))) (tie_meet (tie_N23_y x y y (tri y y (tri y x (tri x P W)))) (tie_meet (tie_N12_y x y y (tri y y (tri y x (tri x P W)))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x (tri x P W))) (tie_meet (tie_N12_y (tri x y y) y y (tri y x (tri x P W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x P W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x P W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x P W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x P W)) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x P W))) (tie_N12_y (tri (tri x y y) y y) y x (tri x P W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x P W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyyzzyyyx ~ x^9` -/
theorem hub9_yyyzzyyyx (P W : Word) :
    R (tri y y (tri y z (tri z y (tri y y (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri z y (tri y y (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y y (tri y y (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z y) (tri y y (tri x P W))))) (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy y)) (tie_refl (tri y y (tri x P W))))) (tie_N23_y x x (tri y y y) (tri y y (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y (tri x P W)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x P W))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yyyzzzyyy ~ x^9` -/
theorem hub9_yyyzzzyyy (P W : Word) :
    R (tri y y (tri y z (tri z z (tri y y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_F_xyyy (tri z z (tri y y (tri y P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y y (tri y P W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri y y (tri y P W))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y y (tri y P W))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y y (tri y P W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri y y (tri y P W))) (tie_refl (tri y (tri y y z) (tri y y (tri y P W))))) (tie_meet (tie_F_xyyy (tri y y (tri y P W))) (tie_meet (tie_N23_y x y y (tri y y (tri y P W))) (tie_meet (tie_N12_y x y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri x y y) y y) y P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl P) (tie_refl W)) (tie_N12_y (tri (tri x y y) y y) y P W))))))) (tie_N23_x x x x (tri x x (tri x P W)))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzyyyxxz ~ x^9` -/
theorem hub9_yyzyyyxxz (P W : Word) :
    R (tri y y (tri z y (tri y y (tri x x (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x P W)) (tie_meet (tie_N23_x y x (tri x z P) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x P) W) (tie_cong (tie_refl y) (tie_F_yxxx P) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x P W)))))) (tie_meet (tie_F_zyyy (tri x x (tri z P W))) (tie_refl (tri z y (tri y y (tri x x (tri z P W)))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzzyyyxz ~ x^9` -/
theorem hub9_yyzzyyyxz (P W : Word) :
    R (tri y y (tri z z (tri y y (tri y x (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_zyyy (tri x x (tri z P W))) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x y y x (tri z P W))) (tie_meet (tie_N23_y z y (tri y x x) (tri z P W)) (tie_meet (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri z P W))) (tie_N23_y z z (tri y y x) (tri z P W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x P W)) (tie_meet (tie_N23_x y x (tri x z P) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x P) W) (tie_cong (tie_refl y) (tie_F_yxxx P) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x P W))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_y y y x (tri z P W))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x P W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yyzzzxyyy ~ x^9` -/
theorem hub9_yyzzzxyyy (P W : Word) :
    R (tri y y (tri z z (tri z x (tri y y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_F_yzzz (tri y y (tri y P W)))) (tie_meet (tie_F_xyyy (tri z z (tri y y (tri y P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y y (tri y P W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri y y (tri y P W))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y y (tri y P W))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y y (tri y P W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri y y (tri y P W))) (tie_refl (tri y (tri y y z) (tri y y (tri y P W))))) (tie_meet (tie_F_xyyy (tri y y (tri y P W))) (tie_meet (tie_N23_y x y y (tri y y (tri y P W))) (tie_meet (tie_N12_y x y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri x y y) y y) y P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl P) (tie_refl W)) (tie_N12_y (tri (tri x y y) y y) y P W))))))) (tie_N23_x x x x (tri x x (tri x P W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzzzyyyz ~ x^9` -/
theorem hub9_yyzzzyyyz (P W : Word) :
    R (tri y y (tri z z (tri z y (tri y y (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_zyyy (tri x x (tri z P W))) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x y y x (tri z P W))) (tie_meet (tie_N23_y z y (tri y x x) (tri z P W)) (tie_meet (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri z P W))) (tie_N23_y z z (tri y y x) (tri z P W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x P W)) (tie_meet (tie_N23_x y x (tri x z P) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x P) W) (tie_cong (tie_refl y) (tie_F_yxxx P) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x P W))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y x (tri z P W)) (tie_refl (tri y (tri y y x) (tri z P W)))) (tie_meet (tie_F_zyyy (tri z P W)) (tie_refl (tri z y (tri y y (tri z P W))))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yzyyyxxzz ~ x^9` -/
theorem hub9_yzyyyxxzz (P W : Word) :
    R (tri y z (tri y y (tri y x (tri x z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_y y y x (tri x z (tri z P W)))) (tie_meet (tie_meet (tie_N23_y y y (tri y x x) (tri x z (tri z P W))) (tie_meet (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x z (tri z P W)))) (tie_N23_y y z (tri y y x) (tri x z (tri z P W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_yxxx (tri z P W)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x P W)) (tie_meet (tie_N23_x y x (tri x z P) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x P) W) (tie_cong (tie_refl y) (tie_F_yxxx P) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x P W))))))) (tie_meet (tie_N23_x y y x (tri x z (tri z P W))) (tie_refl (tri y (tri y x x) (tri x z (tri z P W))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yzzyyyxzz ~ x^9` -/
theorem hub9_yzzyyyxzz (P W : Word) :
    R (tri y z (tri z y (tri y y (tri x z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y x (tri x z (tri z P W))) (tie_refl (tri y (tri y y x) (tri x z (tri z P W))))) (tie_meet (tie_F_zyyy (tri x z (tri z P W))) (tie_refl (tri z y (tri y y (tri x z (tri z P W)))))))) (tie_meet (tie_meet (tie_N23_y y y (tri y x x) (tri x z (tri z P W))) (tie_meet (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x z (tri z P W)))) (tie_N23_y y z (tri y y x) (tri x z (tri z P W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_yxxx (tri z P W)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x P W)) (tie_meet (tie_N23_x y x (tri x z P) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x P) W) (tie_cong (tie_refl y) (tie_F_yxxx P) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x P W))))))) (tie_meet (tie_N23_x y y x (tri x z (tri z P W))) (tie_refl (tri y (tri y x x) (tri x z (tri z P W))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x P W)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yzzzxxyyy ~ x^9` -/
theorem hub9_yzzzxxyyy (P W : Word) :
    R (tri y z (tri z z (tri x x (tri y y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_meet (tie_F_yzzz (tri x x (tri y y (tri y P W)))) (tie_refl (tri y z (tri z z (tri x x (tri y y (tri y P W))))))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y (tri y y (tri y P W))) (tie_refl (tri x (tri x x y) (tri y y (tri y P W))))) (tie_meet (tie_F_zxxx (tri y y (tri y P W))) (tie_refl (tri z x (tri x x (tri y y (tri y P W)))))))) (tie_meet (tie_meet (tie_F_zxxx (tri y y (tri y y (tri y P W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (tri y y (tri y P W)))) (tie_meet (tie_N23_x z x (tri x y y) (tri y y (tri y P W))) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri y y (tri y P W)))) (tie_N23_x z z (tri x x y) (tri y y (tri y P W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_y x y y (tri y y (tri y P W))) (tie_meet (tie_N12_y x y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri x y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri x y y) y y) y P W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x P W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl P) (tie_refl W))
    (tie_N12_y (tri (tri x y y) y y) y P W))))))) (tie_N23_x x x x (tri x x (tri x P W))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yzzzxyyyz ~ x^9` -/
theorem hub9_yzzzxyyyz (P W : Word) :
    R (tri y z (tri z z (tri x y (tri y y (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z P W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y z) (tri z P W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy z) (tie_refl (tri z P W)))) (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x z) (tri z P W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y z (tri z P W)))) (tie_push tie_refl tie_cong (tie_F_zyyy (tri x z (tri z P W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x z (tri z P W))))) (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) (tri x z (tri z P W))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x z (tri z P W)))) (tie_N23_y y y (tri y x x) (tri x z (tri z P W))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x z (tri z P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z P W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x z) (tri z P W)))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z P W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x y x (tri x z z) (tri z P W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z P W)))) (tie_push tie_refl tie_cong (tie_F_yxxx (tri z z (tri z P W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z (tri z P W))))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x z) (tri z z (tri z P W))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri z P W)))) (tie_N23_x y x (tri x z z) (tri z z (tri z P W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z z (tri z P W)))) (tie_F_yxxx (tri z z (tri z z (tri z P W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_N12_z z z P W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_N23_z z z z P)) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z (tri z z z) P) W))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z z) P)) (tie_refl W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_N12_z z z (tri z z z) P)) (tie_refl W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_N12_z (tri z z z) z z P)) (tie_refl W))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_z x (tri (tri z z z) z z) P W))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_N23_z x (tri z z z) z z) (tie_refl P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_N23_z x z z (tri z z z)) (tie_refl P) (tie_refl W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z z))) (tie_refl P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_push tie_refl tie_cong (tie_N12_z z z z z)) (tie_refl P) (tie_refl W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z z z) z)) (tie_refl P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_N23_z z z z z)) (tie_refl z)) (tie_refl P) (tie_refl W)))) (tie_trans tie_refl tie_meet
    (tie_push tie_refl tie_cong (tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_N12_z z z z z)) (tie_refl z)) (tie_refl P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_z x (tri z z z) z z)) (tie_refl P) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_cong (tie_N23_z x z z z) (tie_refl z) (tie_refl z)) (tie_refl P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl z)) (tie_refl P) (tie_refl W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_cong (tie_N12_x x x x x) (tie_refl x) (tie_refl x)) (tie_refl P) (tie_refl W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_N12_x x (tri x x x) x x) (tie_refl P) (tie_refl W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N12_x x (tri (tri x x x) x x) P W)) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_cong (tie_N12_x x x x x) (tie_refl x) (tie_refl P)) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N12_x x (tri x x x) x P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N23_x x (tri x x x) x P) (tie_refl W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N23_x x x x (tri x x P)) (tie_refl W))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x (tri x x P)) W)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x x x (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x (tri x x x) x P W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_N12_x x x x x) (tie_refl P) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N12_x x (tri x x x) P W)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N12_x x x x P) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N23_x x x x P) (tie_refl W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x P) W)))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yzzzyyyzz ~ x^9` -/
theorem hub9_yzzzyyyzz (P W : Word) :
    R (tri y z (tri z z (tri y y (tri y z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_y z z y (tri y z (tri z P W)))) (tie_meet (tie_N23_z y z (tri z y y) (tri y z (tri z P W))) (tie_meet (tie_meet (tie_N23_z y x (tri z z y) (tri y (tri z z P) W)) (tie_cong (tie_refl y) (tie_F_xzzz y) (tie_N23_z y z P W))) (tie_meet (tie_meet (tie_F_yxxx (tri z (tri z z (tri z z P)) W)) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_F_xzzz (tri y (tri z z P) W)) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z (tri z z P) W)) (tie_meet (tie_N23_z x z (tri z y (tri z z P)) W) (tie_meet (tie_cong (tie_refl x) (tie_F_xzzz (tri z z P)) (tie_refl W)) (tie_N23_z x x (tri z z (tri z z P)) W))))) (tie_meet (tie_N23_z z z y (tri y (tri z z P) W)) (tie_refl (tri z (tri z z y) (tri y (tri z z P) W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z (tri z z (tri z z P)) W) (tie_meet (tie_N12_z x z (tri z z (tri z z P)) W) (tie_meet (tie_N12_z (tri x z z) z (tri z z P) W) (tie_meet (tie_meet (tie_N23_x x x (tri x x (tri x x P)) W) (tie_meet (tie_N12_x x x (tri x x (tri x x P)) W) (tie_meet (tie_N12_x (tri x x x) x (tri x x P) W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x P W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z P W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet
    (tie_N23_x x x (tri x x P) W) (tie_refl (tri x (tri x x (tri x x P)) W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x x P W))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zxxxyyyyy ~ x^9`: `hub9_yxxxzzzzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zxxxyyyyy (P W : Word) :
    R (tri z x (tri x x (tri y y (tri y y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yxxxzzzzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zxxyyyzyy ~ x^9`: `hub9_yxxzzzyzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zxxyyyzyy (P W : Word) :
    R (tri z x (tri x y (tri y y (tri z y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yxxzzzyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zxyyyzzyy ~ x^9`: `hub9_yxzzzyyzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zxyyyzzyy (P W : Word) :
    R (tri z x (tri y y (tri y z (tri z y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yxzzzyyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zyyyxxzzz ~ x^9`: `hub9_yzzzxxyyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zyyyxxzzz (P W : Word) :
    R (tri z y (tri y y (tri x x (tri z z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yzzzxxyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zyyyxzzzy ~ x^9` -/
theorem hub9_zyyyxzzzy (P W : Word) :
    R (tri z y (tri y y (tri x z (tri z z (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y P) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz P)) (tie_refl W)))) (tie_trans tie_refl tie_meet (tie_F_zyyy (tri x (tri x z (tri z z P)) W)) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z P) W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx (tri z (tri z z P) W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z (tri z z P) W)))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x z) (tri z (tri z z P) W))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z (tri z z P) W))) (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z (tri z z P) W)) (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z (tri z z P) W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yxxx (tri z z (tri z (tri z z P) W))) (tie_trans tie_refl tie_meet
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_N23_z z z z P)) (tie_refl W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z (tri z z z) P) W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z z) P)) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_N12_z z z (tri z z z) P)) (tie_refl W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_N12_z (tri z z z) z z P)) (tie_refl W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_z x (tri (tri z z z) z z) P W))) (tie_push tie_refl tie_cong (tie_cong (tie_N23_z x (tri z z z) z z) (tie_refl P) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_N23_z x z z (tri z z z)) (tie_refl P) (tie_refl W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z z))) (tie_refl P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_push tie_refl tie_cong
    (tie_N12_z z z z z)) (tie_refl P) (tie_refl W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z z z) z)) (tie_refl P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_N23_z z z z z)) (tie_refl z)) (tie_refl P) (tie_refl W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_N12_z z z z z)) (tie_refl z)) (tie_refl P) (tie_refl W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_z x (tri z z z) z z)) (tie_refl P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_cong (tie_N23_z x z z z) (tie_refl z) (tie_refl z)) (tie_refl P) (tie_refl W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl z)) (tie_refl P) (tie_refl W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_cong (tie_N12_x x x x x) (tie_refl x) (tie_refl x)) (tie_refl P) (tie_refl W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_N12_x x (tri x x x) x x) (tie_refl P) (tie_refl W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N12_x x (tri (tri x x x) x x) P W)) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_cong (tie_N12_x x x x x) (tie_refl x) (tie_refl P)) (tie_refl W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N12_x x (tri x x x) x P) (tie_refl W))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N23_x x (tri x x x) x P) (tie_refl W))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N23_x x x x (tri x x P)) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x (tri x x P)) W)) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x x x (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x (tri x x x) x P W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_N12_x x x x x) (tie_refl P) (tie_refl W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N12_x x (tri x x x) P W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N12_x x x x P) (tie_refl W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N23_x x x x P) (tie_refl W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x P) W)))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zyyyzzzyy ~ x^9`: `hub9_yzzzyyyzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zyyyzzzyy (P W : Word) :
    R (tri z y (tri y y (tri z z (tri z y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yzzzyyyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zyyzzzxyy ~ x^9`: `hub9_yzzyyyxzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zyyzzzxyy (P W : Word) :
    R (tri z y (tri y z (tri z z (tri x y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yzzyyyxzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zyzzzxxyy ~ x^9`: `hub9_yzyyyxxzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zyzzzxxyy (P W : Word) :
    R (tri z y (tri z z (tri z x (tri x y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yzyyyxxzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zzxxxyyyy ~ x^9`: `hub9_yyxxxzzzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzxxxyyyy (P W : Word) :
    R (tri z z (tri x x (tri x y (tri y y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyxxxzzzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zzxxyyyzy ~ x^9`: `hub9_yyxxzzzyz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzxxyyyzy (P W : Word) :
    R (tri z z (tri x x (tri y y (tri y z (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyxxzzzyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zzxyyyzzy ~ x^9`: `hub9_yyxzzzyyz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzxyyyzzy (P W : Word) :
    R (tri z z (tri x y (tri y y (tri z z (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyxzzzyyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zzyyyxzzz ~ x^9`: `hub9_yyzzzxyyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzyyyxzzz (P W : Word) :
    R (tri z z (tri y y (tri y x (tri z z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyzzzxyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyyyzzzy ~ x^9`: `hub9_yyzzzyyyz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzyyyzzzy (P W : Word) :
    R (tri z z (tri y y (tri y z (tri z z (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyzzzyyyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyyzzzxy ~ x^9`: `hub9_yyzzyyyxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzyyzzzxy (P W : Word) :
    R (tri z z (tri y y (tri z z (tri z x (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyzzyyyxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyzzzxxy ~ x^9`: `hub9_yyzyyyxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzyzzzxxy (P W : Word) :
    R (tri z z (tri y z (tri z z (tri x x (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyzyyyxxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zzzxxxyyy ~ x^9`: `hub9_yyyxxxzzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzzxxxyyy (P W : Word) :
    R (tri z z (tri z x (tri x x (tri y y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyyxxxzzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zzzxxyyyz ~ x^9`: `hub9_yyyxxzzzy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzzxxyyyz (P W : Word) :
    R (tri z z (tri z x (tri x y (tri y y (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyyxxzzzy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zzzxyyyzz ~ x^9`: `hub9_yyyxzzzyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzzxyyyzz (P W : Word) :
    R (tri z z (tri z x (tri y y (tri y z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyyxzzzyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_xyyy tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zzzyyyzzz ~ x^9`: `hub9_yyyzzzyyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzzyyyzzz (P W : Word) :
    R (tri z z (tri z y (tri y y (tri z z (tri z P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyyzzzyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzzyyzzzx ~ x^9`: `hub9_yyyzzyyyx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzzyyzzzx (P W : Word) :
    R (tri z z (tri z y (tri y z (tri z z (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyyzzyyyx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zzzyzzzxx ~ x^9`: `hub9_yyyzyyyxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzzyzzzxx (P W : Word) :
    R (tri z z (tri z y (tri z z (tri z x (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyyzyyyxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzzzxxxyy ~ x^9`: `hub9_yyyyxxxzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzzzxxxyy (P W : Word) :
    R (tri z z (tri z z (tri x x (tri x y (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyyyxxxzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzzzzxxxy ~ x^9`: `hub9_yyyyyxxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzzzzxxxy (P W : Word) :
    R (tri z z (tri z z (tri z x (tri x x (tri y P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  hub9_yyyyyxxxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzzzzzxxx ~ x^9` -/
theorem hub9_zzzzzzxxx (P W : Word) :
    R (tri z z (tri z z (tri z z (tri x x (tri x P W)))))
      (tri x x (tri x x (tri x x (tri x x (tri x P W))))) :=
  tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxxxxxyyy ~ y^9` -/
theorem hub9_xxxxxxyyy (P W : Word) :
    R (tri x x (tri x x (tri x x (tri y y (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxxxxyyyz ~ y^9` -/
theorem hub9_xxxxxyyyz (P W : Word) :
    R (tri x x (tri x x (tri x y (tri y y (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W)))))
    (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxxxyyyzz ~ y^9` -/
theorem hub9_xxxxyyyzz (P W : Word) :
    R (tri x x (tri x x (tri y y (tri y z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W)))))
    (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `xxxyyyzzz ~ y^9` -/
theorem hub9_xxxyyyzzz (P W : Word) :
    R (tri x x (tri x y (tri y y (tri z z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri z z (tri z P W))) (tie_refl (tri y (tri y y z) (tri z z (tri z P W))))) (tie_meet (tie_F_xyyy (tri z z (tri z P W))) (tie_refl (tri x y (tri y y (tri z z (tri z P W)))))))) (tie_meet (tie_meet (tie_F_xyyy (tri z z (tri z z (tri z P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri z z (tri z P W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri z z (tri z P W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z z (tri z P W)))) (tie_N23_y x x (tri y y z) (tri z z (tri z P W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z y z z (tri z z (tri z P W))) (tie_meet (tie_N12_z y z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri y z z) z z) z P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W))))))) (tie_N23_y y y y (tri y y (tri y P W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `xxxyyzzzx ~ y^9` -/
theorem hub9_xxxyyzzzx (P W : Word) :
    R (tri x x (tri x y (tri y z (tri z z (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri z z (tri z P W))) (tie_refl (tri y (tri y y z) (tri z z (tri z P W))))) (tie_meet (tie_F_xyyy (tri z z (tri z P W))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_z y z (tri z x P) W) (tie_meet (tie_meet (tie_N23_z y y (tri z z P) W) (tie_cong (tie_refl y) (tie_F_yzzz P) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z z z P W)))) (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z P W))))))) (tie_meet (tie_meet (tie_F_xyyy (tri z z (tri z z (tri z P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri z z (tri z P W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri z z (tri z P W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z z (tri z P W)))) (tie_N23_y x x (tri y y z) (tri z z (tri z P W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z y z z (tri z z (tri z P W))) (tie_meet (tie_N12_z y z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri y z z) z z) z P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong
    (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W))))))) (tie_N23_y y y y (tri y y (tri y P W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxxyzzzxx ~ y^9` -/
theorem hub9_xxxyzzzxx (P W : Word) :
    R (tri x x (tri x y (tri z z (tri z x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_N23_z x z (tri z x x) (tri x P W)) (tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl (tri x P W))) (tie_N23_z x y (tri z z x) (tri x P W)))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_x z z x (tri x P W)))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z z z x (tri x P W))))) (tie_meet (tie_F_yxxx (tri z z (tri x x (tri x P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri x x (tri x P W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri x x (tri x P W))) (tie_meet (tie_meet (tie_N23_x y y (tri x x z) (tri x x (tri x P W))) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri x x (tri x P W))) (tie_refl (tri x (tri x x z) (tri x x (tri x P W))))) (tie_meet (tie_F_yxxx (tri x x (tri x P W))) (tie_meet (tie_N23_x y x x (tri x x (tri x P W))) (tie_meet (tie_N12_x y x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri y x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri y x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri y x x) x x) x P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong
    (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z y) (tie_refl P) (tie_refl W)) (tie_N12_x (tri (tri y x x) x x) x P W))))))) (tie_N23_y y y y (tri y y (tri y P W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxxzxxxyy ~ y^9` -/
theorem hub9_xxxzxxxyy (P W : Word) :
    R (tri x x (tri x z (tri x x (tri x y (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_F_yxxx (tri x x (tri x y (tri y P W)))) (tie_meet (tie_N23_x y x x (tri x x (tri x y (tri y P W)))) (tie_meet (tie_N12_x y x x (tri x x (tri x y (tri y P W)))) (tie_meet (tie_N23_x (tri y x x) x x (tri x y (tri y P W))) (tie_meet (tie_N12_x (tri y x x) x x (tri x y (tri y P W))) (tie_meet (tie_N23_x (tri (tri y x x) x x) x y (tri y P W)) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y y (tri y P W)))) (tie_meet (tie_N23_y (tri y y y) y y (tri y y (tri y P W))) (tie_meet (tie_N12_y (tri y y y) y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri (tri y y y) y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri (tri y y y) y y) y y (tri y P W)) (tie_meet (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z y) (tie_refl y) (tie_refl (tri y P W))) (tie_N12_x (tri (tri y x x) x x) x y (tri y P W)))))))) (tie_N23_y y y y (tri y y (tri y y (tri y P W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxxzzxxxy ~ y^9` -/
theorem hub9_xxxzzxxxy (P W : Word) :
    R (tri x x (tri x z (tri z x (tri x x (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y P W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x y) (tri y P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y P W))))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x y y) (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y P W)))))
    (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxxzzzxxx ~ y^9` -/
theorem hub9_xxxzzzxxx (P W : Word) :
    R (tri x x (tri x z (tri z z (tri x x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_F_yxxx (tri z z (tri x x (tri x P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri x x (tri x P W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri x x (tri x P W))) (tie_meet (tie_meet (tie_N23_x y y (tri x x z) (tri x x (tri x P W))) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri x x (tri x P W))) (tie_refl (tri x (tri x x z) (tri x x (tri x P W))))) (tie_meet (tie_F_yxxx (tri x x (tri x P W))) (tie_meet (tie_N23_x y x x (tri x x (tri x P W))) (tie_meet (tie_N12_x y x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri y x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri y x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri y x x) x x) x P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z y) (tie_refl P) (tie_refl W)) (tie_N12_x (tri (tri y x x) x x) x P W))))))) (tie_N23_y y y y (tri y y (tri y P W)))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `xxyyyzzzz ~ y^9` -/
theorem hub9_xxyyyzzzz (P W : Word) :
    R (tri x x (tri y y (tri y z (tri z z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y z (tri z z (tri z P W)))) (tie_meet (tie_meet (tie_F_xyyy (tri z z (tri z z (tri z P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri z z (tri z P W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri z z (tri z P W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z z (tri z P W)))) (tie_N23_y x x (tri y y z) (tri z z (tri z P W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z y z z (tri z z (tri z P W))) (tie_meet (tie_N12_z y z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri y z z) z z) z P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W))))))) (tie_N23_y y y y (tri y y (tri y P W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `xxyyzzzxz ~ y^9` -/
theorem hub9_xxyyzzzxz (P W : Word) :
    R (tri x x (tri y y (tri z z (tri z x (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri z z (tri z P W))) (tie_refl (tri y (tri y y z) (tri z z (tri z P W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_F_yzzz (tri z P W))))) (tie_meet (tie_meet (tie_F_xyyy (tri z z (tri z z (tri z P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri z z (tri z P W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri z z (tri z P W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z z (tri z P W)))) (tie_N23_y x x (tri y y z) (tri z z (tri z P W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z y z z (tri z z (tri z P W))) (tie_meet (tie_N12_z y z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri y z z) z z) z P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W))))))) (tie_N23_y y y y (tri y y (tri y P W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `xxyzzzxxz ~ y^9` -/
theorem hub9_xxyzzzxxz (P W : Word) :
    R (tri x x (tri y z (tri z z (tri x x (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z y z (tri z x x) (tri z P W)) (tie_meet (tie_meet (tie_N23_z y y (tri z z x) (tri z P W)) (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri z P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_F_yzzz (tri z P W)) (tie_refl (tri y z (tri z z (tri z P W))))) (tie_meet (tie_N23_z z z x (tri z P W)) (tie_refl (tri z (tri z z x) (tri z P W)))))) (tie_meet (tie_N23_y y y z (tri z z (tri z P W))) (tie_refl (tri y (tri y y z) (tri z z (tri z P W)))))))) (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x (tri z P W))))) (tie_meet (tie_meet (tie_F_xyyy (tri z z (tri z z (tri z P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri z z (tri z P W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri z z (tri z P W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z z (tri z P W)))) (tie_N23_y x x (tri y y z) (tri z z (tri z P W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z y z z (tri z z (tri z P W))) (tie_meet (tie_N12_z y z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri y z z) z z) z P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet
    (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W))))))) (tie_N23_y y y y (tri y y (tri y P W)))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxzxxxyyz ~ y^9` -/
theorem hub9_xxzxxxyyz (P W : Word) :
    R (tri x x (tri z x (tri x x (tri y y (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx (tri y y (tri z P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W)))))
    (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxzzxxxyz ~ y^9` -/
theorem hub9_xxzzxxxyz (P W : Word) :
    R (tri x x (tri z z (tri x x (tri x y (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri z P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri z P W))))) (tie_push tie_refl tie_cong (tie_N23_x z x (tri x y y) (tri z P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri z P W))))) (tie_push tie_refl tie_cong (tie_F_zxxx (tri y y (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W)))))
    (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxzzzxxxz ~ y^9` -/
theorem hub9_xxzzzxxxz (P W : Word) :
    R (tri x x (tri z z (tri z x (tri x x (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_F_zxxx (tri y y (tri z P W))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (tri z P W))) (tie_meet (tie_N23_x z x (tri x y y) (tri z P W)) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri z P W))) (tie_N23_x z z (tri x x y) (tri z P W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y P W)) (tie_meet (tie_N23_y x y (tri y z P) W) (tie_meet (tie_meet (tie_N23_y x x (tri y y P) W) (tie_cong (tie_refl x) (tie_F_xyyy P) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y P W))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y (tri z P W)) (tie_refl (tri x (tri x x y) (tri z P W)))) (tie_meet (tie_F_zxxx (tri z P W)) (tie_refl (tri z x (tri x x (tri z P W))))))))) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pbB_z in
/-- `xxzzzyxxx ~ y^9`: `hub9_yyzzzxyyy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub9_xxzzzyxxx (P W : Word) :
    R (tri x x (tri z z (tri z y (tri x x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_yyzzzxyyy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_yxxx tie_F_xzzz tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `xyyyzzzzz ~ y^9` -/
theorem hub9_xyyyzzzzz (P W : Word) :
    R (tri x y (tri y y (tri z z (tri z z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_meet (tie_F_xyyy (tri z z (tri z z (tri z P W)))) (tie_refl (tri x y (tri y y (tri z z (tri z z (tri z P W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z y z z (tri z z (tri z P W))) (tie_meet (tie_N12_z y z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri y z z) z z) z P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W))))))) (tie_N23_y y y y (tri y y (tri y P W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `xyyzzzxzz ~ y^9` -/
theorem hub9_xyyzzzxzz (P W : Word) :
    R (tri x y (tri y z (tri z z (tri x z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_meet (tie_F_xyyy (tri z z (tri z z (tri z P W)))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_z y z (tri z x z) (tri z P W)) (tie_meet (tie_meet (tie_N23_z y y (tri z z z) (tri z P W)) (tie_cong (tie_refl y) (tie_F_yzzz z) (tie_refl (tri z P W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z z z z (tri z P W))))) (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z z (tri z P W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z y z z (tri z z (tri z P W))) (tie_meet (tie_N12_z y z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri y z z) z z) z P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W))))))) (tie_N23_y y y y (tri y y (tri y P W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `xyzzzxxzz ~ y^9` -/
theorem hub9_xyzzzxxzz (P W : Word) :
    R (tri x y (tri z z (tri z x (tri x z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_meet (tie_F_xyyy (tri z z (tri z z (tri z P W)))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z z (tri z P W))) (tie_meet (tie_N23_z y z (tri z x z) (tri z P W)) (tie_meet (tie_meet (tie_N23_z y y (tri z z z) (tri z P W)) (tie_cong (tie_refl y) (tie_F_yzzz z) (tie_refl (tri z P W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z z z z (tri z P W)))))) (tie_F_yzzz (tri x z (tri z P W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z y z z (tri z z (tri z P W))) (tie_meet (tie_N12_z y z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri y z z) z z) z P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W))))))) (tie_N23_y y y y (tri y y (tri y P W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xzxxxyyzz ~ y^9` -/
theorem hub9_xzxxxyyzz (P W : Word) :
    R (tri x z (tri x x (tri x y (tri y z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y z (tri z P W))))) (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x y) (tri y z (tri z P W))))) (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y z (tri z P W))))) (tie_N23_x x x (tri x y y) (tri y z (tri z P W)))) (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y z (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W)))))
    (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xzzxxxyzz ~ y^9` -/
theorem hub9_xzzxxxyzz (P W : Word) :
    R (tri x z (tri z x (tri x x (tri y z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx (tri y z (tri z P W)))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y z (tri z P W)))))) (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x y) (tri y z (tri z P W))))) (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y z (tri z P W))))) (tie_N23_x x x (tri x y y) (tri y z (tri z P W)))) (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y z (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W)))))
    (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `xzzzxxxzz ~ y^9` -/
theorem hub9_xzzzxxxzz (P W : Word) :
    R (tri x z (tri z z (tri x x (tri x z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_x z z x (tri x z (tri z P W)))) (tie_meet (tie_N23_z x z (tri z x x) (tri x z (tri z P W))) (tie_meet (tie_meet (tie_N23_z x y (tri z z x) (tri x (tri z z P) W)) (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_N23_z x z P W))) (tie_meet (tie_meet (tie_F_xyyy (tri z (tri z z (tri z z P)) W)) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_F_yzzz (tri x (tri z z P) W)) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z (tri z z P) W)) (tie_meet (tie_N23_z y z (tri z x (tri z z P)) W) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz (tri z z P)) (tie_refl W)) (tie_N23_z y y (tri z z (tri z z P)) W))))) (tie_meet (tie_N23_z z z x (tri x (tri z z P) W)) (tie_refl (tri z (tri z z x) (tri x (tri z z P) W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z y z (tri z z (tri z z P)) W) (tie_meet (tie_N12_z y z (tri z z (tri z z P)) W) (tie_meet (tie_N12_z (tri y z z) z (tri z z P) W) (tie_meet (tie_meet (tie_N23_y y y (tri y y (tri y y P)) W) (tie_meet (tie_N12_y y y (tri y y (tri y y P)) W) (tie_meet (tie_N12_y (tri y y y) y (tri y y P) W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet
    (tie_N23_y y y (tri y y P) W) (tie_refl (tri y (tri y y (tri y y P)) W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_y y y P W))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `xzzzyxxxz ~ y^9` -/
theorem hub9_xzzzyxxxz (P W : Word) :
    R (tri x z (tri z z (tri y x (tri x x (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_x z z x (tri x z (tri z P W))) (tie_refl (tri z (tri z x x) (tri x z (tri z P W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_F_yxxx (tri z P W)) (tie_refl (tri y x (tri x x (tri z P W)))))))) (tie_meet (tie_N23_z x z (tri z x x) (tri x z (tri z P W))) (tie_meet (tie_meet (tie_N23_z x y (tri z z x) (tri x (tri z z P) W)) (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_N23_z x z P W))) (tie_meet (tie_meet (tie_F_xyyy (tri z (tri z z (tri z z P)) W)) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_F_yzzz (tri x (tri z z P) W)) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z (tri z z P) W)) (tie_meet (tie_N23_z y z (tri z x (tri z z P)) W) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz (tri z z P)) (tie_refl W)) (tie_N23_z y y (tri z z (tri z z P)) W))))) (tie_meet (tie_N23_z z z x (tri x (tri z z P) W)) (tie_refl (tri z (tri z z x) (tri x (tri z z P) W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z y z (tri z z (tri z z P)) W) (tie_meet (tie_N12_z y z (tri z z (tri z z P)) W) (tie_meet (tie_N12_z (tri y z z) z (tri z z P) W) (tie_meet (tie_meet (tie_N23_y y y (tri y y (tri y y P)) W) (tie_meet (tie_N12_y y y (tri y y (tri y y P)) W) (tie_meet (tie_N12_y (tri y y y) y (tri y y P) W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong
    (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y (tri y y P) W) (tie_refl (tri y (tri y y (tri y y P)) W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_y y y P W))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `xzzzyyxxx ~ y^9`: `hub9_yzzzxxyyy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub9_xzzzyyxxx (P W : Word) :
    R (tri x z (tri z z (tri y y (tri x x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_yzzzxxyyy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_F_xzzz tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yxxxxxxyy ~ y^9` -/
theorem hub9_yxxxxxxyy (P W : Word) :
    R (tri y x (tri x x (tri x x (tri x y (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_N23_x y x x (tri x x (tri x y (tri y P W)))) (tie_meet (tie_N12_x y x x (tri x x (tri x y (tri y P W)))) (tie_meet (tie_N23_x (tri y x x) x x (tri x y (tri y P W))) (tie_meet (tie_N12_x (tri y x x) x x (tri x y (tri y P W))) (tie_meet (tie_N23_x (tri (tri y x x) x x) x y (tri y P W)) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y y (tri y P W)))) (tie_meet (tie_N23_y (tri y y y) y y (tri y y (tri y P W))) (tie_meet (tie_N12_y (tri y y y) y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri (tri y y y) y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri (tri y y y) y y) y y (tri y P W)) (tie_meet (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z y) (tie_refl y) (tie_refl (tri y P W))) (tie_N12_x (tri (tri y x x) x x) x y (tri y P W)))))))) (tie_N23_y y y y (tri y y (tri y y (tri y P W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yxxxzxxxy ~ y^9` -/
theorem hub9_yxxxzxxxy (P W : Word) :
    R (tri y x (tri x x (tri z x (tri x x (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y P W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x y) (tri y P W)))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri x x (tri x x y)) (tri y P W)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z y) (tie_refl (tri y P W))) (tie_N23_y y y (tri y y (tri y y y)) (tri y P W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y y) (tri y P W)))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y P W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yxxxzzxxx ~ y^9` -/
theorem hub9_yxxxzzxxx (P W : Word) :
    R (tri y x (tri x x (tri z z (tri x x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri x x (tri x P W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri x x (tri x P W))) (tie_meet (tie_meet (tie_N23_x y y (tri x x z) (tri x x (tri x P W))) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri x x (tri x P W))) (tie_refl (tri x (tri x x z) (tri x x (tri x P W))))) (tie_meet (tie_F_yxxx (tri x x (tri x P W))) (tie_meet (tie_N23_x y x x (tri x x (tri x P W))) (tie_meet (tie_N12_x y x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri y x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri y x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri y x x) x x) x P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z y) (tie_refl P) (tie_refl W)) (tie_N12_x (tri (tri y x x) x x) x P W))))))) (tie_N23_y y y y (tri y y (tri y P W))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyxxxxxxy ~ y^9` -/
theorem hub9_yyxxxxxxy (P W : Word) :
    R (tri y y (tri x x (tri x x (tri x x (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z _)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yyxxxzxxx ~ y^9` -/
theorem hub9_yyxxxzxxx (P W : Word) :
    R (tri y y (tri x x (tri x z (tri x x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_yxxx (tri x x (tri x P W))) (tie_meet (tie_N23_x y x x (tri x x (tri x P W))) (tie_meet (tie_N12_x y x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri y x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri y x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri y x x) x x) x P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z y) (tie_refl P) (tie_refl W)) (tie_N12_x (tri (tri y x x) x x) x P W))))))) (tie_N23_y y y y (tri y y (tri y P W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yyyxxxxxx ~ y^9` -/
theorem hub9_yyyxxxxxx (P W : Word) :
    R (tri y y (tri y x (tri x x (tri x x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_x y x x (tri x x (tri x P W))) (tie_meet (tie_N12_x y x x (tri x x (tri x P W))) (tie_meet (tie_N23_x (tri y x x) x x (tri x P W)) (tie_meet (tie_N12_x (tri y x x) x x (tri x P W)) (tie_meet (tie_N23_x (tri (tri y x x) x x) x P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z y) (tie_refl P) (tie_refl W)) (tie_N12_x (tri (tri y x x) x x) x P W))))))) (tie_N23_y y y y (tri y y (tri y P W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `yyyzzzzzz ~ y^9`: `hub9_yyyxxxxxx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yyyzzzzzz (P W : Word) :
    R (tri y y (tri y z (tri z z (tri z z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_yyyxxxxxx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_yxxx tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `yyzzzxzzz ~ y^9` -/
theorem hub9_yyzzzxzzz (P W : Word) :
    R (tri y y (tri z z (tri z x (tri z z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_N23_z z z (tri z y P) W) (tie_meet (tie_cong (tie_refl z) (tie_F_xzzz P) (tie_refl W)) (tie_N23_z z x (tri z z P) W))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_y z z P W))) (tie_cong (tie_refl z) (tie_refl x) (tie_N23_z z z P W)))) (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri y P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `yyzzzzzzy ~ y^9`: `hub9_yyxxxxxxy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yyzzzzzzy (P W : Word) :
    R (tri y y (tri z z (tri z z (tri z z (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_yyxxxxxxy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `yzzzxxzzz ~ y^9` -/
theorem hub9_yzzzxxzzz (P W : Word) :
    R (tri y z (tri z z (tri x x (tri z z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x (tri z z (tri z P W)))) (tie_meet (tie_N23_z y z (tri z x x) (tri z z (tri z P W))) (tie_meet (tie_meet (tie_N23_z y y (tri z z x) (tri z z (tri z P W))) (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri z z (tri z P W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_z z z x (tri z z (tri z P W))) (tie_refl (tri z (tri z z x) (tri z z (tri z P W))))) (tie_meet (tie_F_yzzz (tri z z (tri z P W))) (tie_meet (tie_N23_z y z z (tri z z (tri z P W))) (tie_meet (tie_N12_z y z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri y z z) z z (tri z P W)) (tie_meet (tie_N23_z (tri (tri y z z) z z) z P W) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri y y y) y y (tri y P W)) (tie_meet (tie_N23_y (tri (tri y y y) y y) y P W) (tie_meet (tie_N12_y (tri (tri y y y) y y) y P W) (tie_meet (tie_cong (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl P) (tie_refl W)) (tie_N12_z (tri (tri y z z) z z) z P W))))))) (tie_N23_y y y y (tri y y (tri y P W))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `yzzzxzzzy ~ y^9` -/
theorem hub9_yzzzxzzzy (P W : Word) :
    R (tri y z (tri z z (tri x z (tri z z (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_F_xzzz (tri y P W)) (tie_refl (tri x z (tri z z (tri y P W))))))) (tie_meet (tie_N23_z y z z (tri z z (tri z y (tri y P W)))) (tie_meet (tie_N12_z y z z (tri z z (tri z y (tri y P W)))) (tie_meet (tie_N23_z (tri y z z) z z (tri z y (tri y P W))) (tie_meet (tie_N12_z (tri y z z) z z (tri z y (tri y P W))) (tie_meet (tie_N23_z (tri (tri y z z) z z) z y (tri y P W)) (tie_meet (tie_meet (tie_N12_y y y y (tri y y (tri y y (tri y P W)))) (tie_meet (tie_N23_y (tri y y y) y y (tri y y (tri y P W))) (tie_meet (tie_N12_y (tri y y y) y y (tri y y (tri y P W))) (tie_meet (tie_N23_y (tri (tri y y y) y y) y y (tri y P W)) (tie_meet (tie_N12_y (tri (tri y y y) y y) y y (tri y P W)) (tie_meet (tie_cong (tie_SB_z_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x y) (tie_refl y) (tie_refl (tri y P W))) (tie_N12_z (tri (tri y z z) z z) z y (tri y P W)))))))) (tie_N23_y y y y (tri y y (tri y y (tri y P W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `yzzzzzzyy ~ y^9`: `hub9_yxxxxxxyy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yzzzzzzyy (P W : Word) :
    R (tri y z (tri z z (tri z z (tri z y (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_yxxxxxxyy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_yxxx tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `zxxxyyzzz ~ y^9`: `hub9_yzzzxxyyy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_zxxxyyzzz (P W : Word) :
    R (tri z x (tri x x (tri y y (tri z z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_yzzzxxyyy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xyyy tie_F_yzzz tie_F_zxxx tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `zxxxyzzzx ~ y^9`: `hub9_zyyyxzzzy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub9_zxxxyzzzx (P W : Word) :
    R (tri z x (tri x x (tri y z (tri z z (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_zyyyxzzzy (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_zxxx tie_F_yzzz tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `zxxxzzzxx ~ y^9`: `hub9_xzzzxxxzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zxxxzzzxx (P W : Word) :
    R (tri z x (tri x x (tri z z (tri z x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xzzzxxxzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_xyyy tie_F_yxxx tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x in
/-- `zxxzzzyxx ~ y^9`: `hub9_xzzxxxyzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zxxzzzyxx (P W : Word) :
    R (tri z x (tri x z (tri z z (tri y x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xzzxxxyzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_zyyy tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x in
/-- `zxzzzyyxx ~ y^9`: `hub9_xzxxxyyzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zxzzzyyxx (P W : Word) :
    R (tri z x (tri z z (tri z y (tri y x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xzxxxyyzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_zyyy tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `zyxxxzzxx ~ y^9`: `hub9_xyzzzxxzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zyxxxzzxx (P W : Word) :
    R (tri z y (tri x x (tri x z (tri z x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xyzzzxxzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_xyyy tie_F_yxxx tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `zyyxxxzxx ~ y^9`: `hub9_xyyzzzxzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zyyxxxzxx (P W : Word) :
    R (tri z y (tri y x (tri x x (tri z x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xyyzzzxzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_xyyy tie_F_yxxx tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `zyyyxxxxx ~ y^9`: `hub9_xyyyzzzzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zyyyxxxxx (P W : Word) :
    R (tri z y (tri y y (tri x x (tri x x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xyyyzzzzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_xyyy tie_F_yxxx tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `zzxxxyzzz ~ y^9` -/
theorem hub9_zzxxxyzzz (P W : Word) :
    R (tri z z (tri x x (tri x y (tri z z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri z z (tri z P W))))) (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri z z (tri z P W))))) (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri z z (tri z P W))))) (tie_N23_x z x (tri x y y) (tri z z (tri z P W)))) (tie_push tie_refl tie_cong (tie_N23_y x x y (tri z z (tri z P W))))) (tie_F_zxxx (tri y y (tri z z (tri z P W))))) (tie_push tie_refl tie_cong (tie_F_xyyy (tri z z (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z z (tri z P W)))))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri z z (tri z P W))))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z z (tri z P W))))) (tie_N23_y x y (tri y z z) (tri z z (tri z P W)))) (tie_push tie_refl tie_cong (tie_N23_z y y z (tri z z (tri z P W))))) (tie_F_xyyy (tri z z (tri z z (tri z P W))))) (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z P) W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z (tri z z (tri z z P)) W)))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x P) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y (tri y y P)) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x in
/-- `zzxxxzzzx ~ y^9`: `hub9_xxzzzxxxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzxxxzzzx (P W : Word) :
    R (tri z z (tri x x (tri x z (tri z z (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxzzzxxxz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_zyyy tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x in
/-- `zzxxzzzyx ~ y^9`: `hub9_xxzzxxxyz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzxxzzzyx (P W : Word) :
    R (tri z z (tri x x (tri z z (tri z y (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxzzxxxyz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_zyyy tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x in
/-- `zzxzzzyyx ~ y^9`: `hub9_xxzxxxyyz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzxzzzyyx (P W : Word) :
    R (tri z z (tri x z (tri z z (tri y y (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxzxxxyyz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_zyyy tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `zzyxxxzzx ~ y^9`: `hub9_xxyzzzxxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzyxxxzzx (P W : Word) :
    R (tri z z (tri y x (tri x x (tri z z (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxyzzzxxz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_xyyy tie_F_yxxx tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `zzyyxxxzx ~ y^9`: `hub9_xxyyzzzxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzyyxxxzx (P W : Word) :
    R (tri z z (tri y y (tri x x (tri x z (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxyyzzzxz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_xyyy tie_F_yxxx tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `zzyyyxxxx ~ y^9`: `hub9_xxyyyzzzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzyyyxxxx (P W : Word) :
    R (tri z z (tri y y (tri y x (tri x x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxyyyzzzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_xyyy tie_F_yxxx tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `zzzxxxzzz ~ y^9` -/
theorem hub9_zzzxxxzzz (P W : Word) :
    R (tri z z (tri z x (tri x x (tri z z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx (tri z z (tri z P W)))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri z z (tri z P W)))))) (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri z z (tri z P W))))) (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri z z (tri z P W))))) (tie_N23_x z x (tri x y y) (tri z z (tri z P W)))) (tie_push tie_refl tie_cong (tie_N23_y x x y (tri z z (tri z P W))))) (tie_F_zxxx (tri y y (tri z z (tri z P W))))) (tie_push tie_refl tie_cong (tie_F_xyyy (tri z z (tri z P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z z (tri z P W)))))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri z z (tri z P W))))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z z (tri z P W))))) (tie_N23_y x y (tri y z z) (tri z z (tri z P W)))) (tie_push tie_refl tie_cong (tie_N23_z y y z (tri z z (tri z P
  W))))) (tie_F_xyyy (tri z z (tri z z (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z P) W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z (tri z z (tri z z P)) W)))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x P) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y (tri y y P)) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `zzzxxzzzy ~ y^9` -/
theorem hub9_zzzxxzzzy (P W : Word) :
    R (tri z z (tri z x (tri x z (tri z z (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y (tri y P W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z x (tri z z y) (tri y P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_xzzz y) (tie_refl (tri y P W))))) (tie_push tie_refl tie_cong (tie_N23_z z z (tri z y y) (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y (tri y P W)))))
    (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `zzzxzzzyy ~ y^9` -/
theorem hub9_zzzxzzzyy (P W : Word) :
    R (tri z z (tri z x (tri z z (tri z y (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y (tri y P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z x (tri z z y) (tri y P W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_xzzz y) (tie_refl (tri y P W))))) (tie_push tie_refl tie_cong (tie_N23_z z z (tri z y y) (tri y P W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y (tri y P W)))))
    (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `zzzyxxxzz ~ y^9` -/
theorem hub9_zzzyxxxzz (P W : Word) :
    R (tri z z (tri z y (tri x x (tri x z (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_N23_x z x (tri x z z) (tri z P W)) (tie_meet (tie_cong (tie_refl z) (tie_F_yxxx z) (tie_refl (tri z P W))) (tie_N23_x z y (tri x x z) (tri z P W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z P W)) (tie_meet (tie_meet (tie_F_xzzz (tri y P W)) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z P W)) (tie_meet (tie_N23_z x z (tri z y P) W) (tie_meet (tie_cong (tie_refl x) (tie_F_xzzz P) (tie_refl W)) (tie_N23_z x x (tri z z P) W))))) (tie_meet (tie_N23_z z z y (tri y P W)) (tie_refl (tri z (tri z z y) (tri y P W)))))) (tie_meet (tie_N23_z x x z (tri z P W)) (tie_refl (tri x (tri x z z) (tri z P W)))))) (tie_meet (tie_meet (tie_N23_z z z (tri z y y) (tri y P W)) (tie_meet (tie_cong (tie_refl z) (tie_F_xzzz y) (tie_refl (tri y P W))) (tie_N23_z z x (tri z z y) (tri y P W)))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_y z z y (tri y P W)))))) (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x x x z (tri z P W))))) (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri y y (tri y P W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `zzzyyxxxz ~ y^9`: `hub9_xxxyyzzzx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzzyyxxxz (P W : Word) :
    R (tri z z (tri z y (tri y x (tri x x (tri z P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxxyyzzzx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_xyyy tie_F_yxxx tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `zzzyyyxxx ~ y^9`: `hub9_xxxyyyzzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzzyyyxxx (P W : Word) :
    R (tri z z (tri z y (tri y y (tri x x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxxyyyzzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_xyyy tie_F_yxxx tie_pbB_z P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x in
/-- `zzzzyyyxx ~ y^9`: `hub9_xxxxyyyzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzzzyyyxx (P W : Word) :
    R (tri z z (tri z z (tri y y (tri y x (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxxxyyyzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_zyyy tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x in
/-- `zzzzzyyyx ~ y^9`: `hub9_xxxxxyyyz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzzzzyyyx (P W : Word) :
    R (tri z z (tri z z (tri z y (tri y y (tri x P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxxxxyyyz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_zyyy tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `zzzzzzyyy ~ y^9`: `hub9_xxxxxxyyy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzzzzzyyy (P W : Word) :
    R (tri z z (tri z z (tri z z (tri y y (tri y P W)))))
      (tri y y (tri y y (tri y y (tri y y (tri y P W))))) :=
  hub9_xxxxxxyyy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxxxxxzzz ~ z^9` -/
theorem hub9_xxxxxxzzz (P W : Word) :
    R (tri x x (tri x x (tri x x (tri z z (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_SF_x_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xxxxxzzzy ~ z^9`: `hub9_xxxxxyyyz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xxxxxzzzy (P W : Word) :
    R (tri x x (tri x x (tri x z (tri z z (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxxxxyyyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xxxxzzzyy ~ z^9`: `hub9_xxxxyyyzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xxxxzzzyy (P W : Word) :
    R (tri x x (tri x x (tri z z (tri z y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxxxyyyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxxyxxxzz ~ z^9` -/
theorem hub9_xxxyxxxzz (P W : Word) :
    R (tri x x (tri x y (tri x x (tri x z (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W))))) (tie_push tie_refl tie_cong (tie_F_xyyy
  (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri x x (tri x P W))))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri x x (tri x P W))))) (tie_N23_y x y (tri y z z) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_z y y z (tri x x (tri x P W))))) (tie_F_xyyy (tri z z (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x (tri x P W))))) (tie_N23_z y z (tri z x x) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x (tri x P W))))) (tie_F_yzzz (tri x x (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x P) W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x x (tri x x P)) W)))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_SF_x_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y P) (tie_refl W)))) (tie_push tie_refl tie_cong
  (tie_N23_z z z (tri z z (tri z z P)) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z (tri z z P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxxyyxxxz ~ z^9` -/
theorem hub9_xxxyyxxxz (P W : Word) :
    R (tri x x (tri x y (tri y x (tri x x (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z P) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx P)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x P) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x P W))))) (tie_push tie_refl tie_cong (tie_F_xyyy (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri x x (tri x P W))))))
    (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri x x (tri x P W))))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri x x (tri x P W))))) (tie_N23_y x y (tri y z z) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_z y y z (tri x x (tri x P W))))) (tie_F_xyyy (tri z z (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x (tri x P W))))) (tie_N23_z y z (tri z x x) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x (tri x P W))))) (tie_F_yzzz (tri x x (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x P) W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x x (tri x x P)) W)))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_SF_x_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y P) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_N23_z z z (tri z z (tri z z P)) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_N23_z z z (tri z z P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxxyyyxxx ~ z^9` -/
theorem hub9_xxxyyyxxx (P W : Word) :
    R (tri x x (tri x y (tri y y (tri x x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri x x (tri x P W))))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri x x (tri x P W))))) (tie_N23_y x y (tri y z z) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_z y y z (tri x x (tri x P W))))) (tie_F_xyyy (tri z z (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x (tri x P W))))) (tie_N23_z y z (tri z x x) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x (tri x P
  W))))) (tie_F_yzzz (tri x x (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x P) W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x x (tri x x P)) W)))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_SF_x_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y P) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_N23_z z z (tri z z (tri z z P)) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z (tri z z P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z P W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y in
/-- `xxxzyyyxx ~ z^9` -/
theorem hub9_xxxzyyyxx (P W : Word) :
    R (tri x x (tri x z (tri y y (tri y x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_N23_y x y (tri y x x) (tri x P W)) (tie_meet (tie_cong (tie_refl x) (tie_F_zyyy x) (tie_refl (tri x P W))) (tie_N23_y x z (tri y y x) (tri x P W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x P W)) (tie_meet (tie_meet (tie_F_yxxx (tri z P W)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x P W)) (tie_meet (tie_N23_x y x (tri x z P) W) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx P) (tie_refl W)) (tie_N23_x y y (tri x x P) W))))) (tie_meet (tie_N23_x x x z (tri z P W)) (tie_refl (tri x (tri x x z) (tri z P W)))))) (tie_meet (tie_N23_x y y x (tri x P W)) (tie_refl (tri y (tri y x x) (tri x P W)))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z P W)) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z P W))) (tie_N23_x x y (tri x x z) (tri z P W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z x x z (tri z P W)))))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y y y x (tri x P W))))) (tie_SF_x_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri z z (tri z P W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `xxxzzyyyx ~ z^9`: `hub9_yyyxxzzzy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xxxzzyyyx (P W : Word) :
    R (tri x x (tri x z (tri z y (tri y y (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyyxxzzzy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `xxxzzzyyy ~ z^9`: `hub9_yyyxxxzzz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xxxzzzyyy (P W : Word) :
    R (tri x x (tri x z (tri z z (tri y y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyyxxxzzz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xxyxxxzzy ~ z^9`: `hub9_xxzxxxyyz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xxyxxxzzy (P W : Word) :
    R (tri x x (tri y x (tri x x (tri z z (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxzxxxyyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xxyyxxxzy ~ z^9`: `hub9_xxzzxxxyz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xxyyxxxzy (P W : Word) :
    R (tri x x (tri y y (tri x x (tri x z (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxzzxxxyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xxyyyxxxy ~ z^9`: `hub9_xxzzzxxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xxyyyxxxy (P W : Word) :
    R (tri x x (tri y y (tri y x (tri x x (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxzzzxxxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxyyyzxxx ~ z^9` -/
theorem hub9_xxyyyzxxx (P W : Word) :
    R (tri x x (tri y y (tri y z (tri x x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri x x (tri x P W))))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri x x (tri x P W))))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri x x (tri x P W))))) (tie_N23_y x y (tri y z z) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_z y y z (tri x x (tri x P W))))) (tie_F_xyyy (tri z z (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri x P W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x (tri x P W)))))) (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x (tri x P W))))) (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x (tri x P W))))) (tie_N23_z y z (tri z x x) (tri x x (tri x P W)))) (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x (tri x P W))))) (tie_F_yzzz (tri x x (tri x x (tri x P W))))) (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x P W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x P) W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x x (tri x x P)) W)))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_SF_x_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y P) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_N23_z z z (tri z z (tri z z P)) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z (tri z z P) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z P W))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `xxzyyyxxy ~ z^9`: `hub9_yyxzzzyyz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xxzyyyxxy (P W : Word) :
    R (tri x x (tri z y (tri y y (tri x x (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyxzzzyyz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `xxzzyyyxy ~ z^9`: `hub9_yyxxzzzyz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xxzzyyyxy (P W : Word) :
    R (tri x x (tri z z (tri y y (tri y x (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyxxzzzyz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `xxzzzyyyy ~ z^9`: `hub9_yyxxxzzzz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xxzzzyyyy (P W : Word) :
    R (tri x x (tri z z (tri z y (tri y y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyxxxzzzz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xyxxxzzyy ~ z^9`: `hub9_xzxxxyyzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xyxxxzzyy (P W : Word) :
    R (tri x y (tri x x (tri x z (tri z y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xzxxxyyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xyyxxxzyy ~ z^9`: `hub9_xzzxxxyzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_xyyxxxzyy (P W : Word) :
    R (tri x y (tri y x (tri x x (tri z y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xzzxxxyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `xyyyxxxyy ~ z^9`: `hub9_yzzzyyyzz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xyyyxxxyy (P W : Word) :
    R (tri x y (tri y y (tri x x (tri x y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yzzzyyyzz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `xyyyzxxxy ~ z^9`: `hub9_yzzzxyyyz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xyyyzxxxy (P W : Word) :
    R (tri x y (tri y y (tri z x (tri x x (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yzzzxyyyz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_zxxx tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `xyyyzzxxx ~ z^9`: `hub9_yzzzxxyyy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xyyyzzxxx (P W : Word) :
    R (tri x y (tri y y (tri z z (tri x x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yzzzxxyyy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_zxxx tie_F_xyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `xzyyyxxyy ~ z^9`: `hub9_yxzzzyyzz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xzyyyxxyy (P W : Word) :
    R (tri x z (tri y y (tri y x (tri x y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yxzzzyyzz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `xzzyyyxyy ~ z^9`: `hub9_yxxzzzyzz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xzzyyyxyy (P W : Word) :
    R (tri x z (tri z y (tri y y (tri x y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yxxzzzyzz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `xzzzyyyyy ~ z^9`: `hub9_yxxxzzzzz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_xzzzyyyyy (P W : Word) :
    R (tri x z (tri z z (tri y y (tri y y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yxxxzzzzz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `yxxxyyyxx ~ z^9`: `hub9_xzzzxxxzz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_yxxxyyyxx (P W : Word) :
    R (tri y x (tri x x (tri y y (tri y x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xzzzxxxzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_yzzz tie_F_xzzz tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `yxxxzyyyx ~ z^9`: `hub9_zyyyxzzzy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
one application -/
theorem hub9_yxxxzyyyx (P W : Word) :
    R (tri y x (tri x x (tri z y (tri y y (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_zyyyxzzzy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_xzzz tie_F_yzzz tie_F_yxxx tie_F_zyyy tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- `yxxxzzyyy ~ z^9`: `hub9_yzzzxxyyy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yxxxzzyyy (P W : Word) :
    R (tri y x (tri x x (tri z z (tri y y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yzzzxxyyy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz tie_F_zyyy tie_F_yxxx tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x in
/-- `yxxyyyzxx ~ z^9`: `hub9_yzzyyyxzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yxxyyyzxx (P W : Word) :
    R (tri y x (tri x y (tri y y (tri z x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yzzyyyxzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x in
/-- `yxyyyzzxx ~ z^9`: `hub9_yzyyyxxzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yxyyyzzxx (P W : Word) :
    R (tri y x (tri y y (tri y z (tri z x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yzyyyxxzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x in
/-- `yyxxxyyyx ~ z^9`: `hub9_yyzzzyyyz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yyxxxyyyx (P W : Word) :
    R (tri y y (tri x x (tri x y (tri y y (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyzzzyyyz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `yyxxxzyyy ~ z^9`: `hub9_xxyyyzxxx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application -/
theorem hub9_yyxxxzyyy (P W : Word) :
    R (tri y y (tri x x (tri x z (tri y y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxyyyzxxx (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_yxxx tie_F_xzzz tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x in
/-- `yyxxyyyzx ~ z^9`: `hub9_yyzzyyyxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yyxxyyyzx (P W : Word) :
    R (tri y y (tri x x (tri y y (tri y z (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyzzyyyxz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x in
/-- `yyxyyyzzx ~ z^9`: `hub9_yyzyyyxxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yyxyyyzzx (P W : Word) :
    R (tri y y (tri x y (tri y y (tri z z (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyzyyyxxz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `yyyxxxyyy ~ z^9` -/
theorem hub9_yyyxxxyyy (P W : Word) :
    R (tri y y (tri y x (tri x x (tri y y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_N23_y y y (tri y z z) (tri z P W)) (tie_meet (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z P W))) (tie_N23_y y x (tri y y z) (tri z P W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z y y z (tri z P W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_F_xyyy (tri z P W)) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y P W)) (tie_meet (tie_N23_y x y (tri y z P) W) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy P) (tie_refl W)) (tie_N23_y x x (tri y y P) W))))) (tie_meet (tie_N23_y y y z (tri z P W)) (tie_refl (tri y (tri y y z) (tri z P W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y P W)))))) (tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri z z (tri z P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `yyyxxyyyz ~ z^9` -/
theorem hub9_yyyxxyyyz (P W : Word) :
    R (tri y y (tri y x (tri x y (tri y y (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_N23_y y y (tri y z z) (tri z P W)) (tie_meet (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z P W))) (tie_N23_y y x (tri y y z) (tri z P W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z y y z (tri z P W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri z P W)) (tie_refl (tri y (tri y y z) (tri z P W)))) (tie_meet (tie_F_xyyy (tri z P W)) (tie_refl (tri x y (tri y y (tri z P W))))))))) (tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri z z (tri z P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `yyyxyyyzz ~ z^9` -/
theorem hub9_yyyxyyyzz (P W : Word) :
    R (tri y y (tri y x (tri y y (tri y z (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_N23_y y y (tri y z z) (tri z P W)) (tie_meet (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z P W))) (tie_N23_y y x (tri y y z) (tri z P W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z y y z (tri z P W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_y y y z (tri z P W))))) (tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri z z (tri z P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `yyyyyyzzz ~ z^9`: `hub9_yyyyyyxxx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yyyyyyzzz (P W : Word) :
    R (tri y y (tri y y (tri y y (tri z z (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyyyyyxxx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x in
/-- `yyyyyzzzx ~ z^9`: `hub9_yyyyyxxxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yyyyyzzzx (P W : Word) :
    R (tri y y (tri y y (tri y z (tri z z (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyyyyxxxz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_x in
/-- `yyyyzzzxx ~ z^9`: `hub9_yyyyxxxzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_yyyyzzzxx (P W : Word) :
    R (tri y y (tri y y (tri z z (tri z x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyyyxxxzz (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `yyyzxxxyy ~ z^9` -/
theorem hub9_yyyzxxxyy (P W : Word) :
    R (tri y y (tri y z (tri x x (tri x y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_N23_x y x (tri x y y) (tri y P W)) (tie_meet (tie_cong (tie_refl y) (tie_F_zxxx y) (tie_refl (tri y P W))) (tie_N23_x y z (tri x x y) (tri y P W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y P W)) (tie_meet (tie_meet (tie_F_xyyy (tri z P W)) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y P W)) (tie_meet (tie_N23_y x y (tri y z P) W) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy P) (tie_refl W)) (tie_N23_y x x (tri y y P) W))))) (tie_meet (tie_N23_y y y z (tri z P W)) (tie_refl (tri y (tri y y z) (tri z P W)))))) (tie_meet (tie_N23_y x x y (tri y P W)) (tie_refl (tri x (tri x y y) (tri y P W)))))) (tie_meet (tie_meet (tie_N23_y y y (tri y z z) (tri z P W)) (tie_meet (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z P W))) (tie_N23_y y x (tri y y z) (tri z P W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z y y z (tri z P W)))))) (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x x x y (tri y P W))))) (tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri z z (tri z P W)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `yyyzzxxxy ~ z^9`: `hub9_xxxyyzzzx` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_yyyzzxxxy (P W : Word) :
    R (tri y y (tri y z (tri z x (tri x x (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxxyyzzzx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_yzzz tie_F_xzzz tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `yyyzzzxxx ~ z^9`: `hub9_xxxyyyzzz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_yyyzzzxxx (P W : Word) :
    R (tri y y (tri y z (tri z z (tri x x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxxyyyzzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_yzzz tie_F_xzzz tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `yyzxxxyyx ~ z^9`: `hub9_xxyzzzxxz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_yyzxxxyyx (P W : Word) :
    R (tri y y (tri z x (tri x x (tri y y (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxyzzzxxz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_yzzz tie_F_xzzz tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `yyzzxxxyx ~ z^9`: `hub9_xxyyzzzxz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_yyzzxxxyx (P W : Word) :
    R (tri y y (tri z z (tri x x (tri x y (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxyyzzzxz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_yzzz tie_F_xzzz tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `yyzzzxxxx ~ z^9`: `hub9_xxyyyzzzz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_yyzzzxxxx (P W : Word) :
    R (tri y y (tri z z (tri z x (tri x x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxyyyzzzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_yzzz tie_F_xzzz tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `yzxxxyyxx ~ z^9`: `hub9_xyzzzxxzz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_yzxxxyyxx (P W : Word) :
    R (tri y z (tri x x (tri x y (tri y x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xyzzzxxzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_yzzz tie_F_xzzz tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `yzzxxxyxx ~ z^9`: `hub9_xyyzzzxzz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_yzzxxxyxx (P W : Word) :
    R (tri y z (tri z x (tri x x (tri y x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xyyzzzxzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_yzzz tie_F_xzzz tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `yzzzxxxxx ~ z^9`: `hub9_xyyyzzzzz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_yzzzxxxxx (P W : Word) :
    R (tri y z (tri z z (tri x x (tri x x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xyyyzzzzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_yzzz tie_F_xzzz tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zxxxxxxzz ~ z^9`: `hub9_yxxxxxxyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zxxxxxxzz (P W : Word) :
    R (tri z x (tri x x (tri x x (tri x z (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yxxxxxxyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zxxxyxxxz ~ z^9`: `hub9_yzzzxzzzy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_zxxxyxxxz (P W : Word) :
    R (tri z x (tri x x (tri y x (tri x x (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yzzzxzzzy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xzzz tie_F_yxxx tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zxxxyyxxx ~ z^9`: `hub9_yzzzxxzzz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
one application -/
theorem hub9_zxxxyyxxx (P W : Word) :
    R (tri z x (tri x x (tri y y (tri x x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yzzzxxzzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_zyyy tie_F_xzzz tie_F_zxxx tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `zyyyxxyyy ~ z^9` -/
theorem hub9_zyyyxxyyy (P W : Word) :
    R (tri z y (tri y y (tri x x (tri y y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri z P W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N12_z z z z (tri z P W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z z) (tri z P W)))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_N23_z z z z z)) (tie_refl (tri z P W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z (tri z (tri z z z) z) (tri z P W))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z z) z)) (tie_refl (tri z P W)))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_N12_z z z (tri z z z) z)) (tie_refl (tri z P W))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_N12_z (tri z z z) z z z)) (tie_refl (tri z P W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z (tri (tri z z z) z z) z (tri z P W))) (tie_cong (tie_N23_z z (tri z z z) z z) (tie_refl z) (tie_refl (tri z P W)))) (tie_trans tie_refl tie_meet (tie_cong (tie_N23_z z z z (tri z z z)) (tie_refl z)
    (tie_refl (tri z P W))) (tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z z))) (tie_refl z) (tie_refl (tri z P W))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_push tie_refl tie_cong (tie_N12_z z z z z)) (tie_refl z) (tie_refl (tri z P W))) (tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z z) z)) (tie_refl z) (tie_refl (tri z P W)))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_N23_z z z z z)) (tie_refl z)) (tie_refl z) (tie_refl (tri z P W))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_N12_z z z z z)) (tie_refl z)) (tie_refl z) (tie_refl (tri z P W))) (tie_cong (tie_back tie_refl tie_meet (tie_N12_z z (tri z z z) z z)) (tie_refl z) (tie_refl (tri z P W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_N23_z z z z z) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl (tri z P W))) (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z z)) (tie_refl z) (tie_refl z)) (tie_refl z) (tie_refl (tri z P W)))) (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet
    (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x z)) (tie_refl z) (tie_refl (tri z P W))) (tie_cong (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y) (tie_refl z) (tie_refl (tri z P W))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_N23_y (tri z y y) y y y)) (tie_refl z) (tie_refl (tri z P W))) (tie_N12_y (tri z y y) (tri y y y) z (tri z P W))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y y)) (tie_N12_y y y y z) (tie_refl (tri z P W))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y y)) (tie_N23_y y y y z) (tie_refl (tri z P W))) (tie_N23_y (tri z y y) y (tri y y z) (tri z P W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z P W))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z P W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y P W)))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z P) W))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy P)) (tie_refl W))) (tie_N12_y z y y (tri x (tri x y (tri y y P)) W))) (tie_trans tie_refl tie_meet
    (tie_N23_y z y y (tri x (tri x y (tri y y P)) W)) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y P) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y P W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `zyyyxyyyz ~ z^9` -/
theorem hub9_zyyyxyyyz (P W : Word) :
    R (tri z y (tri y y (tri x y (tri y y (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_xyyy (tri z P W)) (tie_refl (tri x y (tri y y (tri z P W))))))) (tie_meet (tie_N23_y z y y (tri y y (tri y z (tri z P W)))) (tie_meet (tie_N12_y z y y (tri y y (tri y z (tri z P W)))) (tie_meet (tie_N23_y (tri z y y) y y (tri y z (tri z P W))) (tie_meet (tie_N12_y (tri z y y) y y (tri y z (tri z P W))) (tie_meet (tie_N23_y (tri (tri z y y) y y) y z (tri z P W)) (tie_meet (tie_meet (tie_N12_z z z z (tri z z (tri z z (tri z P W)))) (tie_meet (tie_N23_z (tri z z z) z z (tri z z (tri z P W))) (tie_meet (tie_N12_z (tri z z z) z z (tri z z (tri z P W))) (tie_meet (tie_N23_z (tri (tri z z z) z z) z z (tri z P W)) (tie_meet (tie_N12_z (tri (tri z z z) z z) z z (tri z P W)) (tie_meet (tie_cong (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x z) (tie_refl z) (tie_refl (tri z P W))) (tie_N12_y (tri (tri z y y) y y) y z (tri z P W)))))))) (tie_N23_z z z z (tri z z (tri z z (tri z P W))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `zyyyyyyzz ~ z^9`: `hub9_xyyyyyyxx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zyyyyyyzz (P W : Word) :
    R (tri z y (tri y y (tri y y (tri y z (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xyyyyyyxx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_yxxx tie_pbB_x P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzxxxxxxz ~ z^9`: `hub9_yyxxxxxxy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzxxxxxxz (P W : Word) :
    R (tri z z (tri x x (tri x x (tri x x (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyxxxxxxy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y P W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzxxxyxxx ~ z^9` -/
theorem hub9_zzxxxyxxx (P W : Word) :
    R (tri z z (tri x x (tri x y (tri x x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_N23_x x x (tri x z P) W) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx P) (tie_refl W)) (tie_N23_x x y (tri x x P) W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z x x P W))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x x x P W)))) (tie_SF_x_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri z P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `zzyyyxyyy ~ z^9` -/
theorem hub9_zzyyyxyyy (P W : Word) :
    R (tri z z (tri y y (tri y x (tri y y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_N23_y y y (tri y z P) W) (tie_meet (tie_cong (tie_refl y) (tie_F_xyyy P) (tie_refl W)) (tie_N23_y y x (tri y y P) W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z y y P W))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_y y y P W)))) (tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri z P W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x in
/-- `zzyyyyyyz ~ z^9`: `hub9_xxyyyyyyx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzyyyyyyz (P W : Word) :
    R (tri z z (tri y y (tri y y (tri y y (tri z P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxyyyyyyx (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_zxxx tie_pbF_x P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zzzxxxxxx ~ z^9`: `hub9_yyyxxxxxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem hub9_zzzxxxxxx (P W : Word) :
    R (tri z z (tri z x (tri x x (tri x x (tri x P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_yyyxxxxxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y P W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x in
/-- `zzzyyyyyy ~ z^9`: `hub9_xxxyyyyyy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application -/
theorem hub9_zzzyyyyyy (P W : Word) :
    R (tri z z (tri z y (tri y y (tri y y (tri y P W)))))
      (tri z z (tri z z (tri z z (tri z z (tri z P W))))) :=
  hub9_xxxyyyyyy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_yzzz tie_F_zyyy tie_F_yxxx tie_pbB_x P W

/-! ## The class of `x^12` at count 12: the products of four cubes, of two doubles and two mirror doubles, and of two palindromes between a double and a mirror double -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxxxxxyyyyyy ~ x^12` -/
theorem p2_xxxxxxyyyyyy (W : Word) :
    R (tri x x (tri x x (tri x x (tri y y (tri y y (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z _)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxxxxxzzzzzz ~ x^12`: `p2_xxxxxxyyyyyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxxxxxzzzzzz (W : Word) :
    R (tri x x (tri x x (tri x x (tri z z (tri z z (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxxxxxyyyyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxxyyyxxxzzz ~ x^12` -/
theorem p2_xxxyyyxxxzzz (W : Word) :
    R (tri x x (tri x y (tri y y (tri x x (tri x z (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z W))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z W))) (tie_N23_x y y (tri x x z) (tri z z W)))))) (tie_meet (tie_N23_x x x z (tri z z (tri z z W))) (tie_refl (tri x (tri x x z) (tri z z (tri z z W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z (tri z z W))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z W)))) (tie_N23_x x y (tri x x z) (tri z z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z W))) (tie_refl (tri x (tri x z z) (tri z z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxxyyyyyyxxx ~ x^12`: `loop_TT'` cited at its words: the same statement -/
theorem p2_xxxyyyyyyxxx (W : Word) :
    R (tri x x (tri x y (tri y y (tri y y (tri y x (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  loop_TT' tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxxyyyzzzyyy ~ x^12` -/
theorem p2_xxxyyyzzzyyy (W : Word) :
    R (tri x x (tri x y (tri y y (tri z z (tri z y (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri z y (tri y y W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri z y (tri y y W))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri z y (tri y y W))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z y (tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri z y (tri y y W))) (tie_refl (tri y (tri y y z) (tri z y (tri y y W))))) (tie_meet (tie_F_xyyy (tri z y (tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y y (tri y y W))) (tie_meet (tie_N23_y x y (tri y z y) (tri y y W)) (tie_meet (tie_meet (tie_N23_y x x (tri y y y) (tri y y W)) (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl (tri y y W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y y (tri y y W)) (tie_refl (tri y (tri y y y) (tri y y W)))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxxzzzxxxyyy ~ x^12`: `p2_xxxyyyxxxzzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxxzzzxxxyyy (W : Word) :
    R (tri x x (tri x z (tri z z (tri x x (tri x y (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxxyyyxxxzzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xxxzzzyyyzzz ~ x^12`: `p2_xxxyyyzzzyyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxxzzzyyyzzz (W : Word) :
    R (tri x x (tri x z (tri z z (tri y y (tri y z (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxxyyyzzzyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxxzzzzzzxxx ~ x^12`: `loop_TT'` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem p2_xxxzzzzzzxxx (W : Word) :
    R (tri x x (tri x z (tri z z (tri z z (tri z x (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  loop_TT' (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxyxxzzzyzzx ~ x^12` -/
theorem p2_xxyxxzzzyzzx (W : Word) :
    R (tri x x (tri y x (tri x z (tri z z (tri y z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z x W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x z (tri z y z) (tri z x W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z x W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z z (tri z x W))))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z x W))) (tie_meet (tie_N12_z x z z (tri z z (tri z x W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z x W))))))) (tie_N23_x x x x (tri x x (tri x x W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxyxzzzyyzzx ~ x^12` -/
theorem p2_xxyxzzzyyzzx (W : Word) :
    R (tri x x (tri y x (tri z z (tri z y (tri y z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z x W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z x W))) (tie_meet (tie_N23_z x z (tri z y z) (tri z x W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z x W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z z (tri z x W)))))) (tie_F_xzzz (tri y z (tri z x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z x W))) (tie_meet (tie_N12_z x z z (tri z z (tri z x W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z x W))))))) (tie_N23_x x x x (tri x x (tri x x W)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxyyxxxzzzzx ~ x^12` -/
theorem p2_xxyyxxxzzzzx (W : Word) :
    R (tri x x (tri y y (tri x x (tri x z (tri z z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z (tri z z (tri z x W)))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z x W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z (tri z x W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z x W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri z x W)))) (tie_N23_x y y (tri x x z) (tri z z (tri z x W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z x W))) (tie_meet (tie_N12_z x z z (tri z z (tri z x W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z x W))))))) (tie_N23_x x x x (tri x x (tri x x W))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxyyyxxxzzzx ~ x^12` -/
theorem p2_xxyyyxxxzzzx (W : Word) :
    R (tri x x (tri y y (tri y x (tri x x (tri z z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z (tri z x W))) (tie_refl (tri x (tri x x z) (tri z z (tri z x W))))) (tie_meet (tie_F_yxxx (tri z z (tri z x W))) (tie_refl (tri y x (tri x x (tri z z (tri z x W)))))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z x W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z (tri z x W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z x W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri z x W)))) (tie_N23_x y y (tri x x z) (tri z z (tri z x W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z x W))) (tie_meet (tie_N12_z x z z (tri z z (tri z x W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z x W))))))) (tie_N23_x x x x (tri x x (tri x x W))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xxyyyzxxzzzy ~ x^12` -/
theorem p2_xxyyyzxxzzzy (W : Word) :
    R (tri x x (tri y y (tri y z (tri x x (tri z z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_xyyy (tri x x (tri z z (tri z y W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z W))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z W))) (tie_N23_x y y (tri x x z) (tri z z W)))))) (tie_meet (tie_N23_x x x z (tri z z (tri z z W))) (tie_refl (tri x (tri x x z) (tri z z (tri z z W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z W)) (tie_refl (tri x (tri x x z) (tri z z W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_F_xzzz W)))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z W)))) (tie_N23_x x y (tri x x z) (tri z z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z W))) (tie_refl (tri x (tri x z z) (tri z z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxyyyzxzzzyy ~ x^12` -/
theorem p2_xxyyyzxzzzyy (W : Word) :
    R (tri x x (tri y y (tri y z (tri x z (tri z z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_xyyy (tri x z (tri z z (tri y y W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_z y y z (tri z y (tri y y W))) (tie_refl (tri y (tri y z z) (tri z y (tri y y W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_xzzz (tri y y W)) (tie_refl (tri x z (tri z z (tri y y W)))))))) (tie_meet (tie_N23_y x y (tri y z z) (tri z y (tri y y W))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri z y (tri y y W))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z y (tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri z y (tri y y W))) (tie_refl (tri y (tri y y z) (tri z y (tri y y W))))) (tie_meet (tie_F_xyyy (tri z y (tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y y (tri y y W))) (tie_meet (tie_N23_y x y (tri y z y) (tri y y W)) (tie_meet (tie_meet (tie_N23_y x x (tri y y y) (tri y y W)) (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl (tri y y W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y y (tri y y W)) (tie_refl (tri y (tri y y y) (tri y y W)))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxyyyzyxxxzz ~ x^12` -/
theorem p2_xxyyyzyxxxzz (W : Word) :
    R (tri x x (tri y y (tri y z (tri y x (tri x x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_xyyy (tri y x (tri x x (tri z z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x y x (tri x z z) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x z) W) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z W) (tie_refl (tri x (tri x x z) W))) (tie_meet (tie_F_yxxx W) (tie_refl (tri y x (tri x x W)))))))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z W))))) (tie_meet (tie_N23_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N12_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N12_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x x W))) (tie_N12_y (tri (tri x y y) y y) y x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxyyyzyyxxxz ~ x^12` -/
theorem p2_xxyyyzyyxxxz (W : Word) :
    R (tri x x (tri y y (tri y z (tri y y (tri x x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_xyyy (tri y y (tri x x (tri x z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_F_yxxx W)))) (tie_meet (tie_N23_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N12_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N12_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x x W))) (tie_N12_y (tri (tri x y y) y y) y x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxyyyzzyyyxx ~ x^12` -/
theorem p2_xxyyyzzyyyxx (W : Word) :
    R (tri x x (tri y y (tri y z (tri z y (tri y y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri y y (tri y x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y (tri y y x) (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y y (tri y y x)) (tri x x W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z x)) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x (tri x x x)) (tri x x W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x x) (tri x x W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxyyyzzzyyyx ~ x^12` -/
theorem p2_xxyyyzzzyyyx (W : Word) :
    R (tri x x (tri y y (tri y z (tri z z (tri y y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_xyyy (tri z z (tri y y (tri y x W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y y (tri y x W)))) (tie_meet (tie_N23_y x y (tri y z z) (tri y y (tri y x W))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y y (tri y x W))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y y (tri y x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri y y (tri y x W))) (tie_refl (tri y (tri y y z) (tri y y (tri y x W))))) (tie_meet (tie_F_xyyy (tri y y (tri y x W))) (tie_meet (tie_N23_y x y y (tri y y (tri y x W))) (tie_meet (tie_N12_y x y y (tri y y (tri y x W))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x W)) (tie_meet (tie_N12_y (tri x y y) y y (tri y x W)) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x W) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl W)) (tie_N12_y (tri (tri x y y) y y) y x W))))))) (tie_N23_x x x x (tri x x (tri x x W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxyyzyyyxxzx ~ x^12` -/
theorem p2_xxyyzyyyxxzx (W : Word) :
    R (tri x x (tri y y (tri z y (tri y y (tri x x (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x W)) (tie_meet (tie_N23_x y x (tri x z x) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x x) W) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x W)))))) (tie_meet (tie_F_zyyy (tri x x (tri z x W))) (tie_refl (tri z y (tri y y (tri x x (tri z x W)))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxyzyyyxxzzx ~ x^12` -/
theorem p2_xxyzyyyxxzzx (W : Word) :
    R (tri x x (tri y z (tri y y (tri y x (tri x z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_y y y x (tri x z (tri z x W)))) (tie_meet (tie_meet (tie_N23_y y y (tri y x x) (tri x z (tri z x W))) (tie_meet (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x z (tri z x W)))) (tie_N23_y y z (tri y y x) (tri x z (tri z x W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_yxxx (tri z x W)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x W)) (tie_meet (tie_N23_x y x (tri x z x) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x x) W) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x W))))))) (tie_meet (tie_N23_x y y x (tri x z (tri z x W))) (tie_refl (tri y (tri y x x) (tri x z (tri z x W))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x W))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xxyzzyyyxzzx ~ x^12` -/
theorem p2_xxyzzyyyxzzx (W : Word) :
    R (tri x x (tri y z (tri z y (tri y y (tri x z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y x (tri x z (tri z x W))) (tie_refl (tri y (tri y y x) (tri x z (tri z x W))))) (tie_meet (tie_F_zyyy (tri x z (tri z x W))) (tie_refl (tri z y (tri y y (tri x z (tri z x W)))))))) (tie_meet (tie_meet (tie_N23_y y y (tri y x x) (tri x z (tri z x W))) (tie_meet (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x z (tri z x W)))) (tie_N23_y y z (tri y y x) (tri x z (tri z x W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_yxxx (tri z x W)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x W)) (tie_meet (tie_N23_x y x (tri x z x) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x x) W) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x W))))))) (tie_meet (tie_N23_x y y x (tri x z (tri z x W))) (tie_refl (tri y (tri y x x) (tri x z (tri z x W))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxzxxyyyzyyx ~ x^12`: `p2_xxyxxzzzyzzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzxxyyyzyyx (W : Word) :
    R (tri x x (tri z x (tri x y (tri y y (tri z y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyxxzzzyzzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxzxyyyzzyyx ~ x^12`: `p2_xxyxzzzyyzzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzxyyyzzyyx (W : Word) :
    R (tri x x (tri z x (tri y y (tri y z (tri z y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyxzzzyyzzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxzyyzzzxyyx ~ x^12`: `p2_xxyzzyyyxzzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzyyzzzxyyx (W : Word) :
    R (tri x x (tri z y (tri y z (tri z z (tri x y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyzzyyyxzzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxzyzzzxxyyx ~ x^12`: `p2_xxyzyyyxxzzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzyzzzxxyyx (W : Word) :
    R (tri x x (tri z y (tri z z (tri z x (tri x y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyzyyyxxzzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxzzxxxyyyyx ~ x^12`: `p2_xxyyxxxzzzzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzzxxxyyyyx (W : Word) :
    R (tri x x (tri z z (tri x x (tri x y (tri y y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyyxxxzzzzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xxzzyzzzxxyx ~ x^12`: `p2_xxyyzyyyxxzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzzyzzzxxyx (W : Word) :
    R (tri x x (tri z z (tri y z (tri z z (tri x x (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyyzyyyxxzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xxzzzxxxyyyx ~ x^12`: `p2_xxyyyxxxzzzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzzzxxxyyyx (W : Word) :
    R (tri x x (tri z z (tri z x (tri x x (tri y y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyyyxxxzzzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxzzzyxxyyyz ~ x^12` -/
theorem p2_xxzzzyxxyyyz (W : Word) :
    R (tri x x (tri z z (tri z y (tri x x (tri y y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri x x (tri y y (tri y z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x y (tri y z z) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri y z (tri z z W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_z x z (tri z y y) (tri y z (tri z z W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri y z (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri y z (tri z z W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y z (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y z) (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz z)) (tie_refl (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x (tri x z (tri z z z)) z W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl z)) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_cong (tie_N12_x x x x x) (tie_refl x) (tie_refl x)) (tie_refl W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N12_x x (tri x x x) x x) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N23_x x (tri x x x) x x) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N23_x x x x (tri x x x)) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x (tri x x x)) W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x x x (tri x x x) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x (tri x x x) x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_N12_x x x x x) (tie_refl x) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N12_x x (tri x x x) x W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N12_x x x x x) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N23_x x x x x) (tie_refl W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x x) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xxzzzyxyyyzz ~ x^12` -/
theorem p2_xxzzzyxyyyzz (W : Word) :
    R (tri x x (tri z z (tri z y (tri x y (tri y y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_xzzz (tri x y (tri y y (tri z z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_y z z y (tri y z (tri z z W))) (tie_refl (tri z (tri z y y) (tri y z (tri z z W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_F_xyyy (tri z z W)) (tie_refl (tri x y (tri y y (tri z z W)))))))) (tie_meet (tie_N23_z x z (tri z y y) (tri y z (tri z z W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri y z (tri z z W))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri y z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (tri y z (tri z z W))) (tie_refl (tri z (tri z z y) (tri y z (tri z z W))))) (tie_meet (tie_F_xzzz (tri y z (tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z z W))) (tie_meet (tie_N23_z x z (tri z y z) (tri z z W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z z W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z z W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z z (tri z z W)) (tie_refl (tri z (tri z z z) (tri z z W)))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxzzzyyyzzzx ~ x^12`: `p2_xxyyyzzzyyyx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzzzyyyzzzx (W : Word) :
    R (tri x x (tri z z (tri z y (tri y y (tri z z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyyyzzzyyyx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xxzzzyyzzzxx ~ x^12`: `p2_xxyyyzzyyyxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzzzyyzzzxx (W : Word) :
    R (tri x x (tri z z (tri z y (tri y z (tri z z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyyyzzyyyxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxzzzyzxxxyy ~ x^12`: `p2_xxyyyzyxxxzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzzzyzxxxyy (W : Word) :
    R (tri x x (tri z z (tri z y (tri z x (tri x x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyyyzyxxxzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xxzzzyzzxxxy ~ x^12`: `p2_xxyyyzyyxxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xxzzzyzzxxxy (W : Word) :
    R (tri x x (tri z z (tri z y (tri z z (tri x x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xxyyyzyyxxxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xyxxxzzyzzzx ~ x^12` -/
theorem p2_xyxxxzzyzzzx (W : Word) :
    R (tri x y (tri x x (tri x z (tri z y (tri z z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_x x x z (tri z y (tri z z (tri z x W))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z y (tri z z (tri z x W)))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z y (tri z z (tri z x W))))) (tie_N23_x x y (tri x x z) (tri z y (tri z z (tri z x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (tri z y (tri z z (tri z x W)))) (tie_refl (tri x (tri x z z) (tri z y (tri z z (tri z x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_xzzz (tri z z (tri z x W))) (tie_meet (tie_N23_z x z z (tri z z (tri z x W))) (tie_meet (tie_N12_z x z z (tri z z (tri z x W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z x W))))))) (tie_N23_x x x x (tri x x (tri x x W))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xyxxzzzyzzxx ~ x^12` -/
theorem p2_xyxxzzzyzzxx (W : Word) :
    R (tri x y (tri x x (tri z z (tri z y (tri z z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z (tri z z (tri x x W)))) (tie_refl (tri x (tri x x z) (tri z z (tri z z (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_F_xzzz (tri z z (tri x x W)))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z z (tri x x W)))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z (tri x x W))))) (tie_N23_x x y (tri x x z) (tri z z (tri z z (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z (tri x x W)))) (tie_refl (tri x (tri x z z) (tri z z (tri z z (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x W))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xyyxxzzzyzxx ~ x^12` -/
theorem p2_xyyxxzzzyzxx (W : Word) :
    R (tri x y (tri y x (tri x z (tri z z (tri y z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z (tri z z (tri x x W)))) (tie_refl (tri x (tri x x z) (tri z z (tri z z (tri x x W)))))) (tie_meet (tie_F_yxxx (tri z z (tri z z (tri x x W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x z (tri z y z) (tri x x W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri x x W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri x x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z z (tri x x W))))) (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri x x W)))))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z z (tri x x W)))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z (tri x x W))))) (tie_N23_x x y (tri x x z) (tri z z (tri z z (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z (tri x x W)))) (tie_refl (tri x (tri x z z) (tri z z (tri z z (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x W))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xyyxzzzyyzxx ~ x^12` -/
theorem p2_xyyxzzzyyzxx (W : Word) :
    R (tri x y (tri y x (tri z z (tri z y (tri y z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z (tri z z (tri x x W)))) (tie_refl (tri x (tri x x z) (tri z z (tri z z (tri x x W)))))) (tie_meet (tie_F_yxxx (tri z z (tri z z (tri x x W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri x x W))) (tie_meet (tie_N23_z x z (tri z y z) (tri x x W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri x x W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri x x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z z (tri x x W)))))) (tie_F_xzzz (tri y z (tri x x W)))))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z z (tri x x W)))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z (tri x x W))))) (tie_N23_x x y (tri x x z) (tri z z (tri z z (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z (tri x x W)))) (tie_refl (tri x (tri x z z) (tri z z (tri z z (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x W))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `xyyyxxxzzzxx ~ x^12` -/
theorem p2_xyyyxxxzzzxx (W : Word) :
    R (tri x y (tri y y (tri x x (tri x z (tri z z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri x x W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z (tri x x W)))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri x x W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri x x W)))) (tie_N23_x y y (tri x x z) (tri z z (tri x x W))))))) (tie_meet (tie_N23_x x x z (tri z z (tri z z (tri x x W)))) (tie_refl (tri x (tri x x z) (tri z z (tri z z (tri x x W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z (tri z z (tri x x W)))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z z (tri x x W)))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z (tri x x W))))) (tie_N23_x x y (tri x x z) (tri z z (tri z z (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z (tri x x W)))) (tie_refl (tri x (tri x z z) (tri z z (tri z z (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xyyyyxxxzzxx ~ x^12` -/
theorem p2_xyyyyxxxzzxx (W : Word) :
    R (tri x y (tri y y (tri y x (tri x x (tri z z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x y x (tri x z z) (tri x x W)) (tie_meet (tie_meet (tie_N23_x y y (tri x x z) (tri x x W)) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri x x W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri x x W)) (tie_refl (tri x (tri x x z) (tri x x W)))) (tie_meet (tie_F_yxxx (tri x x W)) (tie_refl (tri y x (tri x x (tri x x W))))))))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri x x W)))))) (tie_meet (tie_N23_y x y y (tri y y (tri y x (tri x x (tri x x W))))) (tie_meet (tie_N12_y x y y (tri y y (tri y x (tri x x (tri x x W))))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x (tri x x (tri x x W)))) (tie_meet (tie_N12_y (tri x y y) y y (tri y x (tri x x (tri x x W)))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x x (tri x x W))) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x (tri x x W))))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x (tri x x W))) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x x (tri x x W))))
    (tie_N12_y (tri (tri x y y) y y) y x (tri x x (tri x x W))))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x (tri x x W)))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xyyyzyyxxxzx ~ x^12` -/
theorem p2_xyyyzyyxxxzx (W : Word) :
    R (tri x y (tri y y (tri z y (tri y x (tri x x (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x W)))))) (tie_F_xyyy (tri y y (tri y x (tri x x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) (tri x x (tri x x W)))))) (tie_push tie_refl tie_cong
  (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_N23_y y y (tri y x x) (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x x W))))))
    (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xyyyzzxxzzzy ~ x^12` -/
theorem p2_xyyyzzxxzzzy (W : Word) :
    R (tri x y (tri y y (tri z z (tri x x (tri z z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x z) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx W)))))) (tie_trans tie_refl tie_meet
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri y y (tri y x (tri x x W)))))) (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri y y (tri y x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri y y (tri y x (tri x x W))))) (tie_N23_y x x (tri y y z) (tri y y (tri y x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y y y z (tri y y (tri y x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri y y (tri y x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y (tri y y x) (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y y (tri y y x)) (tri x x W)))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z x) (tie_refl (tri x x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x (tri x x x)) (tri x x W)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x x) (tri x x W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xyyyzzxzzzyy ~ x^12` -/
theorem p2_xyyyzzxzzzyy (W : Word) :
    R (tri x y (tri y y (tri z z (tri x z (tri z z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri x z (tri z z (tri y y W))))) (tie_meet (tie_N23_y x y (tri y z z) (tri x z (tri z z (tri y y W)))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri x z (tri z z (tri y y W)))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri x z (tri z z (tri y y W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri x z (tri z z (tri y y W)))) (tie_refl (tri y (tri y y z) (tri x z (tri z z (tri y y W)))))) (tie_meet (tie_F_xyyy (tri x z (tri z z (tri y y W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_z y y z (tri z y (tri y y W))) (tie_refl (tri y (tri y z z) (tri z y (tri y y W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_F_xzzz (tri y y W)) (tie_refl (tri x z (tri z z (tri y y W)))))))) (tie_meet (tie_N23_y x y (tri y z z) (tri z y (tri y y W))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri z y (tri y y W))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z y (tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri z y (tri y y W))) (tie_refl (tri y (tri y y z) (tri z y (tri y y W))))) (tie_meet (tie_F_xyyy (tri z y (tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y y (tri y y W))) (tie_meet (tie_N23_y x y (tri y z y) (tri y y W)) (tie_meet (tie_meet (tie_N23_y x x (tri y y y) (tri y y W)) (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl (tri y y W)))) (tie_cong
    (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y y (tri y y W)) (tie_refl (tri y (tri y y y) (tri y y W)))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xyyyzzyxxxzz ~ x^12` -/
theorem p2_xyyyzzyxxxzz (W : Word) :
    R (tri x y (tri y y (tri z z (tri y x (tri x x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y x (tri x x (tri z z W))))) (tie_meet (tie_N23_y x y (tri y z z) (tri y x (tri x x (tri z z W)))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y x (tri x x (tri z z W)))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y x (tri x x (tri z z W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri y x (tri x x (tri z z W)))) (tie_refl (tri y (tri y y z) (tri y x (tri x x (tri z z W)))))) (tie_meet (tie_F_xyyy (tri y x (tri x x (tri z z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x y x (tri x z z) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x z) W) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z W) (tie_refl (tri x (tri x x z) W))) (tie_meet (tie_F_yxxx W) (tie_refl (tri y x (tri x x W)))))))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z W))))) (tie_meet (tie_N23_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N12_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N12_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet
    (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x x W))) (tie_N12_y (tri (tri x y y) y y) y x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xyyyzzyyxxxz ~ x^12` -/
theorem p2_xyyyzzyyxxxz (W : Word) :
    R (tri x y (tri y y (tri z z (tri y y (tri x x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y y (tri x x (tri x z W))))) (tie_meet (tie_N23_y x y (tri y z z) (tri y y (tri x x (tri x z W)))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y y (tri x x (tri x z W)))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y y (tri x x (tri x z W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri y y (tri x x (tri x z W)))) (tie_refl (tri y (tri y y z) (tri y y (tri x x (tri x z W)))))) (tie_meet (tie_F_xyyy (tri y y (tri x x (tri x z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_F_yxxx W)))) (tie_meet (tie_N23_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N12_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N12_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x)
    (tie_refl (tri x x W))) (tie_N12_y (tri (tri x y y) y y) y x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xyyyzzzyyyxx ~ x^12` -/
theorem p2_xyyyzzzyyyxx (W : Word) :
    R (tri x y (tri y y (tri z z (tri z y (tri y y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri z y (tri y y (tri x x W))))) (tie_meet (tie_N23_y x y (tri y z z) (tri z y (tri y y (tri x x W)))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri z y (tri y y (tri x x W)))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z y (tri y y (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri z y (tri y y (tri x x W)))) (tie_refl (tri y (tri y y z) (tri z y (tri y y (tri x x W)))))) (tie_meet (tie_F_xyyy (tri z y (tri y y (tri x x W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y y (tri y y (tri x x W)))) (tie_meet (tie_N23_y x y (tri y z y) (tri y y (tri x x W))) (tie_meet (tie_meet (tie_N23_y x x (tri y y y) (tri y y (tri x x W))) (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl (tri y y (tri x x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y y (tri y y (tri x x W))) (tie_refl (tri y (tri y y y) (tri y y (tri x x W))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x W))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xyyyzzzzyyyx ~ x^12` -/
theorem p2_xyyyzzzzyyyx (W : Word) :
    R (tri x y (tri y y (tri z z (tri z z (tri y y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri z z (tri y y (tri y x W)))))) (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri z z (tri y y (tri y x W)))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri z z (tri y y (tri y x W))))) (tie_N23_y x x (tri y y z) (tri z z (tri y y (tri y x W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z z (tri y y (tri y x W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z z (tri y y (tri y x W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri y y (tri y x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri y y (tri y x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri y y (tri y x W))))) (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y z) (tri y y (tri y x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z (tri y y (tri y x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y x x) W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `xyyzyyyxxzxx ~ x^12` -/
theorem p2_xyyzyyyxxzxx (W : Word) :
    R (tri x y (tri y z (tri y y (tri y x (tri x z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_N23_y x y z (tri y y (tri y x (tri x z (tri x x W))))) (tie_meet (tie_N12_y x y z (tri y y (tri y x (tri x z (tri x x W))))) (tie_meet (tie_cong (tie_refl (tri x y y)) (tie_refl z) (tie_N23_y y y x (tri x z (tri x x W)))) (tie_meet (tie_meet (tie_cong (tie_refl (tri x y y)) (tie_F_zyyy x) (tie_refl (tri x z (tri x x W)))) (tie_N23_y (tri x y y) z (tri y y x) (tri x z (tri x x W)))) (tie_meet (tie_meet (tie_N23_x (tri (tri x y y) y y) y x (tri x z (tri x x W))) (tie_N12_y (tri x y y) y (tri y x x) (tri x z (tri x x W)))) (tie_meet (tie_cong (tie_refl (tri (tri x y y) y y)) (tie_refl y) (tie_F_yxxx (tri x x W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x x (tri x x W))) (tie_meet (tie_meet (tie_N23_x x x (tri x x (tri x x x)) (tri x x (tri x x W))) (tie_meet (tie_N12_x x x (tri x x (tri x x x)) (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x (tri x x x) (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x (tri x x W))) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x x (tri x x W)))) (tie_N12_y (tri (tri x y y) y y) y x (tri x x (tri x x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_x x x (tri x x x) (tri x x (tri x x W))) (tie_refl (tri x (tri x x (tri x x x)) (tri x x (tri x x W))))) (tie_cong (tie_refl x) (tie_refl x)
    (tie_N23_x x x x (tri x x (tri x x W)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `xyyzzyyyxzxx ~ x^12` -/
theorem p2_xyyzzyyyxzxx (W : Word) :
    R (tri x y (tri y z (tri z y (tri y y (tri x z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_N23_y x y z (tri z y (tri y y (tri x z (tri x x W))))) (tie_meet (tie_N12_y x y z (tri z y (tri y y (tri x z (tri x x W))))) (tie_meet (tie_cong (tie_refl (tri x y y)) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y x (tri x z (tri x x W))) (tie_refl (tri y (tri y y x) (tri x z (tri x x W))))) (tie_meet (tie_F_zyyy (tri x z (tri x x W))) (tie_refl (tri z y (tri y y (tri x z (tri x x W)))))))) (tie_meet (tie_meet (tie_cong (tie_refl (tri x y y)) (tie_F_zyyy x) (tie_refl (tri x z (tri x x W)))) (tie_N23_y (tri x y y) z (tri y y x) (tri x z (tri x x W)))) (tie_meet (tie_meet (tie_N23_x (tri (tri x y y) y y) y x (tri x z (tri x x W))) (tie_N12_y (tri x y y) y (tri y x x) (tri x z (tri x x W)))) (tie_meet (tie_cong (tie_refl (tri (tri x y y) y y)) (tie_refl y) (tie_F_yxxx (tri x x W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x x (tri x x W))) (tie_meet (tie_meet (tie_N23_x x x (tri x x (tri x x x)) (tri x x (tri x x W))) (tie_meet (tie_N12_x x x (tri x x (tri x x x)) (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x (tri x x x) (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x (tri x x W))) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x x (tri x x W)))) (tie_N12_y (tri (tri x y y) y y) y x (tri x x (tri x x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet
    (tie_meet (tie_N23_x x x (tri x x x) (tri x x (tri x x W))) (tie_refl (tri x (tri x x (tri x x x)) (tri x x (tri x x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x x x (tri x x (tri x x W)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `xzxxxyyzyyyx ~ x^12`: `p2_xyxxxzzyzzzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzxxxyyzyyyx (W : Word) :
    R (tri x z (tri x x (tri x y (tri y z (tri y y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyxxxzzyzzzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xzxxyyyzyyxx ~ x^12`: `p2_xyxxzzzyzzxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzxxyyyzyyxx (W : Word) :
    R (tri x z (tri x x (tri y y (tri y z (tri y y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyxxzzzyzzxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_xyyy tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xzzxxyyyzyxx ~ x^12`: `p2_xyyxxzzzyzxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzzxxyyyzyxx (W : Word) :
    R (tri x z (tri z x (tri x y (tri y y (tri z y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyyxxzzzyzxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_xyyy tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xzzxyyyzzyxx ~ x^12`: `p2_xyyxzzzyyzxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzzxyyyzzyxx (W : Word) :
    R (tri x z (tri z x (tri y y (tri y z (tri z y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyyxzzzyyzxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_xyyy tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `xzzyyzzzxyxx ~ x^12`: `p2_xyyzzyyyxzxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzzyyzzzxyxx (W : Word) :
    R (tri x z (tri z y (tri y z (tri z z (tri x y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyyzzyyyxzxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `xzzyzzzxxyxx ~ x^12`: `p2_xyyzyyyxxzxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzzyzzzxxyxx (W : Word) :
    R (tri x z (tri z y (tri z z (tri z x (tri x y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyyzyyyxxzxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `xzzzxxxyyyxx ~ x^12`: `p2_xyyyxxxzzzxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzzzxxxyyyxx (W : Word) :
    R (tri x z (tri z z (tri x x (tri x y (tri y y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyyyxxxzzzxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xzzzyyxxyyyz ~ x^12` -/
theorem p2_xzzzyyxxyyyz (W : Word) :
    R (tri x z (tri z z (tri y y (tri x x (tri y y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (tri x x (tri y y (tri y z W))))) (tie_meet (tie_N23_z x z (tri z y y) (tri x x (tri y y (tri y z W)))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri x x (tri y y (tri y z W)))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri x x (tri y y (tri y z W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (tri x x (tri y y (tri y z W)))) (tie_refl (tri z (tri z z y) (tri x x (tri y y (tri y z W)))))) (tie_meet (tie_F_xzzz (tri x x (tri y y (tri y z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_y z z y (tri y z (tri z z W))) (tie_refl (tri z (tri z y y) (tri y z (tri z z W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z W)) (tie_meet (tie_N23_y x y (tri y z z) W) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W)) (tie_N23_y x x (tri y y z) W)))) (tie_F_xyyy (tri z z W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y z W)))))) (tie_meet (tie_N23_z x z (tri z y y) (tri y z (tri z z W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri y z (tri z z W))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri y z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (tri y z (tri z z W))) (tie_refl (tri z (tri z z y) (tri y z (tri z z W))))) (tie_meet (tie_F_xzzz (tri y z (tri z z W))) (tie_meet (tie_cong (tie_refl x)
    (tie_refl z) (tie_N23_y z z z (tri z z W))) (tie_meet (tie_N23_z x z (tri z y z) (tri z z W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z z W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z z W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z z (tri z z W)) (tie_refl (tri z (tri z z z) (tri z z W)))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xzzzyyxyyyzz ~ x^12` -/
theorem p2_xzzzyyxyyyzz (W : Word) :
    R (tri x z (tri z z (tri y y (tri x y (tri y y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (tri x y (tri y y (tri z z W))))) (tie_meet (tie_N23_z x z (tri z y y) (tri x y (tri y y (tri z z W)))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri x y (tri y y (tri z z W)))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri x y (tri y y (tri z z W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (tri x y (tri y y (tri z z W)))) (tie_refl (tri z (tri z z y) (tri x y (tri y y (tri z z W)))))) (tie_meet (tie_F_xzzz (tri x y (tri y y (tri z z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_y z z y (tri y z (tri z z W))) (tie_refl (tri z (tri z y y) (tri y z (tri z z W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_F_xyyy (tri z z W)) (tie_refl (tri x y (tri y y (tri z z W)))))))) (tie_meet (tie_N23_z x z (tri z y y) (tri y z (tri z z W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri y z (tri z z W))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri y z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (tri y z (tri z z W))) (tie_refl (tri z (tri z z y) (tri y z (tri z z W))))) (tie_meet (tie_F_xzzz (tri y z (tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z z W))) (tie_meet (tie_N23_z x z (tri z y z) (tri z z W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z z W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z z W)))) (tie_cong
    (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z z (tri z z W)) (tie_refl (tri z (tri z z z) (tri z z W)))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xzzzyyyyzzzx ~ x^12` -/
theorem p2_xzzzyyyyzzzx (W : Word) :
    R (tri x z (tri z z (tri y y (tri y y (tri z z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri y y (tri z z (tri z x W)))))) (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri y y (tri z z (tri z x W)))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri y y (tri z z (tri z x W))))) (tie_N23_z x x (tri z z y) (tri y y (tri z z (tri z x W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y y (tri z z (tri z x W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y y (tri z z (tri z x W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri z z (tri z x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri z z (tri z x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri z z (tri z x W))))) (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri z z (tri z x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri z z (tri z x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z y (tri z z x) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z (tri z x x) W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xzzzyyyzzzxx ~ x^12`: `p2_xyyyzzzyyyxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzzzyyyzzzxx (W : Word) :
    R (tri x z (tri z z (tri y y (tri y z (tri z z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyyyzzzyyyxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xzzzyyzxxxyy ~ x^12`: `p2_xyyyzzyxxxzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzzzyyzxxxyy (W : Word) :
    R (tri x z (tri z z (tri y y (tri z x (tri x x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyyyzzyxxxzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xzzzyyzzxxxy ~ x^12`: `p2_xyyyzzyyxxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzzzyyzzxxxy (W : Word) :
    R (tri x z (tri z z (tri y y (tri z z (tri x x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyyyzzyyxxxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `xzzzyzzxxxyx ~ x^12`: `p2_xyyyzyyxxxzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzzzyzzxxxyx (W : Word) :
    R (tri x z (tri z z (tri y z (tri z x (tri x x (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyyyzyyxxxzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `xzzzzxxxyyxx ~ x^12`: `p2_xyyyyxxxzzxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_xzzzzxxxyyxx (W : Word) :
    R (tri x z (tri z z (tri z x (tri x x (tri y y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_xyyyyxxxzzxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yxxxxyyyzzyy ~ x^12` -/
theorem p2_yxxxxyyyzzyy (W : Word) :
    R (tri y x (tri x x (tri x y (tri y y (tri z z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri y y W)))))) (tie_push tie_refl tie_cong
  (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y z) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back
  tie_refl tie_meet (tie_N23_x z x (tri x y y) W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z z (tri z x (tri x x W))))))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z x (tri x x W)))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z z (tri z x (tri x x W)))))) (tie_N23_x y y (tri x x z) (tri z z (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back
  tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x z) (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W))))))
    (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yxxxyyyzzzyy ~ x^12` -/
theorem p2_yxxxyyyzzzyy (W : Word) :
    R (tri y x (tri x x (tri y y (tri y z (tri z z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yxxx (tri y y (tri y z (tri z z (tri y y W))))) (tie_refl (tri y x (tri x x (tri y y (tri y z (tri z z (tri y y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y y W))) (tie_meet (tie_N23_y x y (tri y z z) (tri y y W)) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y y W)) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y y W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_F_xyyy (tri y y W)) (tie_refl (tri x y (tri y y (tri y y W))))) (tie_meet (tie_N23_y y y z (tri y y W)) (tie_refl (tri y (tri y y z) (tri y y W)))))) (tie_meet (tie_N23_x x x y (tri y y (tri y y W))) (tie_refl (tri x (tri x x y) (tri y y (tri y y W))))))))) (tie_F_xyyy (tri z z (tri y y W))))) (tie_meet (tie_meet (tie_N23_x x x (tri x y y) (tri y y (tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y y (tri y y W)))) (tie_N23_x x z (tri x x y) (tri y y (tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x x y (tri y y (tri y y W))) (tie_refl (tri x (tri x y y) (tri y y (tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yxxxzxxyyyzy ~ x^12` -/
theorem p2_yxxxzxxyyyzy (W : Word) :
    R (tri y x (tri x x (tri z x (tri x y (tri y y (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z y) W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy y)) (tie_refl W)))))) (tie_push tie_refl tie_cong
  (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl W))))))
  (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z z (tri z x (tri x x W))))))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z x (tri x x W)))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z z (tri z x (tri x x W)))))) (tie_N23_x y y (tri x x z) (tri z z (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x z) (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri
  z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W))))))
    (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yxxxzzxxyyyz ~ x^12` -/
theorem p2_yxxxzzxxyyyz (W : Word) :
    R (tri y x (tri x x (tri z z (tri x x (tri y y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yxxx (tri z z (tri x x (tri y y (tri y z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z x (tri x y y) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y (tri y y W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x z
  (tri x x y) (tri y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x y y) (tri y y (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y y (tri y y W))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `yxxxzzxyyyzz ~ x^12` -/
theorem p2_yxxxzzxyyyzz (W : Word) :
    R (tri y x (tri x x (tri z z (tri x y (tri y y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z z W))))) (tie_trans tie_refl tie_meet (tie_F_yxxx (tri z z (tri y y (tri y z (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri y z (tri z z W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri y z (tri z z W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri y z (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri y z (tri z z W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y z (tri z z W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y z) (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz z)) (tie_refl (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z z) (tri z z W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yxxxzzyyzzzx ~ x^12` -/
theorem p2_yxxxzzyyzzzx (W : Word) :
    R (tri y x (tri x x (tri z z (tri y y (tri z z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yxxx (tri z z (tri y y (tri z z (tri z x W))))) (tie_refl (tri y x (tri x x (tri z z (tri y y (tri z z (tri z x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (tri z z (tri z x W)))) (tie_meet (tie_N23_z x z (tri z y y) (tri z z (tri z x W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri z z (tri z x W))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri z z (tri z x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (tri z z (tri z x W))) (tie_refl (tri z (tri z z y) (tri z z (tri z x W))))) (tie_meet (tie_F_xzzz (tri z z (tri z x W))) (tie_meet (tie_N23_z x z z (tri z z (tri z x W))) (tie_meet (tie_N12_z x z z (tri z z (tri z x W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x W) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z x W))))))) (tie_N23_x x x x (tri x x (tri x x W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `yxxxzzyzzzxx ~ x^12` -/
theorem p2_yxxxzzyzzzxx (W : Word) :
    R (tri y x (tri x x (tri z z (tri y z (tri z z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yxxx (tri z z (tri y z (tri z z (tri x x W))))) (tie_refl (tri y x (tri x x (tri z z (tri y z (tri z z (tri x x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z z (tri x x W)))) (tie_meet (tie_N23_z x z (tri z y z) (tri z z (tri x x W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z z (tri x x W))) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z z (tri x x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z z (tri z z (tri x x W))) (tie_refl (tri z (tri z z z) (tri z z (tri x x W))))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yxxxzzzxxxyy ~ x^12` -/
theorem p2_yxxxzzzxxxyy (W : Word) :
    R (tri y x (tri x x (tri z z (tri z x (tri x x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z x (tri x x (tri y y W))))) (tie_refl (tri y x (tri x x (tri z z (tri z x (tri x x (tri y y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x z x (tri x y y) W) (tie_meet (tie_meet (tie_N23_x z z (tri x x y) W) (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl W))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y W) (tie_refl (tri x (tri x x y) W))) (tie_meet (tie_F_zxxx W) (tie_refl (tri z x (tri x x W)))))))) (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y W))))) (tie_meet (tie_N23_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N12_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N12_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl (tri x x W)))
    (tie_N12_z (tri (tri x z z) z z) z x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yxxxzzzzxxxy ~ x^12` -/
theorem p2_yxxxzzzzxxxy (W : Word) :
    R (tri y x (tri x x (tri z z (tri z z (tri x x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri x x (tri x y W))))) (tie_refl (tri y x (tri x x (tri z z (tri z z (tri x x (tri x y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_F_zxxx W)))) (tie_meet (tie_N23_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N12_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N12_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl (tri x x W))) (tie_N12_z (tri (tri x z z) z z) z x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z in
/-- `yxxyyzzzxzyy ~ x^12` -/
theorem p2_yxxyyzzzxzyy (W : Word) :
    R (tri y x (tri x y (tri y z (tri z z (tri x z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z z (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x z) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz z)) (tie_refl (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y (tri z z z) (tri y y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z z (tri y y W))))) (tie_push tie_refl tie_cong (tie_F_xyyy (tri z z (tri z z (tri y y W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z z (tri z z (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y x (tri y y z) (tri z z (tri z z (tri y y W))))) (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z z (tri z z (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri z z (tri z z (tri y y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong
    (tie_N23_z y y z (tri z z (tri z z (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y W)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z (tri z y y) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z x (tri z z y) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri z z (tri z y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x z (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x z (tri z z W))))) (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) (tri x z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x z (tri z z W))))) (tie_back tie_refl tie_meet (tie_F_xyyy (tri z z (tri x x (tri x z (tri z z W)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri x x (tri x z (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri x x (tri x z (tri z z W))))) (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri x x (tri x z (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri x x (tri x z (tri z z W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y y y z (tri x x (tri x z (tri z z W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x z (tri z z W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z y) W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl W))))) (tie_trans tie_refl tie_meet
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x z (tri z y y) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri z y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri z y (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri z y (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y z) (tri z y (tri y y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z y (tri y y W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z y) (tri y y W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy y)) (tie_refl (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y y) (tri y y W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_y in
/-- `yxxyzzzxxzyy ~ x^12` -/
theorem p2_yxxyzzzxxzyy (W : Word) :
    R (tri y x (tri x y (tri z z (tri z x (tri x z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z x (tri x x (tri y y W))))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_N23_z x z (tri z x x) (tri x z (tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl (tri x z (tri y y W)))) (tie_N23_z x y (tri z z x) (tri x z (tri y y W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_F_yxxx (tri y y W))) (tie_meet (tie_N23_y z z x (tri x x (tri y y W))) (tie_refl (tri z (tri z y x) (tri x x (tri y y W)))))) (tie_meet (tie_N23_x z z x (tri x z (tri y y W))) (tie_refl (tri z (tri z x x) (tri x z (tri y y W))))))) (tie_meet (tie_N23_z x z (tri z y x) (tri x x (tri y y W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z x) (tri x x (tri y y W))) (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl (tri x x (tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z z z x (tri x x (tri y y W)))))))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z z z x (tri x z (tri y y W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x z x (tri x y y) W) (tie_meet (tie_meet (tie_N23_x z z (tri x x y) W) (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl W))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y W) (tie_refl (tri x (tri x x y) W))) (tie_meet (tie_F_zxxx W) (tie_refl (tri z x (tri x x W)))))))) (tie_cong
    (tie_refl z) (tie_refl x) (tie_N23_y x x y W))))) (tie_meet (tie_N23_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N12_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N12_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl (tri x x W))) (tie_N12_z (tri (tri x z z) z z) z x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yxxzxxxyyzyy ~ x^12` -/
theorem p2_yxxzxxxyyzyy (W : Word) :
    R (tri y x (tri x z (tri x x (tri x y (tri y z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y z (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x z (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y z) (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z)
  (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x z) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y) W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_back
  tie_refl tie_meet (tie_N23_z x z (tri z y z) (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz z)) (tie_refl (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z z) (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z z (tri z x (tri x x W))))))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z x (tri x x W)))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z z (tri z x (tri x x W)))))) (tie_N23_x y y (tri x x z) (tri z z (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x z) (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z x (tri x x W)))))) (tie_push
  tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W))))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yxxzzxxxyzyy ~ x^12` -/
theorem p2_yxxzzxxxyzyy (W : Word) :
    R (tri y x (tri x z (tri z x (tri x x (tri y z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x z (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y z) (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x z) (tri y
  y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y) W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y z) (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz z))
  (tie_refl (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z z) (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z z (tri z x (tri x x W))))))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z x (tri x x W)))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z z (tri z x (tri x x W)))))) (tie_N23_x y y (tri x x z) (tri z z (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z z (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x z) (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W))))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z in
/-- `yxyyyzzxzzzy ~ x^12` -/
theorem p2_yxyyyzzxzzzy (W : Word) :
    R (tri y x (tri y y (tri y z (tri z x (tri z z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z x (tri z z (tri z y W)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y x (tri y y z) (tri z x (tri z z (tri z y W))))) (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z x (tri z z (tri z y W))))))) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri z x (tri z z (tri z y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z y y z (tri z x (tri z z (tri z y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z x (tri z z y) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_xzzz y) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z (tri z y y) W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x (tri y y W)))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z in
/-- `yxyyzzzxzzyy ~ x^12` -/
theorem p2_yxyyzzzxzzyy (W : Word) :
    R (tri y x (tri y y (tri z z (tri z x (tri z z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri z z (tri y y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z z (tri z z (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y x (tri y y z) (tri z z (tri z z (tri y y W))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z z (tri z z (tri y y W))))) (tie_N23_y y y (tri y z z) (tri z z (tri z z (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z y y z (tri z z (tri z z (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z (tri z y y) W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z x (tri z z y) W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri z z (tri z y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x z (tri z z W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) (tri x z (tri z z W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x z (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri z z (tri x x (tri x z (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_z y y z (tri x x (tri x z (tri z z W)))))) (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri x x (tri x z (tri z z W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri x x (tri x z (tri z z W))))) (tie_N23_y x x (tri y y z) (tri x x (tri x z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y y y z (tri x x (tri x z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x (tri x z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x z (tri z y y) W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_N23_y z z y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri z y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri z y (tri y y W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri z y (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y z) (tri z y (tri y y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z y (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z y (tri y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z y) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy y)) (tie_refl (tri y y W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y y) (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y y W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyxxxyyyzzzy ~ x^12` -/
theorem p2_yyxxxyyyzzzy (W : Word) :
    R (tri y y (tri x x (tri x y (tri y y (tri z z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x y (tri y y (tri z z (tri z y W))))) (tie_meet (tie_meet (tie_F_yxxx (tri z y (tri y y (tri z z (tri z y W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x y (tri y y (tri z z (tri z y W))))) (tie_meet (tie_N23_x y x (tri x z y) (tri y y (tri z z (tri z y W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx y) (tie_refl (tri y y (tri z z (tri z y W))))) (tie_N23_x y y (tri x x y) (tri y y (tri z z (tri z y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_y z y (tri y z z) (tri z y W)) (tie_meet (tie_meet (tie_N23_y z x (tri y y z) (tri z y W)) (tie_cong (tie_refl z) (tie_F_xyyy z) (tie_refl (tri z y W)))) (tie_meet (tie_meet (tie_F_zxxx (tri y y (tri y y W))) (tie_cong (tie_refl z) (tie_refl x) (tie_meet (tie_meet (tie_F_xyyy (tri z y W)) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y y W)) (tie_meet (tie_N23_y x y (tri y z y) W) (tie_meet (tie_meet (tie_N23_y x x (tri y y y) W) (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y y W)))))) (tie_meet (tie_N23_y y y z (tri z y W)) (tie_refl (tri y (tri y y z) (tri z y W))))))) (tie_meet (tie_N23_x x x y (tri y y (tri y y W))) (tie_refl (tri x (tri x x y) (tri y y (tri y y W)))))))) (tie_cong (tie_refl z) (tie_refl y) (tie_N23_z y y z (tri z y W))))) (tie_meet (tie_meet
    (tie_N23_x x x (tri x y y) (tri y y (tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y y (tri y y W)))) (tie_N23_x x z (tri x x y) (tri y y (tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x x y (tri y y (tri y y W))) (tie_refl (tri x (tri x y y) (tri y y (tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyxxxzxxyyyz ~ x^12` -/
theorem p2_yyxxxzxxyyyz (W : Word) :
    R (tri y y (tri x x (tri x z (tri x x (tri y y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri x x (tri y y (tri y z W)))))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x z) (tri x x (tri y y (tri y z W)))))) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri x x (tri y y (tri y z W)))))) (tie_N23_x y x (tri x z z) (tri x x (tri y y (tri y z W))))) (tie_push tie_refl tie_cong (tie_N23_z x x z (tri x x (tri y y (tri y z W)))))) (tie_F_yxxx (tri z z (tri x x (tri y y (tri y z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
  (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z x (tri x y y) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y (tri y y W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x y) (tri y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x y y) (tri y y (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y y (tri y y W))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyxxxzxyyyzz ~ x^12` -/
theorem p2_yyxxxzxyyyzz (W : Word) :
    R (tri y y (tri x x (tri x z (tri x y (tri y y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri x y (tri y y (tri z z W)))))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x z) (tri x y (tri y y (tri z z W)))))) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri x y (tri y y (tri z z W)))))) (tie_N23_x y x (tri x z z) (tri x y (tri y y (tri z z W))))) (tie_push tie_refl tie_cong (tie_N23_z x x z (tri x y (tri y y (tri z z W)))))) (tie_F_yxxx (tri z z (tri x y (tri y y (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) W)))))) (tie_push tie_refl tie_cong (tie_push
  tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y z) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z x (tri x y y) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y (tri y y W))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x y) (tri y y (tri y y W))))))
  (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x y y) (tri y y (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y y (tri y y W))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yyxxxzyyzzzx ~ x^12` -/
theorem p2_yyxxxzyyzzzx (W : Word) :
    R (tri y y (tri x x (tri x z (tri y y (tri z z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z (tri y y (tri z z (tri z x W))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri y y (tri z z (tri z x W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri y y (tri z z (tri z x W))))) (tie_meet (tie_N23_x y x (tri x z z) (tri y y (tri z z (tri z x W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri y y (tri z z (tri z x W))))) (tie_N23_x y y (tri x x z) (tri y y (tri z z (tri z x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (tri z z (tri z x W)))) (tie_meet (tie_N23_z x z (tri z y y) (tri z z (tri z x W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri z z (tri z x W))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri z z (tri z x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (tri z z (tri z x W))) (tie_refl (tri z (tri z z y) (tri z z (tri z x W))))) (tie_meet (tie_F_xzzz (tri z z (tri z x W))) (tie_meet (tie_N23_z x z z (tri z z (tri z x W))) (tie_meet (tie_N12_z x z z (tri z z (tri z x W))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N12_z (tri x z z) z z (tri z x W)) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x W) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri x x x) x x (tri x x W)) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x W) (tie_meet
    (tie_N12_x (tri (tri x x x) x x) x x W) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl W)) (tie_N12_z (tri (tri x z z) z z) z x W))))))) (tie_N23_x x x x (tri x x (tri x x W)))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `yyxxxzyzzzxx ~ x^12` -/
theorem p2_yyxxxzyzzzxx (W : Word) :
    R (tri y y (tri x x (tri x z (tri y z (tri z z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z (tri y z (tri z z (tri x x W))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri y z (tri z z (tri x x W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri y z (tri z z (tri x x W))))) (tie_meet (tie_N23_x y x (tri x z z) (tri y z (tri z z (tri x x W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri y z (tri z z (tri x x W))))) (tie_N23_x y y (tri x x z) (tri y z (tri z z (tri x x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z z (tri x x W)))) (tie_meet (tie_N23_z x z (tri z y z) (tri z z (tri x x W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z z (tri x x W))) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z z (tri x x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z z (tri z z (tri x x W))) (tie_refl (tri z (tri z z z) (tri z z (tri x x W))))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x W)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yyxxxzzxxxyy ~ x^12` -/
theorem p2_yyxxxzzxxxyy (W : Word) :
    R (tri y y (tri x x (tri x z (tri z x (tri x x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z (tri z x (tri x x (tri y y W))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z x (tri x x (tri y y W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z x (tri x x (tri y y W))))) (tie_meet (tie_N23_x y x (tri x z z) (tri z x (tri x x (tri y y W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z x (tri x x (tri y y W))))) (tie_N23_x y y (tri x x z) (tri z x (tri x x (tri y y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x z x (tri x y y) W) (tie_meet (tie_meet (tie_N23_x z z (tri x x y) W) (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl W))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y W) (tie_refl (tri x (tri x x y) W))) (tie_meet (tie_F_zxxx W) (tie_refl (tri z x (tri x x W)))))))) (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y W))))) (tie_meet (tie_N23_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N12_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N12_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W)))
    (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl (tri x x W))) (tie_N12_z (tri (tri x z z) z z) z x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yyxxxzzzxxxy ~ x^12` -/
theorem p2_yyxxxzzzxxxy (W : Word) :
    R (tri y y (tri x x (tri x z (tri z z (tri x x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z (tri z z (tri x x (tri x y W))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri x x (tri x y W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z (tri x x (tri x y W))))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri x x (tri x y W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri x x (tri x y W))))) (tie_N23_x y y (tri x x z) (tri z z (tri x x (tri x y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_F_zxxx W)))) (tie_meet (tie_N23_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N12_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N12_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl (tri x x W)))
    (tie_N12_z (tri (tri x z z) z z) z x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W)))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyxxyyyzzzzy ~ x^12` -/
theorem p2_yyxxyyyzzzzy (W : Word) :
    R (tri y y (tri x x (tri y y (tri y z (tri z z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x y (tri y y (tri z z (tri z y W)))) (tie_refl (tri x (tri x x y) (tri y y (tri z z (tri z y W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_F_xyyy (tri z z (tri z y W)))))) (tie_meet (tie_meet (tie_F_yxxx (tri z y (tri y y (tri z z (tri z y W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x y (tri y y (tri z z (tri z y W))))) (tie_meet (tie_N23_x y x (tri x z y) (tri y y (tri z z (tri z y W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx y) (tie_refl (tri y y (tri z z (tri z y W))))) (tie_N23_x y y (tri x x y) (tri y y (tri z z (tri z y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_y z y (tri y z z) (tri z y W)) (tie_meet (tie_meet (tie_N23_y z x (tri y y z) (tri z y W)) (tie_cong (tie_refl z) (tie_F_xyyy z) (tie_refl (tri z y W)))) (tie_meet (tie_meet (tie_F_zxxx (tri y y (tri y y W))) (tie_cong (tie_refl z) (tie_refl x) (tie_meet (tie_meet (tie_F_xyyy (tri z y W)) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y y W)) (tie_meet (tie_N23_y x y (tri y z y) W) (tie_meet (tie_meet (tie_N23_y x x (tri y y y) W) (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl W))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y y W)))))) (tie_meet (tie_N23_y y y z (tri z y W)) (tie_refl (tri y (tri y y z) (tri z y W))))))) (tie_meet (tie_N23_x x x y (tri y y (tri y y W)))
    (tie_refl (tri x (tri x x y) (tri y y (tri y y W)))))))) (tie_cong (tie_refl z) (tie_refl y) (tie_N23_z y y z (tri z y W))))) (tie_meet (tie_meet (tie_N23_x x x (tri x y y) (tri y y (tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y y (tri y y W)))) (tie_N23_x x z (tri x x y) (tri y y (tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x x y (tri y y (tri y y W))) (tie_refl (tri x (tri x y y) (tri y y (tri y y W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyxxzxxxyyzy ~ x^12` -/
theorem p2_yyxxzxxxyyzy (W : Word) :
    R (tri y y (tri x x (tri z x (tri x x (tri y y (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y y (tri z y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy y)) (tie_refl W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y y) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y W))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z in
/-- `yyxyyzzzxzzy ~ x^12` -/
theorem p2_yyxyyzzzxzzy (W : Word) :
    R (tri y y (tri x y (tri y z (tri z z (tri x z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x z (tri z y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x z (tri z y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x y (tri z z x) (tri x z (tri z y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl (tri x z (tri z y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z x z (tri z x x) (tri x z (tri z y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x z (tri z y W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z y) W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x y) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y (tri z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri z x (tri x x W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri z x (tri x x W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri z x (tri x x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z in
/-- `yyxyzzzxxzzy ~ x^12` -/
theorem p2_yyxyzzzxxzzy (W : Word) :
    R (tri y y (tri x y (tri z z (tri z x (tri x z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x z (tri z y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x y (tri z z x) (tri x z (tri z y W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl (tri x z (tri z y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z x z (tri z x x) (tri x z (tri z y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x z (tri z y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x y) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W)))))) (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y (tri z x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri z x (tri x x W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri z x (tri x x W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri z x (tri x x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyxzxxxyyzzy ~ x^12` -/
theorem p2_yyxzxxxyyzzy (W : Word) :
    R (tri y y (tri x z (tri x x (tri x y (tri y z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y z (tri z y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x y) (tri y z (tri z y W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y z (tri z y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x x x (tri x y y) (tri y z (tri z y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y z (tri z y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z y) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy y)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y y) W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W))))) (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y W)))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyxzzxxxyzzy ~ x^12` -/
theorem p2_yyxzzxxxyzzy (W : Word) :
    R (tri y y (tri x z (tri z x (tri x x (tri y z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y z (tri z y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y z (tri z y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x y) (tri y z (tri z y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl (tri y z (tri z y W))))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x y y) (tri y z (tri z y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y z (tri z y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z y) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy y)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y y) W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W))))) (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y W)))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyyxxxxxxyyy ~ x^12`: `loop_T'T` cited at its words: the same statement -/
theorem p2_yyyxxxxxxyyy (W : Word) :
    R (tri y y (tri y x (tri x x (tri x x (tri x y (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  loop_T'T tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `yyyxxxyyyzzz ~ x^12` -/
theorem p2_yyyxxxyyyzzz (W : Word) :
    R (tri y y (tri y x (tri x x (tri y y (tri y z (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri y y (tri y z (tri z z W)))) (tie_refl (tri x (tri x x z) (tri y y (tri y z (tri z z W)))))) (tie_meet (tie_F_yxxx (tri y y (tri y z (tri z z W)))) (tie_refl (tri y x (tri x x (tri y y (tri y z (tri z z W))))))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri y y (tri y z (tri z z W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri y y (tri y z (tri z z W))))) (tie_meet (tie_N23_x y x (tri x z z) (tri y y (tri y z (tri z z W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri y y (tri y z (tri z z W))))) (tie_N23_x y y (tri x x z) (tri y y (tri y z (tri z z W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (tri y z (tri z z W)))) (tie_meet (tie_N23_z x z (tri z y y) (tri y z (tri z z W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri y z (tri z z W))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri y z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (tri y z (tri z z W))) (tie_refl (tri z (tri z z y) (tri y z (tri z z W))))) (tie_meet (tie_F_xzzz (tri y z (tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z z W))) (tie_meet (tie_N23_z x z (tri z y z) (tri z z W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z z W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z z W)))) (tie_cong (tie_refl x)
    (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z z (tri z z W)) (tie_refl (tri z (tri z z z) (tri z z W)))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `yyyxxxzzzxxx ~ x^12` -/
theorem p2_yyyxxxzzzxxx (W : Word) :
    R (tri y y (tri y x (tri x x (tri z z (tri z x (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z (tri z x (tri x x W)))) (tie_refl (tri x (tri x x z) (tri z z (tri z x (tri x x W)))))) (tie_meet (tie_F_yxxx (tri z z (tri z x (tri x x W)))) (tie_refl (tri y x (tri x x (tri z z (tri z x (tri x x W))))))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z (tri z x (tri x x W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z (tri z x (tri x x W))))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z (tri z x (tri x x W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z (tri z x (tri x x W))))) (tie_N23_x y y (tri x x z) (tri z z (tri z x (tri x x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N12_z x z z (tri z z (tri z x (tri x x W)))) (tie_meet (tie_N23_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N12_z (tri x z z) z z (tri z x (tri x x W))) (tie_meet (tie_N23_z (tri (tri x z z) z z) z x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong
    (tie_SB_z_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y x) (tie_refl x) (tie_refl (tri x x W))) (tie_N12_z (tri (tri x z z) z z) z x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyyyyyxxxxxx ~ x^12` -/
theorem p2_yyyyyyxxxxxx (W : Word) :
    R (tri y y (tri y y (tri y y (tri x x (tri x x (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyyyyyyyyyyy ~ x^12`: `tie_S12_y` cited at its words: the same statement -/
theorem p2_yyyyyyyyyyyy (W : Word) :
    R (tri y y (tri y y (tri y y (tri y y (tri y y (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `yyyyyyzzzzzz ~ x^12` -/
theorem p2_yyyyyyzzzzzz (W : Word) :
    R (tri y y (tri y y (tri y y (tri z z (tri z z (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y (tri y z z) (tri z z (tri z z W))) (tie_meet (tie_meet (tie_N23_y y x (tri y y z) (tri z z (tri z z W))) (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z z (tri z z W))))) (tie_meet (tie_meet (tie_F_yxxx (tri y y (tri y z (tri z z W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_F_xyyy (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri z z W))) (tie_meet (tie_N23_y x y (tri y z z) (tri z z W)) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri z z W)) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z z W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y z (tri z z W))))))) (tie_meet (tie_N23_y y y z (tri z z (tri z z W))) (tie_refl (tri y (tri y y z) (tri z z (tri z z W)))))))) (tie_meet (tie_N23_x x x z (tri y y (tri y z (tri z z W)))) (tie_refl (tri x (tri x x z) (tri y y (tri y z (tri z z W))))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z y y z (tri z z (tri z z W)))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri y y (tri y z (tri z z W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri y y (tri y z (tri z z W))))) (tie_meet (tie_N23_x y x (tri x z z) (tri y y (tri y z (tri z z W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri y y (tri y z (tri z z W))))) (tie_N23_x y y (tri x x z) (tri y y (tri y z (tri z z W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet
    (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (tri y z (tri z z W)))) (tie_meet (tie_N23_z x z (tri z y y) (tri y z (tri z z W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri y z (tri z z W))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri y z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (tri y z (tri z z W))) (tie_refl (tri z (tri z z y) (tri y z (tri z z W))))) (tie_meet (tie_F_xzzz (tri y z (tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z z W))) (tie_meet (tie_N23_z x z (tri z y z) (tri z z W)) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z z W)) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z z W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z z (tri z z W)) (tie_refl (tri z (tri z z z) (tri z z W)))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `yyyzzzxxxzzz ~ x^12` -/
theorem p2_yyyzzzxxxzzz (W : Word) :
    R (tri y y (tri y z (tri z z (tri x x (tri x z (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_F_xyyy (tri z z (tri x x (tri x z (tri z z W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri x x (tri x z (tri z z W))))) (tie_meet (tie_N23_y x y (tri y z z) (tri x x (tri x z (tri z z W)))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri x x (tri x z (tri z z W)))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri x x (tri x z (tri z z W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri x x (tri x z (tri z z W)))) (tie_refl (tri y (tri y y z) (tri x x (tri x z (tri z z W)))))) (tie_meet (tie_F_xyyy (tri x x (tri x z (tri z z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z W))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z W))) (tie_N23_x y y (tri x x z) (tri z z W)))))) (tie_meet (tie_N23_x x x z (tri z z (tri z z W))) (tie_refl (tri x (tri x x z) (tri z z (tri z z W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x z (tri z z W))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z W)))) (tie_N23_x x y (tri x x z) (tri z z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z W)))
    (tie_refl (tri x (tri x z z) (tri z z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yyyzzzyyyxxx ~ x^12` -/
theorem p2_yyyzzzyyyxxx (W : Word) :
    R (tri y y (tri y z (tri z z (tri y y (tri y x (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_F_xyyy (tri z z (tri y y (tri y x (tri x x W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y y (tri y x (tri x x W))))) (tie_meet (tie_N23_y x y (tri y z z) (tri y y (tri y x (tri x x W)))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y y (tri y x (tri x x W)))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y y (tri y x (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri y y (tri y x (tri x x W)))) (tie_refl (tri y (tri y y z) (tri y y (tri y x (tri x x W)))))) (tie_meet (tie_F_xyyy (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N23_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N12_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N12_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x x W))) (tie_N12_y (tri (tri x y y) y y) y x (tri x x W))))))))
    (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyyzzzzzzyyy ~ x^12` -/
theorem p2_yyyzzzzzzyyy (W : Word) :
    R (tri y y (tri y z (tri z z (tri z z (tri z y (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_N23_y y y (tri y x x) (tri x x (tri x x W))) (tie_meet (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x x (tri x x W)))) (tie_N23_y y z (tri y y x) (tri x x (tri x x W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x y y x (tri x x (tri x x W))))) (tie_cong (tie_refl y) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_F_zyyy (tri x x (tri x x W))) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x y y x (tri x x W))) (tie_meet (tie_N23_y z y (tri y x x) (tri x x W)) (tie_meet (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x x W))) (tie_N23_y z z (tri y y x) (tri x x W)))))) (tie_meet (tie_N23_y y y x (tri x x (tri x x W))) (tie_refl (tri y (tri y y x) (tri x x (tri x x W)))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_F_zyyy (tri x x W)) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x y y x W)) (tie_meet (tie_N23_y z y (tri y x x) W) (tie_meet (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl W)) (tie_N23_y z z (tri y y x) W))))) (tie_meet (tie_N23_y y y x (tri x x W)) (tie_refl (tri y (tri y y x) (tri x x W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y x W) (tie_refl (tri y (tri y y x) W))) (tie_meet (tie_F_zyyy W) (tie_refl (tri z y (tri y y W)))))))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzxxzzzyxxy ~ x^12` -/
theorem p2_yyzxxzzzyxxy (W : Word) :
    R (tri y y (tri z x (tri x z (tri z z (tri y x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz (tri y x (tri x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y (tri y x (tri x y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z x (tri z z y) (tri y x (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_xzzz y) (tie_refl (tri y x (tri x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z z z (tri z y y) (tri y x (tri x y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y (tri y x (tri x y W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x y W)))) (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x y W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x x (tri x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x x (tri x y W))))) (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x y W))))) (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x y) W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x x (tri x x y)) W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z y) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y (tri y y y)) W)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y y) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W))))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzxzzzyyxxy ~ x^12` -/
theorem p2_yyzxzzzyyxxy (W : Word) :
    R (tri y y (tri z x (tri z z (tri z y (tri y x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y (tri y x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z x (tri z z y) (tri y x (tri x y W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_xzzz y) (tie_refl (tri y x (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z z z (tri z y y) (tri y x (tri x y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y (tri y x (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x y W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x y W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x x (tri x y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x x (tri x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x x (tri x y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x (tri x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x y) W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x x (tri x x y)) W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z y) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y (tri y y y)) W)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y y) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W))))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzyxxxzzxxy ~ x^12` -/
theorem p2_yyzyxxxzzxxy (W : Word) :
    R (tri y y (tri z y (tri x x (tri x z (tri z x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x x (tri x x W)) (tie_refl (tri x (tri x z x) (tri x x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_F_zxxx W)))) (tie_meet (tie_N23_x y x (tri x z x) (tri x x W)) (tie_meet (tie_meet (tie_N23_x y y (tri x x x) (tri x x W)) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl (tri x x W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x (tri x x W))))))) (tie_meet (tie_F_zyyy (tri x x (tri x x (tri x y W)))) (tie_cong (tie_refl z) (tie_refl y) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x (tri x y W))) (tie_meet (tie_N23_x y x (tri x z x) (tri x y W)) (tie_meet (tie_meet (tie_N23_x y y (tri x x x) (tri x y W)) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl (tri x y W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x (tri x y W)))))) (tie_F_yxxx (tri z x (tri x y W)))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzyyxxxzxxy ~ x^12` -/
theorem p2_yyzyyxxxzxxy (W : Word) :
    R (tri y y (tri z y (tri y x (tri x x (tri z x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x x (tri x x W)) (tie_refl (tri x (tri x z x) (tri x x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_F_zxxx W)))) (tie_meet (tie_N23_x y x (tri x z x) (tri x x W)) (tie_meet (tie_meet (tie_N23_x y y (tri x x x) (tri x x W)) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl (tri x x W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x (tri x x W))))))) (tie_meet (tie_F_zyyy (tri x x (tri x x (tri x y W)))) (tie_cong (tie_refl z) (tie_refl y) (tie_meet (tie_meet (tie_N23_x y x (tri x z x) (tri x y W)) (tie_meet (tie_meet (tie_N23_x y y (tri x x x) (tri x y W)) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl (tri x y W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x (tri x y W))))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x (tri x y W)))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzzxzzzyyxy ~ x^12` -/
theorem p2_yyzzxzzzyyxy (W : Word) :
    R (tri y y (tri z z (tri x z (tri z z (tri y y (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x y W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x x (tri x y W))))) (tie_push tie_refl tie_cong
    (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x x (tri x y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x x (tri x y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x y W))))) (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x x (tri x x y)) W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z y) (tie_refl W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y (tri y y y)) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y y) W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W)))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzzyyyxxxxy ~ x^12` -/
theorem p2_yyzzyyyxxxxy (W : Word) :
    R (tri y y (tri z z (tri y y (tri y x (tri x x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_y z z (tri y y x) (tri x x (tri x y W))) (tie_meet (tie_meet (tie_N23_y z y (tri y x x) (tri z x (tri x x W))) (tie_cong (tie_refl z) (tie_meet (tie_F_zyyy x) (tie_refl (tri z y (tri y y x)))) (tie_F_zxxx W))) (tie_meet (tie_meet (tie_F_zyyy (tri x (tri x z x) (tri x x W))) (tie_cong (tie_refl z) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_z x x x (tri x x W)) (tie_refl (tri x (tri x z x) (tri x x W))))) (tie_meet (tie_N23_x y y x (tri z x (tri x x W))) (tie_refl (tri y (tri y x x) (tri z x (tri x x W)))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_x y x (tri x z x) (tri x x W)) (tie_meet (tie_meet (tie_N23_x y y (tri x x x) (tri x x W)) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl (tri x x W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x (tri x x W))))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_y y y x (tri x x (tri x y W)))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzzzxxxzzzy ~ x^12` -/
theorem p2_yyzzzxxxzzzy (W : Word) :
    R (tri y y (tri z z (tri z x (tri x x (tri z z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z y) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x z (tri z y y) W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z x (tri z z y) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_xzzz y)
    (tie_refl (tri y y W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z (tri z y y) (tri y y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy y) (tie_refl W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x y) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x y W))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x y W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x x (tri x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x x (tri x y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x y) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x x (tri x x y)) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z y) (tie_refl W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y (tri y y y)) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y y) W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W)))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzzzxxzzzyy ~ x^12` -/
theorem p2_yyzzzxxzzzyy (W : Word) :
    R (tri y y (tri z z (tri z x (tri x z (tri z z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z x (tri z z y) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_xzzz y) (tie_refl (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z (tri z y y) (tri y y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y y) W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z)
    (tie_F_zyyy y) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x y) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x y W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x x (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x x (tri x y W))))) (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x x (tri x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x y W))))) (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x (tri x y W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x y) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x x (tri x x y)) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z y) (tie_refl W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y (tri y y y)) W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y y) W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W)))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `yyzzzxyxxxzz ~ x^12` -/
theorem p2_yyzzzxyxxxzz (W : Word) :
    R (tri y y (tri z z (tri z x (tri y x (tri x x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_F_yzzz (tri y x (tri x x (tri z z W))))) (tie_meet (tie_F_xyyy (tri z z (tri y x (tri x x (tri z z W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y x (tri x x (tri z z W))))) (tie_meet (tie_N23_y x y (tri y z z) (tri y x (tri x x (tri z z W)))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y x (tri x x (tri z z W)))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y x (tri x x (tri z z W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri y x (tri x x (tri z z W)))) (tie_refl (tri y (tri y y z) (tri y x (tri x x (tri z z W)))))) (tie_meet (tie_F_xyyy (tri y x (tri x x (tri z z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z W))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z W))) (tie_N23_x y y (tri x x z) (tri z z W)))))) (tie_meet (tie_N23_x x x z (tri z z (tri z z W))) (tie_refl (tri x (tri x x z) (tri z z (tri z z W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z W)) (tie_refl (tri x (tri x x z) (tri z z W)))) (tie_meet (tie_F_yxxx (tri z z W)) (tie_refl (tri y x (tri x x (tri z z W))))))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl x)
    (tie_F_yxxx z) (tie_refl (tri z z (tri z z W)))) (tie_N23_x x y (tri x x z) (tri z z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z W))) (tie_refl (tri x (tri x z z) (tri z z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yyzzzxyyxxxz ~ x^12` -/
theorem p2_yyzzzxyyxxxz (W : Word) :
    R (tri y y (tri z z (tri z x (tri y y (tri x x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_F_yzzz (tri y y (tri x x (tri x z W))))) (tie_meet (tie_F_xyyy (tri z z (tri y y (tri x x (tri x z W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri y y (tri x x (tri x z W))))) (tie_meet (tie_N23_y x y (tri y z z) (tri y y (tri x x (tri x z W)))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri y y (tri x x (tri x z W)))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri y y (tri x x (tri x z W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri y y (tri x x (tri x z W)))) (tie_refl (tri y (tri y y z) (tri y y (tri x x (tri x z W)))))) (tie_meet (tie_F_xyyy (tri y y (tri x x (tri x z W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_F_yxxx W)))) (tie_meet (tie_N23_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N12_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N12_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong
    (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x x W))) (tie_N12_y (tri (tri x y y) y y) y x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yyzzzxzyyyxx ~ x^12` -/
theorem p2_yyzzzxzyyyxx (W : Word) :
    R (tri y y (tri z z (tri z x (tri z y (tri y y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_F_yzzz (tri z y (tri y y (tri x x W))))) (tie_meet (tie_F_xyyy (tri z z (tri z y (tri y y (tri x x W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y z (tri z y (tri y y (tri x x W))))) (tie_meet (tie_N23_y x y (tri y z z) (tri z y (tri y y (tri x x W)))) (tie_meet (tie_meet (tie_N23_y x x (tri y y z) (tri z y (tri y y (tri x x W)))) (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl (tri z y (tri y y (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_y y y z (tri z y (tri y y (tri x x W)))) (tie_refl (tri y (tri y y z) (tri z y (tri y y (tri x x W)))))) (tie_meet (tie_F_xyyy (tri z y (tri y y (tri x x W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y y (tri y y (tri x x W)))) (tie_meet (tie_N23_y x y (tri y z y) (tri y y (tri x x W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl (tri y y (tri x x W)))) (tie_meet (tie_N23_y x (tri x y (tri y y y)) y (tri x x W)) (tie_meet (tie_meet (tie_N23_x x (tri x x x) x (tri x x (tri x x W))) (tie_meet (tie_N23_x x (tri (tri x x x) x x) x (tri x x W)) (tie_cong (tie_refl x) (tie_meet (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_cong (tie_meet (tie_meet (tie_N12_y x y y y) (tie_refl (tri (tri x y y) y y))) (tie_N23_y x y y y)) (tie_refl y) (tie_refl y))) (tie_refl (tri x x W)))))
    (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzzzxzzyyyx ~ x^12` -/
theorem p2_yyzzzxzzyyyx (W : Word) :
    R (tri y y (tri z z (tri z x (tri z z (tri y y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z x (tri y y x) (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z)
    (tie_F_xyyy x) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y z x) (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri z x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri z x (tri x x W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri z x (tri x x W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri z x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x y) W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x x (tri x x y)) W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z y) (tie_refl W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y (tri y y y)) W)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y (tri y y y) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y W))))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yyzzzyyyxxxy ~ x^12` -/
theorem p2_yyzzzyyyxxxy (W : Word) :
    R (tri y y (tri z z (tri z y (tri y y (tri x x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_zyyy (tri x x (tri z x (tri x x W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x y y x (tri z x (tri x x W)))) (tie_meet (tie_N23_y z y (tri y x x) (tri z x (tri x x W))) (tie_meet (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri z x (tri x x W)))) (tie_N23_y z z (tri y y x) (tri z x (tri x x W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x x (tri x x W))) (tie_meet (tie_N23_x y x (tri x z x) (tri x x W)) (tie_meet (tie_meet (tie_N23_x y y (tri x x x) (tri x x W)) (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl (tri x x W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x x (tri x x W)))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_y y y x (tri z x (tri x x W))) (tie_refl (tri y (tri y y x) (tri z x (tri x x W))))) (tie_meet (tie_F_zyyy (tri z x (tri x x W))) (tie_cong (tie_refl z) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_F_zxxx W)))))))) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yzyyxxxzxxyy ~ x^12` -/
theorem p2_yzyyxxxzxxyy (W : Word) :
    R (tri y z (tri y y (tri x x (tri x z (tri x x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x (tri y y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x x (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) (tri x x (tri x x (tri y y W))))) (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x x (tri x x (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) (tri x x (tri x x (tri y y W)))) (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x x (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x y y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x z (tri x x y) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yzyyyxxzxxxy ~ x^12` -/
theorem p2_yzyyyxxzxxxy (W : Word) :
    R (tri y z (tri y y (tri y x (tri x z (tri x x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x z (tri x x (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) (tri x z (tri x x (tri x y W))))) (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x z (tri x x (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) (tri x z (tri x x (tri x y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x z (tri x x (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x y) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_zxxx y) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x y y) W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y W)))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z in
/-- `yzzxxzzzyxyy ~ x^12` -/
theorem p2_yzzxxzzzyxyy (W : Word) :
    R (tri y z (tri z x (tri x z (tri z z (tri y x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x y y) (tri y y (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y (tri y y W))))) (tie_push tie_refl tie_cong (tie_N23_x x z (tri x x y) (tri y y (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y y W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x z x (tri x y y) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) (tri y y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri x x (tri y y W)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x x) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_refl (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y (tri y z (tri z z x)) (tri y y W)))) (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_N23_z y y (tri z z x) (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri z (tri z z x) (tri y y W))))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y) (tri z (tri z z x) (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri z (tri z z x) (tri y y W)))) (tie_N23_x y z (tri x x y) (tri z (tri z z x) (tri y y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x x x y (tri z (tri z z x) (tri y y W)))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri z (tri z z x) (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z x) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x z (tri z y x) (tri y y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z x (tri y y W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z in
/-- `yzzxzzzyyxyy ~ x^12` -/
theorem p2_yzzxzzzyyxyy (W : Word) :
    R (tri y z (tri z x (tri z z (tri z y (tri y x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x y y) (tri y y (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y (tri y y W))))) (tie_push tie_refl tie_cong (tie_N23_x x z (tri x x y) (tri y y (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y y W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x z x (tri x y y) (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x y) (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri x x (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x (tri y y W)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x x) (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_refl (tri y y W))))) (tie_back tie_refl tie_meet (tie_F_yxxx (tri y (tri y z (tri z z x)) (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y (tri z z x) (tri y y W)))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri z (tri z z x) (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y) (tri z (tri z z x) (tri y y W)))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl (tri z (tri z z x) (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x y) (tri z (tri z z x) (tri y y W))) (tie_push tie_refl tie_cong (tie_N23_x x x y (tri z (tri z z x) (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri z (tri z z x) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z x) (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x z (tri z y x) (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z x (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz (tri y x (tri y y W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yzzyxxxzzxyy ~ x^12` -/
theorem p2_yzzyxxxzzxyy (W : Word) :
    R (tri y z (tri z y (tri x x (tri x z (tri z x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri y y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri y y W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x x (tri y y W)))))) (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) (tri x x (tri x x (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x x (tri x x (tri y y W))))) (tie_trans tie_refl tie_meet
    (tie_N23_y y y (tri y x x) (tri x x (tri x x (tri y y W)))) (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x x (tri y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x y y) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x z (tri x x y) W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x (tri x y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yzzyyxxxzxyy ~ x^12` -/
theorem p2_yzzyyxxxzxyy (W : Word) :
    R (tri y z (tri z y (tri y x (tri x x (tri z x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri y y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri y y W))))) (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x (tri y y W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x x (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) (tri x x (tri x x (tri y y W))))) (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x x (tri x x (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) (tri x x (tri x x (tri y y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x x (tri y y W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x (tri x y y) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x z (tri x x y) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x (tri x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `yzzzxxxxzzzy ~ x^12` -/
theorem p2_yzzzxxxxzzzy (W : Word) :
    R (tri y z (tri z z (tri x x (tri x x (tri z z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yzzz (tri x x (tri x x (tri z z (tri z y W))))) (tie_refl (tri y z (tri z z (tri x x (tri x x (tri z z (tri z y W)))))))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y (tri x x (tri z z (tri z y W)))) (tie_refl (tri x (tri x x y) (tri x x (tri z z (tri z y W)))))) (tie_meet (tie_F_zxxx (tri x x (tri z z (tri z y W)))) (tie_refl (tri z x (tri x x (tri x x (tri z z (tri z y W))))))))) (tie_meet (tie_meet (tie_F_zxxx (tri y y (tri x x (tri z z (tri z y W))))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (tri x x (tri z z (tri z y W))))) (tie_meet (tie_N23_x z x (tri x y y) (tri x x (tri z z (tri z y W)))) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri x x (tri z z (tri z y W))))) (tie_N23_x z z (tri x x y) (tri x x (tri z z (tri z y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri z z W))) (tie_meet (tie_N23_x y x (tri x z z) (tri z z W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z z W))) (tie_N23_x y y (tri x x z) (tri z z W)))))) (tie_meet (tie_N23_x x x z (tri z z (tri z z W))) (tie_refl (tri x (tri x x z) (tri z z (tri z z W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri z z W)) (tie_refl (tri x (tri x x z) (tri z z W)))) (tie_cong
    (tie_refl x) (tie_refl x) (tie_F_xzzz W)))))) (tie_meet (tie_meet (tie_N23_x x x (tri x z z) (tri z z (tri z z W))) (tie_meet (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z W)))) (tie_N23_x x y (tri x x z) (tri z z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z x x z (tri z z (tri z z W))) (tie_refl (tri x (tri x z z) (tri z z (tri z z W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z in
/-- `yzzzxxxzzzyy ~ x^12` -/
theorem p2_yzzzxxxzzzyy (W : Word) :
    R (tri y z (tri z z (tri x x (tri x z (tri z z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x W)))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x (tri y y (tri y x (tri x x W)))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x x) (tri y y (tri y x (tri x x W))))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_refl (tri y y (tri y x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri y y (tri y x (tri x x W)))) (tie_push tie_refl tie_cong (tie_N23_z z z x (tri y y (tri y x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri y y (tri y x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x x W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x x W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) (tri x x (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_N23_y y y (tri y x x) (tri x x (tri x x W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x x W)))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `yzzzxxyxxxzz ~ x^12` -/
theorem p2_yzzzxxyxxxzz (W : Word) :
    R (tri y z (tri z z (tri x x (tri y x (tri x x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yzzz (tri x x (tri y y (tri y x (tri x x W))))) (tie_cong (tie_refl y) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_x y x (tri x z z) W) (tie_meet (tie_meet (tie_N23_x y y (tri x x z) W) (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl W))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z W) (tie_refl (tri x (tri x x z) W))) (tie_meet (tie_F_yxxx W) (tie_refl (tri y x (tri x x W)))))))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z W))))))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x z x (tri x y y) (tri y x (tri x x W))) (tie_meet (tie_meet (tie_N23_x z z (tri x x y) (tri y x (tri x x W))) (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri y x (tri x x W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y (tri y x (tri x x W))) (tie_refl (tri x (tri x x y) (tri y x (tri x x W))))) (tie_meet (tie_F_zxxx (tri y x (tri x x W))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x x (tri x x W))) (tie_meet (tie_N23_x z x (tri x y x) (tri x x W)) (tie_meet (tie_meet (tie_N23_x z z (tri x x x) (tri x x W)) (tie_cong (tie_refl z) (tie_F_zxxx x) (tie_refl (tri x x W)))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x x x x (tri x x W))))))))))) (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (tri y x (tri x x W))))))
    (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `yzzzxxyyxxxz ~ x^12` -/
theorem p2_yzzzxxyyxxxz (W : Word) :
    R (tri y z (tri z z (tri x x (tri y y (tri x x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yzzz (tri x x (tri y y (tri y x (tri x x W))))) (tie_cong (tie_refl y) (tie_refl z) (tie_cong (tie_refl z) (tie_refl z) (tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl y) (tie_refl y) (tie_F_yxxx W)))))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x z x (tri x y y) (tri y x (tri x x W))) (tie_meet (tie_meet (tie_N23_x z z (tri x x y) (tri y x (tri x x W))) (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri y x (tri x x W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y (tri y x (tri x x W))) (tie_refl (tri x (tri x x y) (tri y x (tri x x W))))) (tie_meet (tie_F_zxxx (tri y x (tri x x W))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x x (tri x x W))) (tie_meet (tie_N23_x z x (tri x y x) (tri x x W)) (tie_meet (tie_meet (tie_N23_x z z (tri x x x) (tri x x W)) (tie_cong (tie_refl z) (tie_F_zxxx x) (tie_refl (tri x x W)))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x x x x (tri x x W))))))))))) (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (tri y x (tri x x W)))))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `yzzzxxzyyyxx ~ x^12` -/
theorem p2_yzzzxxzyyyxx (W : Word) :
    R (tri y z (tri z z (tri x x (tri z y (tri y y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yzzz (tri x x (tri z y (tri y y (tri x x W))))) (tie_refl (tri y z (tri z z (tri x x (tri z y (tri y y (tri x x W)))))))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_z x y y (tri y y (tri x x W)))) (tie_meet (tie_N23_x x x (tri y z y) (tri y y (tri x x W))) (tie_refl (tri x (tri x x (tri y z y)) (tri y y (tri x x W)))))) (tie_meet (tie_F_zxxx (tri z y (tri y y (tri x x W)))) (tie_refl (tri z x (tri x x (tri z y (tri y y (tri x x W))))))))) (tie_meet (tie_meet (tie_F_zxxx (tri y (tri y z y) (tri y y (tri x x W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x (tri y z y) (tri y y (tri x x W)))) (tie_meet (tie_N23_x z x (tri x y (tri y z y)) (tri y y (tri x x W))) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx (tri y z y)) (tie_refl (tri y y (tri x x W)))) (tie_N23_x z z (tri x x (tri y z y)) (tri y y (tri x x W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_y x y (tri y z y) (tri y y (tri x x W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl (tri y y (tri x x W)))) (tie_meet (tie_N23_y x (tri x y (tri y y y)) y (tri x x W)) (tie_meet (tie_meet (tie_N23_x x (tri x x x) x (tri x x (tri x x W))) (tie_meet (tie_N23_x x (tri (tri x x x) x x) x (tri x x W)) (tie_cong (tie_refl x) (tie_meet (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_cong
    (tie_meet (tie_meet (tie_N12_y x y y y) (tie_refl (tri (tri x y y) y y))) (tie_N23_y x y y y)) (tie_refl y) (tie_refl y))) (tie_refl (tri x x W))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W)))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z in
/-- `yzzzxxzzyyyx ~ x^12` -/
theorem p2_yzzzxxzzyyyx (W : Word) :
    R (tri y z (tri z z (tri x x (tri z z (tri y y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_yzzz (tri x x (tri z z (tri y y (tri y x W))))) (tie_refl (tri y z (tri z z (tri x x (tri z z (tri y y (tri y x W)))))))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y (tri z z (tri y y (tri y x W)))) (tie_refl (tri x (tri x x y) (tri z z (tri y y (tri y x W)))))) (tie_meet (tie_F_zxxx (tri z z (tri y y (tri y x W)))) (tie_refl (tri z x (tri x x (tri z z (tri y y (tri y x W))))))))) (tie_meet (tie_meet (tie_F_zxxx (tri y y (tri z z (tri y y (tri y x W))))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (tri z z (tri y y (tri y x W))))) (tie_meet (tie_N23_x z x (tri x y y) (tri z z (tri y y (tri y x W)))) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri z z (tri y y (tri y x W))))) (tie_N23_x z z (tri x x y) (tri z z (tri y y (tri y x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_y y y (tri y y x) (tri x x W)) (tie_refl (tri y (tri y y (tri y y x)) (tri x x W)))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_zyyy (tri x x W)) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_N23_x y y x W)) (tie_meet (tie_N23_y z y (tri y x x) W) (tie_meet (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl W)) (tie_N23_y z z (tri y y x) W))))) (tie_meet (tie_N23_y y y x (tri x x W)) (tie_refl (tri y (tri y y x) (tri x x W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_y y y x W)))))) (tie_meet
    (tie_meet (tie_N23_x x x (tri x x (tri x x x)) (tri x x W)) (tie_meet (tie_cong (tie_refl x) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z x) (tie_refl (tri x x W))) (tie_N23_y x y (tri y y (tri y y x)) (tri x x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_x x x (tri x x x) (tri x x W)) (tie_refl (tri x (tri x x (tri x x x)) (tri x x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x x x (tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z in
/-- `yzzzxzzyyyxy ~ x^12` -/
theorem p2_yzzzxzzyyyxy (W : Word) :
    R (tri y z (tri z z (tri x z (tri z y (tri y y (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z z (tri z y (tri y y (tri x y W)))))) (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x z) (tri z y (tri y y (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz z)) (tie_refl (tri z y (tri y y (tri x y W))))) (tie_N23_z y y (tri z z z) (tri z y (tri y y (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z y (tri y y (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y y (tri x y W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri x y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri x y W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri x y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri x y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z x y) W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yzzz y)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x y (tri z z y) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri x z (tri z z W)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x z) W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri y y (tri y x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x x (tri x x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y y y (tri y x x) (tri x x (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x x W)))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yzzzyyyxxxyy ~ x^12` -/
theorem p2_yzzzyyyxxxyy (W : Word) :
    R (tri y z (tri z z (tri y y (tri y x (tri x x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x x (tri y y W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x x (tri y y W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x x (tri y y W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri x x (tri y y W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri x x (tri y y W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) (tri x x (tri x x (tri y y W))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x x (tri x x (tri y y W))))) (tie_N23_y y y (tri y x x) (tri x x (tri x x (tri y y W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x x (tri x x (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y W)))))
    (tie_trans tie_refl tie_meet (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri y y (tri y y (tri y y W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `yzzzzyyyxxyy ~ x^12` -/
theorem p2_yzzzzyyyxxyy (W : Word) :
    R (tri y z (tri z z (tri z y (tri y y (tri x x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x x (tri y y W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y) W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y z (tri x x y) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x y W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_y z z (tri y y z) (tri z x (tri x x W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy z) (tie_refl (tri z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x z) (tri z x (tri x x W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y z (tri z x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy (tri x z (tri z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x z (tri z x (tri x x W)))))) (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y x) (tri x z (tri z x (tri x x W))))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_zyyy x) (tie_refl (tri x z (tri z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) (tri x z (tri z x (tri x x W)))) (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x z (tri z x (tri x x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z x) (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y (tri x x x) (tri x x W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))
    (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z (tri x x (tri x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zxxxxzzzyyzz ~ x^12`: `p2_yxxxxyyyzzyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxxxzzzyyzz (W : Word) :
    R (tri z x (tri x x (tri x z (tri z z (tri y y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxxxyyyzzyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zxxxyxxzzzyz ~ x^12`: `p2_yxxxzxxyyyzy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxxyxxzzzyz (W : Word) :
    R (tri z x (tri x x (tri y x (tri x z (tri z z (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxxzxxyyyzy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zxxxyyxxzzzy ~ x^12`: `p2_yxxxzzxxyyyz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxxyyxxzzzy (W : Word) :
    R (tri z x (tri x x (tri y y (tri x x (tri z z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxxzzxxyyyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `zxxxyyxzzzyy ~ x^12`: `p2_yxxxzzxyyyzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxxyyxzzzyy (W : Word) :
    R (tri z x (tri x x (tri y y (tri x z (tri z z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxxzzxyyyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_xyyy tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zxxxyyyxxxzz ~ x^12`: `p2_yxxxzzzxxxyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxxyyyxxxzz (W : Word) :
    R (tri z x (tri x x (tri y y (tri y x (tri x x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxxzzzxxxyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zxxxyyyyxxxz ~ x^12`: `p2_yxxxzzzzxxxy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxxyyyyxxxz (W : Word) :
    R (tri z x (tri x x (tri y y (tri y y (tri x x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxxzzzzxxxy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `zxxxyyzyyyxx ~ x^12`: `p2_yxxxzzyzzzxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxxyyzyyyxx (W : Word) :
    R (tri z x (tri x x (tri y y (tri z y (tri y y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxxzzyzzzxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_xyyy tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zxxxyyzzyyyx ~ x^12`: `p2_yxxxzzyyzzzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxxyyzzyyyx (W : Word) :
    R (tri z x (tri x x (tri y y (tri z z (tri y y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxxzzyyzzzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zxxxzzzyyyzz ~ x^12`: `p2_yxxxyyyzzzyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxxzzzyyyzz (W : Word) :
    R (tri z x (tri x x (tri z z (tri z y (tri y y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxxyyyzzzyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zxxyxxxzzyzz ~ x^12`: `p2_yxxzxxxyyzyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxyxxxzzyzz (W : Word) :
    R (tri z x (tri x y (tri x x (tri x z (tri z y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxzxxxyyzyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zxxyyxxxzyzz ~ x^12`: `p2_yxxzzxxxyzyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxyyxxxzyzz (W : Word) :
    R (tri z x (tri x y (tri y x (tri x x (tri z y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxzzxxxyzyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbB_z in
/-- `zxxzyyyxxyzz ~ x^12`: `p2_yxxyzzzxxzyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zxxzyyyxxyzz (W : Word) :
    R (tri z x (tri x z (tri y y (tri y x (tri x y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yxxyzzzxxzyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_F_zyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zxxzzyyyxyzz ~ x^12` -/
theorem p2_zxxzzyyyxyzz (W : Word) :
    R (tri z x (tri x z (tri z y (tri y y (tri x y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y y (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x y) (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy y)) (tie_refl (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z (tri y y y) (tri z z W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri y y (tri z z W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri y y (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri y y (tri z z W))))) (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri y y (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_N23_z z z y (tri y y (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y y (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri z z W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri z z W))))) (tie_trans tie_refl tie_meet (tie_F_zxxx (tri x x (tri z z (tri z y (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x z) (tri z z (tri z z W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x x x (tri x z z) (tri z z (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z z (tri z z W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zxzzyyyxyyzz ~ x^12` -/
theorem p2_zxzzyyyxyyzz (W : Word) :
    R (tri z x (tri z z (tri y y (tri y x (tri y y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri y y (tri z z W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y y (tri y y (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri y y (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri y y (tri z z W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri y y (tri z z W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri y y (tri z z W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y y (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y y (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_F_zxxx (tri x z (tri z z (tri y y (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri z z W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri z z W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x z) (tri z z (tri z z W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_x x x (tri x z z) (tri z z (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z z (tri z z W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zxzzzyyxyyyz ~ x^12` -/
theorem p2_zxzzzyyxyyyz (W : Word) :
    R (tri z x (tri z z (tri z y (tri y x (tri y y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y x (tri y y (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z x (tri y y (tri y z W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y x) (tri y y (tri y z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz x)) (tie_refl (tri y y (tri y z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z x) (tri y y (tri y z W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z x (tri y y (tri y z W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_zxxx (tri z z (tri z x (tri y y (tri y z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri y y (tri y z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri y z W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z (tri z y y) (tri y z W))))) (tie_push tie_refl tie_cong
    (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y x (tri z z y) (tri y z W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y z) W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz z)) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z z) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z z W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yxxx (tri z z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x z) (tri z z (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z (tri z z W))))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x z z) (tri z z (tri z z W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z z (tri z z W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y in
/-- `zyyxxyyyzxzz ~ x^12` -/
theorem p2_zyyxxyyyzxzz (W : Word) :
    R (tri z y (tri y x (tri x y (tri y y (tri z x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z x (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z x (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y x (tri y y z) (tri z x (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z x (tri z z W))))) (tie_push tie_refl tie_cong (tie_N23_y y y (tri y z z) (tri z x (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y z (tri z x (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_F_zyyy (tri y y (tri y z (tri z z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri z z W)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y z) (tri z z W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong
    (tie_N23_x z z x W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x W))))) (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri z z (tri z x (tri x x W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x (tri z z (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x x) (tri z z (tri z x (tri x x W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl (tri z z (tri z x (tri x x W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri z z (tri z x (tri x x W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri z z (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri z z (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z y (tri z z x) (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl (tri x x (tri x x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z z z (tri z x x) (tri x x (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x (tri x x W)))))
    (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y in
/-- `zyyxyyyzzxzz ~ x^12` -/
theorem p2_zyyxyyyzzxzz (W : Word) :
    R (tri z y (tri y x (tri y y (tri y z (tri z x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z x (tri z z W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y x (tri y y z) (tri z x (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z x (tri z z W))))) (tie_push tie_refl tie_cong (tie_N23_y y y (tri y z z) (tri z x (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y z (tri z x (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_F_zyyy (tri y y (tri y z (tri z z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri z z W)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri z z W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y z) (tri z z W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x W))))) (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri z z (tri z x (tri x x W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x (tri z z (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x x) (tri z z (tri z x (tri x x W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl (tri z z (tri z x (tri x x W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri z z (tri z x (tri x x W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri z z (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri z z (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z y (tri z z x) (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl (tri x x (tri x x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z z z (tri z x x) (tri x x (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x (tri x x W)))))
    (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `zyyyxxxxyyyz ~ x^12`: `p2_yzzzxxxxzzzy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zyyyxxxxyyyz (W : Word) :
    R (tri z y (tri y y (tri x x (tri x x (tri y y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yzzzxxxxzzzy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_xyyy tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y in
/-- `zyyyxxxyyyzz ~ x^12` -/
theorem p2_zyyyxxxyyyzz (W : Word) :
    R (tri z y (tri y y (tri x x (tri x y (tri y y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x W)))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x (tri z z (tri z x (tri x x W)))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x x) (tri z z (tri z x (tri x x W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl (tri z z (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri z z (tri z x (tri x x W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri z z (tri z x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri z z (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) (tri x x W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z y (tri z z x) (tri x x (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_N23_z z z (tri z x x) (tri x x (tri x x W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x (tri x x W)))))
    (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y in
/-- `zyyyxxyyzzzx ~ x^12` -/
theorem p2_zyyyxxyyzzzx (W : Word) :
    R (tri z y (tri y y (tri x x (tri y y (tri z z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_zyyy (tri x x (tri y y (tri z z (tri z x W))))) (tie_refl (tri z y (tri y y (tri x x (tri y y (tri z z (tri z x W)))))))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri y y (tri z z (tri z x W)))) (tie_refl (tri x (tri x x z) (tri y y (tri z z (tri z x W)))))) (tie_meet (tie_F_yxxx (tri y y (tri z z (tri z x W)))) (tie_refl (tri y x (tri x x (tri y y (tri z z (tri z x W))))))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri y y (tri z z (tri z x W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri y y (tri z z (tri z x W))))) (tie_meet (tie_N23_x y x (tri x z z) (tri y y (tri z z (tri z x W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri y y (tri z z (tri z x W))))) (tie_N23_x y y (tri x x z) (tri y y (tri z z (tri z x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_meet (tie_meet (tie_N23_z z z (tri z z x) (tri x x W)) (tie_refl (tri z (tri z z (tri z z x)) (tri x x W)))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri x x W)) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x W)) (tie_meet (tie_N23_z y z (tri z x x) W) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl W)) (tie_N23_z y y (tri z z x) W))))) (tie_meet (tie_N23_z z z x (tri x x W)) (tie_refl (tri z (tri z z x) (tri x x W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z z z x W)))))) (tie_meet
    (tie_meet (tie_N23_x x x (tri x x (tri x x x)) (tri x x W)) (tie_meet (tie_cong (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y x) (tie_refl (tri x x W))) (tie_N23_z x z (tri z z (tri z z x)) (tri x x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_x x x (tri x x x) (tri x x W)) (tie_refl (tri x (tri x x (tri x x x)) (tri x x W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x x x (tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zyyyxxyzzzxx ~ x^12` -/
theorem p2_zyyyxxyzzzxx (W : Word) :
    R (tri z y (tri y y (tri x x (tri y z (tri z z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_meet (tie_F_zyyy (tri x x (tri y z (tri z z (tri x x W))))) (tie_refl (tri z y (tri y y (tri x x (tri y z (tri z z (tri x x W)))))))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri y z (tri z z (tri x x W)))) (tie_refl (tri x (tri x x z) (tri y z (tri z z (tri x x W)))))) (tie_meet (tie_F_yxxx (tri y z (tri z z (tri x x W)))) (tie_refl (tri y x (tri x x (tri y z (tri z z (tri x x W))))))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri y z (tri z z (tri x x W))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri y z (tri z z (tri x x W))))) (tie_meet (tie_N23_x y x (tri x z z) (tri y z (tri z z (tri x x W)))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri y z (tri z z (tri x x W))))) (tie_N23_x y y (tri x x z) (tri y z (tri z z (tri x x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z z (tri x x W)))) (tie_meet (tie_N23_z x z (tri z y z) (tri z z (tri x x W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z z (tri x x W))) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z z (tri x x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z z (tri z z (tri x x W))) (tie_refl (tri z (tri z z z) (tri z z (tri x x W))))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `zyyyxxzxxxyy ~ x^12`: `p2_yzzzxxyxxxzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zyyyxxzxxxyy (W : Word) :
    R (tri z y (tri y y (tri x x (tri z x (tri x x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yzzzxxyxxxzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `zyyyxxzzxxxy ~ x^12`: `p2_yzzzxxyyxxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zyyyxxzzxxxy (W : Word) :
    R (tri z y (tri y y (tri x x (tri z z (tri x x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yzzzxxyyxxxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zyyyxyyzzzxz ~ x^12` -/
theorem p2_zyyyxyyzzzxz (W : Word) :
    R (tri z y (tri y y (tri x y (tri y z (tri z z (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x y (tri z z x) (tri x z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl (tri x z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z x x)) (tie_refl (tri x z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x (tri z z z) x (tri x z W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x (tri z z z) x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N12_z z z y x) (tie_refl (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_N23_z z z y x) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz x)) (tie_refl (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_F_zyyy (tri x (tri x z (tri z z x)) (tri x x W))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z x) (tri x x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx (tri z (tri z z x) (tri x x W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z (tri z z x) (tri x x W))))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x z) (tri z (tri z z x) (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri z (tri z z x) (tri x x W)))) (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) (tri z (tri z z x) (tri x x W))) (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z (tri z z x) (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yxxx (tri z z (tri z (tri z z x) (tri x x W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z x) (tri x x W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z z (tri z z x)) (tri x x W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y x) (tie_refl (tri x x W)))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x (tri x x x)) (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x x) (tri x x W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y in
/-- `zyyyyzzzxxzz ~ x^12` -/
theorem p2_zyyyyzzzxxzz (W : Word) :
    R (tri z y (tri y y (tri y z (tri z z (tri x x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x x) (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_refl (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y (tri z z x) (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z x (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy (tri z z (tri z z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xyyy z)) (tie_refl (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x (tri y y z) (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y z (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x W))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x (tri z z (tri z x (tri x x W))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x x) (tri z z (tri z x (tri x x W))))) (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl (tri z z (tri z x (tri x x W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri z z (tri z x (tri x x W)))) (tie_push tie_refl tie_cong (tie_N23_y y y x (tri z z (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri z z (tri z x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x (tri x x W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z y (tri z z x) (tri x x (tri x x W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl (tri x x (tri x x W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z z z (tri z x x) (tri x x (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x (tri x x W)))))
    (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zyyyzzzxxxzz ~ x^12`: `p2_yzzzyyyxxxyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zyyyzzzxxxzz (W : Word) :
    R (tri z y (tri y y (tri z z (tri z x (tri x x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yzzzyyyxxxyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zyyzxxxyyxzz ~ x^12`: `p2_yzzyxxxzzxyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zyyzxxxyyxzz (W : Word) :
    R (tri z y (tri y z (tri x x (tri x y (tri y x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yzzyxxxzzxyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zyyzzxxxyxzz ~ x^12`: `p2_yzzyyxxxzxyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zyyzzxxxyxzz (W : Word) :
    R (tri z y (tri y z (tri z x (tri x x (tri y x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yzzyyxxxzxyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zyzzxxxyxxzz ~ x^12`: `p2_yzyyxxxzxxyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zyzzxxxyxxzz (W : Word) :
    R (tri z y (tri z z (tri x x (tri x y (tri x x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yzyyxxxzxxyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zyzzzxxyxxxz ~ x^12`: `p2_yzyyyxxzxxxy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zyzzzxxyxxxz (W : Word) :
    R (tri z y (tri z z (tri z x (tri x y (tri x x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yzyyyxxzxxxy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzxxxyxxzzzy ~ x^12`: `p2_yyxxxzxxyyyz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzxxxyxxzzzy (W : Word) :
    R (tri z z (tri x x (tri x y (tri x x (tri z z (tri z y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyxxxzxxyyyz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzxxxyxzzzyy ~ x^12`: `p2_yyxxxzxyyyzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzxxxyxzzzyy (W : Word) :
    R (tri z z (tri x x (tri x y (tri x z (tri z z (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyxxxzxyyyzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzxxxyyxxxzz ~ x^12` -/
theorem p2_zzxxxyyxxxzz (W : Word) :
    R (tri z z (tri x x (tri x y (tri y x (tri x x (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yxxx (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x z) (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z W)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x z z) (tri z z W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z z W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_SF_x_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri z z (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri z z (tri z z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zzxxxyyyxxxz ~ x^12`: `p2_yyxxxzzzxxxy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzxxxyyyxxxz (W : Word) :
    R (tri z z (tri x x (tri x y (tri y y (tri x x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyxxxzzzxxxy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `zzxxxyzyyyxx ~ x^12`: `p2_yyxxxzyzzzxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzxxxyzyyyxx (W : Word) :
    R (tri z z (tri x x (tri x y (tri z y (tri y y (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyxxxzyzzzxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_xyyy tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zzxxxyzzyyyx ~ x^12`: `p2_yyxxxzyyzzzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzxxxyzzyyyx (W : Word) :
    R (tri z z (tri x x (tri x y (tri z z (tri y y (tri y x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyxxxzyyzzzx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y in
/-- `zzxxxzzzyyyz ~ x^12` -/
theorem p2_zzxxxzzzyyyz (W : Word) :
    R (tri z z (tri x x (tri x z (tri z z (tri y y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y z) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy z) (tie_refl W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x z) W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x z W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x z (tri y y x) (tri x z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_zyyy x)
    (tie_refl (tri x z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x y (tri y x x) (tri x z W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x z) W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y x (tri x z z) W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yxxx (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x z) (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x z z) (tri z z W))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z z W))))) (tie_push tie_refl tie_cong (tie_SF_x_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri z z (tri z z W)))))
    (tie_trans tie_refl tie_meet (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri z z (tri z z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzxxyxxxzzyz ~ x^12`: `p2_yyxxzxxxyyzy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzxxyxxxzzyz (W : Word) :
    R (tri z z (tri x x (tri y x (tri x x (tri z z (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyxxzxxxyyzy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzxxzzzyyyyz ~ x^12` -/
theorem p2_zzxxzzzyyyyz (W : Word) :
    R (tri z z (tri x x (tri z z (tri z y (tri y y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y (tri y y (tri y z W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z y) (tri y y (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri y y (tri y z W))))) (tie_push tie_refl tie_cong (tie_N23_z x z (tri z y y) (tri y y (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z y (tri y y (tri y z W))))) (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y (tri y y (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri y y (tri y z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri y y (tri y z W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri y y (tri y z W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri y y (tri y z W))))) (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri y y (tri y z W)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri y y (tri y z W))))) (tie_back tie_refl tie_meet (tie_F_xzzz (tri y y (tri x x (tri y y (tri y z W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri x x (tri y y (tri y z W)))))) (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri x x (tri y y (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri x x (tri y y (tri y z W))))) (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z y) (tri x x (tri y y (tri y z W)))) (tie_push tie_refl tie_cong (tie_N23_z z z y (tri x x (tri y y (tri y z W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri x x (tri y y (tri y z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x y (tri y z z) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri y z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri y z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri y z (tri z z W))))) (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri y z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y z) (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz z)) (tie_refl (tri z z W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z z) (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzxyxxxzzyyz ~ x^12`: `p2_yyxzxxxyyzzy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzxyxxxzzyyz (W : Word) :
    R (tri z z (tri x y (tri x x (tri x z (tri z y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyxzxxxyyzzy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzxyyxxxzyyz ~ x^12`: `p2_yyxzzxxxyzzy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzxyyxxxzyyz (W : Word) :
    R (tri z z (tri x y (tri y x (tri x x (tri z y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyxzzxxxyzzy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzxzyyyxxyyz ~ x^12` -/
theorem p2_zzxzyyyxxyyz (W : Word) :
    R (tri z z (tri x z (tri y y (tri y x (tri x y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri x y (tri y z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y y (tri y z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x y) (tri y z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy y)) (tie_refl (tri y z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z (tri y y y) (tri y z W))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y z W))))) (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y (tri y y (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x y (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_y y y x (tri x y (tri y y W)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x y (tri y y W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x y (tri y y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x y (tri y y W))))) (tie_back tie_refl tie_meet (tie_F_xzzz (tri y y (tri x x (tri x y (tri y y W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri x x (tri x y (tri y y W)))))) (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri x x (tri x y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri x x (tri x y (tri y y W))))) (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z y) (tri x x (tri x y (tri y y W)))) (tie_push tie_refl tie_cong (tie_N23_z z z y (tri x x (tri x y (tri y y W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri x x (tri x y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x y (tri y z z) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri y z (tri z z W))))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri y z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri y z (tri z z W))))) (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri y z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y z) (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz z)) (tie_refl (tri z z W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z z) (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzxzzyyyxyyz ~ x^12` -/
theorem p2_zzxzzyyyxyyz (W : Word) :
    R (tri z z (tri x z (tri z y (tri y y (tri x y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y y (tri y z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x y) (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy y)) (tie_refl (tri y z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y z z (tri y y y) (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y y y y (tri y z W))))) (tie_push tie_refl tie_cong (tie_F_xzzz (tri y y (tri y y (tri y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zyyy (tri x y (tri y y W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x y (tri y y W)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) (tri x y (tri y y W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zyyy x) (tie_refl (tri x y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y z y (tri y x x) (tri x y (tri y y W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y y x (tri x y (tri y y W))))) (tie_back tie_refl tie_meet (tie_F_xzzz (tri y y (tri x x (tri x y (tri y y W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri x x (tri x y (tri y y W)))))) (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri x x (tri x y (tri y y W)))))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri x x (tri x y (tri y y W))))) (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z y) (tri x x (tri x y (tri y y W)))) (tie_push tie_refl tie_cong (tie_N23_z z z y (tri x x (tri x y (tri y y W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri x x (tri x y (tri y y W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x y (tri y z z) W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z y (tri y z (tri z z W))))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y y) (tri y z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz y)) (tie_refl (tri y z (tri z z W))))) (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z y) (tri y z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z y (tri y z (tri z z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z (tri z z W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z (tri z z W)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y z) (tri z z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_xzzz z)) (tie_refl (tri z z W))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x (tri z z z) (tri z z W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z z z z (tri z z W)))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyxxyyyzxxz ~ x^12` -/
theorem p2_zzyxxyyyzxxz (W : Word) :
    R (tri z z (tri y x (tri x y (tri y y (tri z x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x y x (tri x y y) (tri y x (tri x z W))) (tie_meet (tie_meet (tie_N23_x y z (tri x x y) (tri y x (tri x z W))) (tie_cong (tie_refl y) (tie_F_zxxx y) (tie_refl (tri y x (tri x z W))))) (tie_meet (tie_meet (tie_F_yzzz (tri x x (tri y x (tri x x W)))) (tie_cong (tie_refl y) (tie_refl z) (tie_meet (tie_meet (tie_F_zxxx (tri y x (tri x z W))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x x (tri x z W))) (tie_meet (tie_N23_x z x (tri x y x) (tri x z W)) (tie_meet (tie_meet (tie_N23_x z z (tri x x x) (tri x z W)) (tie_cong (tie_refl z) (tie_F_zxxx x) (tie_refl (tri x z W)))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x x (tri x z W)) (tie_refl (tri x (tri x x x) (tri x z W)))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_F_yxxx W) (tie_refl (tri y x (tri x x W))))))))))) (tie_meet (tie_N23_x x x y (tri y x (tri x z W))) (tie_refl (tri x (tri x x y) (tri y x (tri x z W)))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x x (tri x x W))) (tie_meet (tie_N23_x z x (tri x y x) (tri x x W)) (tie_meet (tie_meet (tie_N23_x z z (tri x x x) (tri x x W)) (tie_cong (tie_refl z) (tie_F_zxxx x) (tie_refl (tri x x W)))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x x x x (tri x x W)))))))))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_N23_y x y (tri y z x) (tri x z W)) (tie_meet (tie_meet (tie_cong
    (tie_refl x) (tie_refl x) (tie_N23_y y y x (tri x z W))) (tie_meet (tie_N23_y x x (tri y y x) (tri x z W)) (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl (tri x z W))))) (tie_meet (tie_N23_y x x y (tri y x (tri x z W))) (tie_refl (tri x (tri x y y) (tri y x (tri x z W))))))) (tie_cong (tie_refl x) (tie_refl y) (tie_N23_z y y x (tri x z W))))))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyxyyyzzxxz ~ x^12` -/
theorem p2_zzyxyyyzzxxz (W : Word) :
    R (tri z z (tri y x (tri y y (tri y z (tri z x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z x (tri x z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y x (tri y y z) (tri z x (tri x z W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl (tri z x (tri x z W))))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_y y y (tri y z z) (tri z x (tri x z W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y y z (tri z x (tri x z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x z W))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) (tri x z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x z W))))) (tie_trans tie_refl tie_meet
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri x z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x x (tri x z W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x x (tri x z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x (tri x z W))))) (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) (tri x x (tri x z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x x (tri x z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx W)))))) (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri y x (tri x x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y x) (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x x) (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))
    (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyyxyyyzzxz ~ x^12` -/
theorem p2_zzyyxyyyzzxz (W : Word) :
    R (tri z z (tri y y (tri x y (tri y y (tri z z (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy (tri z z (tri x z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri x z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri x z W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x z W)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) (tri x z W)))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri x z W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri x z W))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yxxx W)))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z x (tri y x (tri x x W))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri y x (tri x x W))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri y x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_N23_z y z (tri z x x) (tri y x (tri x x W)))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z x (tri y x (tri x x W))))) (tie_push tie_refl tie_cong (tie_F_yzzz (tri x x (tri y x (tri x x W))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x x (tri x x W)))))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y x) (tri x x W))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl (tri x x W)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z z (tri x x x) (tri x x W))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W)))))
    (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyyyxxxyyyz ~ x^12` -/
theorem p2_zzyyyxxxyyyz (W : Word) :
    R (tri z z (tri y y (tri y x (tri x x (tri y y (tri y z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri x x (tri y x (tri x x W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x (tri y x (tri x x W)))) (tie_meet (tie_N23_z y z (tri z x x) (tri y x (tri x x W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri y x (tri x x W)))) (tie_N23_z y y (tri z z x) (tri y x (tri x x W))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x x (tri x x W))) (tie_meet (tie_N23_x z x (tri x y x) (tri x x W)) (tie_meet (tie_meet (tie_N23_x z z (tri x x x) (tri x x W)) (tie_cong (tie_refl z) (tie_F_zxxx x) (tie_refl (tri x x W)))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x x x x (tri x x W)))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x y x (tri x y y) (tri y z W)) (tie_meet (tie_meet (tie_N23_x y z (tri x x y) (tri y z W)) (tie_cong (tie_refl y) (tie_F_zxxx y) (tie_refl (tri y z W)))) (tie_meet (tie_meet (tie_F_yzzz (tri y x (tri x x W))) (tie_cong (tie_refl y) (tie_refl z) (tie_meet (tie_meet (tie_F_zxxx (tri y z W)) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x z W)) (tie_meet (tie_N23_x z x (tri x y z) W) (tie_meet (tie_meet (tie_N23_x z z (tri x x z) W) (tie_cong (tie_refl z) (tie_F_zxxx z) (tie_refl W))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x z W) (tie_refl (tri x (tri x x z) W))) (tie_meet (tie_F_yxxx W)
    (tie_refl (tri y x (tri x x W)))))))))) (tie_meet (tie_N23_x x x y (tri y z W)) (tie_refl (tri x (tri x x y) (tri y z W))))))) (tie_meet (tie_N23_z z z x (tri y x (tri x x W))) (tie_refl (tri z (tri z z x) (tri y x (tri x x W)))))))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_y x x y (tri y z W))))))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzyyyxxyyyzz ~ x^12` -/
theorem p2_zzyyyxxyyyzz (W : Word) :
    R (tri z z (tri y y (tri y x (tri x y (tri y y (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri x x (tri y x (tri x x W)))) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x (tri y x (tri x x W)))) (tie_meet (tie_N23_z y z (tri z x x) (tri y x (tri x x W))) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri y x (tri x x W)))) (tie_N23_z y y (tri z z x) (tri y x (tri x x W))))))) (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x x (tri x x W))) (tie_meet (tie_N23_x z x (tri x y x) (tri x x W)) (tie_meet (tie_meet (tie_N23_x z z (tri x x x) (tri x x W)) (tie_cong (tie_refl z) (tie_F_zxxx x) (tie_refl (tri x x W)))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x x x x (tri x x W)))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri y x (tri x x W))) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_y z z x (tri x x W))) (tie_meet (tie_N23_z y z (tri z y x) (tri x x W)) (tie_meet (tie_cong (tie_refl y) (tie_F_xzzz x) (tie_refl (tri x x W))) (tie_N23_z y x (tri z z x) (tri x x W)))))) (tie_meet (tie_N23_z z z x (tri y x (tri x x W))) (tie_refl (tri z (tri z z x) (tri y x (tri x x W)))))) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_z z z x W) (tie_refl (tri z (tri z z x) W))) (tie_meet (tie_F_yzzz W) (tie_refl (tri y z (tri z z W)))))) (tie_meet (tie_meet (tie_F_yzzz (tri x x W)) (tie_meet
    (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x W)) (tie_meet (tie_N23_z y z (tri z x x) W) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl W)) (tie_N23_z y y (tri z z x) W))))) (tie_meet (tie_N23_z z z x (tri x x W)) (tie_refl (tri z (tri z z x) (tri x x W)))))) (tie_meet (tie_F_xyyy (tri z z W)) (tie_refl (tri x y (tri y y (tri z z W))))))))))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y in
/-- `zzyyyxyyzzzx ~ x^12` -/
theorem p2_zzyyyxyyzzzx (W : Word) :
    R (tri z z (tri y y (tri y x (tri y y (tri z z (tri z x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_F_zyyy (tri z z (tri z x (tri x x W)))) (tie_meet (tie_cong (tie_refl z) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri x x (tri x x W))) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x (tri x x W))) (tie_meet (tie_N23_z y z (tri z x x) (tri x x W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x W))) (tie_N23_z y y (tri z z x) (tri x x W)))))) (tie_meet (tie_N23_z z z x (tri x x (tri x x W))) (tie_refl (tri z (tri z z x) (tri x x (tri x x W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z z z x (tri x x W))))) (tie_meet (tie_meet (tie_N23_z z z (tri z x x) (tri x x (tri x x W))) (tie_meet (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl (tri x x (tri x x W)))) (tie_N23_z z y (tri z z x) (tri x x (tri x x W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x z z x (tri x x (tri x x W))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl y) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x W)) (tie_meet (tie_N23_z y z (tri z x x) W) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl W)) (tie_N23_z y y (tri z z x) W)))) (tie_F_yzzz (tri x x W))) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_z z z x W))))))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y in
/-- `zzyyyxyzzzxx ~ x^12` -/
theorem p2_zzyyyxyzzzxx (W : Word) :
    R (tri z z (tri y y (tri y x (tri y z (tri z z (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_F_zyyy (tri y z (tri z z (tri x x W))))) (tie_meet (tie_F_xzzz (tri y y (tri y z (tri z z (tri x x W))))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (tri y z (tri z z (tri x x W))))) (tie_meet (tie_N23_z x z (tri z y y) (tri y z (tri z z (tri x x W)))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri y z (tri z z (tri x x W)))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri y z (tri z z (tri x x W)))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z y (tri y z (tri z z (tri x x W)))) (tie_refl (tri z (tri z z y) (tri y z (tri z z (tri x x W)))))) (tie_meet (tie_F_xzzz (tri y z (tri z z (tri x x W)))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z z (tri z z (tri x x W)))) (tie_meet (tie_N23_z x z (tri z y z) (tri z z (tri x x W))) (tie_meet (tie_meet (tie_N23_z x x (tri z z z) (tri z z (tri x x W))) (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl (tri z z (tri x x W))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z z (tri z z (tri x x W))) (tie_refl (tri z (tri z z z) (tri z z (tri x x W))))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x W))))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `zzyyyxzxxxyy ~ x^12`: `p2_yyzzzxyxxxzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzyyyxzxxxyy (W : Word) :
    R (tri z z (tri y y (tri y x (tri z x (tri x x (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyzzzxyxxxzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zzyyyxzzxxxy ~ x^12`: `p2_yyzzzxyyxxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzyyyxzzxxxy (W : Word) :
    R (tri z z (tri y y (tri y x (tri z z (tri x x (tri x y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyzzzxyyxxxz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyyyzzzxxxz ~ x^12`: `p2_yyzzzyyyxxxy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzyyyzzzxxxz (W : Word) :
    R (tri z z (tri y y (tri y z (tri z z (tri x x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyzzzyyyxxxy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyyzzzxxxxz ~ x^12`: `p2_yyzzyyyxxxxy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzyyzzzxxxxz (W : Word) :
    R (tri z z (tri y y (tri z z (tri z x (tri x x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyzzyyyxxxxy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyzxxxyyxxz ~ x^12`: `p2_yyzyxxxzzxxy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzyzxxxyyxxz (W : Word) :
    R (tri z z (tri y z (tri x x (tri x y (tri y x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyzyxxxzzxxy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzyzzxxxyxxz ~ x^12`: `p2_yyzyyxxxzxxy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzyzzxxxyxxz (W : Word) :
    R (tri z z (tri y z (tri z x (tri x x (tri y x (tri x z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyzyyxxxzxxy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzzxxxxxxzzz ~ x^12`: `loop_T'T` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application -/
theorem p2_zzzxxxxxxzzz (W : Word) :
    R (tri z z (tri z x (tri x x (tri x x (tri x z (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  loop_T'T (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbF_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_z in
/-- `zzzxxxyyyxxx ~ x^12`: `p2_yyyxxxzzzxxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzzxxxyyyxxx (W : Word) :
    R (tri z z (tri z x (tri x x (tri y y (tri y x (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyyxxxzzzxxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_yxxx tie_F_yzzz tie_F_xyyy tie_pbB_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `zzzxxxzzzyyy ~ x^12`: `p2_yyyxxxyyyzzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzzxxxzzzyyy (W : Word) :
    R (tri z z (tri z x (tri x x (tri z z (tri z y (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyyxxxyyyzzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_xyyy tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `zzzyyyxxxyyy ~ x^12`: `p2_yyyzzzxxxzzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzzyyyxxxyyy (W : Word) :
    R (tri z z (tri z y (tri y y (tri x x (tri x y (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyyzzzxxxzzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzzyyyyyyzzz ~ x^12` -/
theorem p2_zzzyyyyyyzzz (W : Word) :
    R (tri z z (tri z y (tri y y (tri y y (tri y z (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_meet (tie_N23_z z z (tri z x x) (tri x x (tri x x W))) (tie_meet (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl (tri x x (tri x x W)))) (tie_N23_z z y (tri z z x) (tri x x (tri x x W))))) (tie_cong (tie_refl z) (tie_refl z) (tie_N23_x z z x (tri x x (tri x x W))))) (tie_cong (tie_refl z) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri x x (tri x x W))) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x (tri x x W))) (tie_meet (tie_N23_z y z (tri z x x) (tri x x W)) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl (tri x x W))) (tie_N23_z y y (tri z z x) (tri x x W)))))) (tie_meet (tie_N23_z z z x (tri x x (tri x x W))) (tie_refl (tri z (tri z z x) (tri x x (tri x x W)))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_F_yzzz (tri x x W)) (tie_meet (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x z z x W)) (tie_meet (tie_N23_z y z (tri z x x) W) (tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl W)) (tie_N23_z y y (tri z z x) W))))) (tie_meet (tie_N23_z z z x (tri x x W)) (tie_refl (tri z (tri z z x) (tri x x W))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_z z z x W) (tie_refl (tri z (tri z z x) W))) (tie_meet (tie_F_yzzz W) (tie_refl (tri y z (tri z z W)))))))))))) (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri x x (tri x x (tri x x W))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbB_y in
/-- `zzzyyyzzzxxx ~ x^12`: `p2_yyyzzzyyyxxx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzzyyyzzzxxx (W : Word) :
    R (tri z z (tri z y (tri y y (tri z z (tri z x (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyyzzzyyyxxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzzzzzxxxxxx ~ x^12` -/
theorem p2_zzzzzzxxxxxx (W : Word) :
    R (tri z z (tri z z (tri z z (tri x x (tri x x (tri x x W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y _

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- `zzzzzzyyyyyy ~ x^12`: `p2_yyyyyyzzzzzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
application -/
theorem p2_zzzzzzyyyyyy (W : Word) :
    R (tri z z (tri z z (tri z z (tri y y (tri y y (tri y y W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  p2_yyyyyyzzzzzz (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_N23_y tie_F_zxxx tie_F_xzzz tie_F_xyyy tie_F_zyyy tie_pbF_z W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y in
/-- `zzzzzzzzzzzz ~ x^12`: `tie_S12_z` cited at its words: the same statement -/
theorem p2_zzzzzzzzzzzz (W : Word) :
    R (tri z z (tri z z (tri z z (tri z z (tri z z (tri z z W))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W)))))) :=
  tie_trans tie_refl tie_meet (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y (tri z z (tri z z (tri z z W))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_SF_z_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y W))))

end

end Tristar3

#print axioms Tristar3.hub9_xxxyyyyyy
#print axioms Tristar3.hub9_xxxzzzzzz
#print axioms Tristar3.hub9_xxyyyyyyx
#print axioms Tristar3.hub9_xxyyyzyyy
#print axioms Tristar3.hub9_xxzzzyzzz
#print axioms Tristar3.hub9_xxzzzzzzx
#print axioms Tristar3.hub9_xyyyyyyxx
#print axioms Tristar3.hub9_xyyyzyyyx
#print axioms Tristar3.hub9_xyyyzzyyy
#print axioms Tristar3.hub9_xzzzyyzzz
#print axioms Tristar3.hub9_xzzzyzzzx
#print axioms Tristar3.hub9_xzzzzzzxx
#print axioms Tristar3.hub9_yxxxzzzzz
#print axioms Tristar3.hub9_yxxzzzyzz
#print axioms Tristar3.hub9_yxzzzyyzz
#print axioms Tristar3.hub9_yyxxxzzzz
#print axioms Tristar3.hub9_yyxxzzzyz
#print axioms Tristar3.hub9_yyxzzzyyz
#print axioms Tristar3.hub9_yyyxxxzzz
#print axioms Tristar3.hub9_yyyxxzzzy
#print axioms Tristar3.hub9_yyyxzzzyy
#print axioms Tristar3.hub9_yyyyxxxzz
#print axioms Tristar3.hub9_yyyyyxxxz
#print axioms Tristar3.hub9_yyyyyyxxx
#print axioms Tristar3.hub9_yyyzyyyxx
#print axioms Tristar3.hub9_yyyzzyyyx
#print axioms Tristar3.hub9_yyyzzzyyy
#print axioms Tristar3.hub9_yyzyyyxxz
#print axioms Tristar3.hub9_yyzzyyyxz
#print axioms Tristar3.hub9_yyzzzxyyy
#print axioms Tristar3.hub9_yyzzzyyyz
#print axioms Tristar3.hub9_yzyyyxxzz
#print axioms Tristar3.hub9_yzzyyyxzz
#print axioms Tristar3.hub9_yzzzxxyyy
#print axioms Tristar3.hub9_yzzzxyyyz
#print axioms Tristar3.hub9_yzzzyyyzz
#print axioms Tristar3.hub9_zxxxyyyyy
#print axioms Tristar3.hub9_zxxyyyzyy
#print axioms Tristar3.hub9_zxyyyzzyy
#print axioms Tristar3.hub9_zyyyxxzzz
#print axioms Tristar3.hub9_zyyyxzzzy
#print axioms Tristar3.hub9_zyyyzzzyy
#print axioms Tristar3.hub9_zyyzzzxyy
#print axioms Tristar3.hub9_zyzzzxxyy
#print axioms Tristar3.hub9_zzxxxyyyy
#print axioms Tristar3.hub9_zzxxyyyzy
#print axioms Tristar3.hub9_zzxyyyzzy
#print axioms Tristar3.hub9_zzyyyxzzz
#print axioms Tristar3.hub9_zzyyyzzzy
#print axioms Tristar3.hub9_zzyyzzzxy
#print axioms Tristar3.hub9_zzyzzzxxy
#print axioms Tristar3.hub9_zzzxxxyyy
#print axioms Tristar3.hub9_zzzxxyyyz
#print axioms Tristar3.hub9_zzzxyyyzz
#print axioms Tristar3.hub9_zzzyyyzzz
#print axioms Tristar3.hub9_zzzyyzzzx
#print axioms Tristar3.hub9_zzzyzzzxx
#print axioms Tristar3.hub9_zzzzxxxyy
#print axioms Tristar3.hub9_zzzzzxxxy
#print axioms Tristar3.hub9_zzzzzzxxx
#print axioms Tristar3.hub9_xxxxxxyyy
#print axioms Tristar3.hub9_xxxxxyyyz
#print axioms Tristar3.hub9_xxxxyyyzz
#print axioms Tristar3.hub9_xxxyyyzzz
#print axioms Tristar3.hub9_xxxyyzzzx
#print axioms Tristar3.hub9_xxxyzzzxx
#print axioms Tristar3.hub9_xxxzxxxyy
#print axioms Tristar3.hub9_xxxzzxxxy
#print axioms Tristar3.hub9_xxxzzzxxx
#print axioms Tristar3.hub9_xxyyyzzzz
#print axioms Tristar3.hub9_xxyyzzzxz
#print axioms Tristar3.hub9_xxyzzzxxz
#print axioms Tristar3.hub9_xxzxxxyyz
#print axioms Tristar3.hub9_xxzzxxxyz
#print axioms Tristar3.hub9_xxzzzxxxz
#print axioms Tristar3.hub9_xxzzzyxxx
#print axioms Tristar3.hub9_xyyyzzzzz
#print axioms Tristar3.hub9_xyyzzzxzz
#print axioms Tristar3.hub9_xyzzzxxzz
#print axioms Tristar3.hub9_xzxxxyyzz
#print axioms Tristar3.hub9_xzzxxxyzz
#print axioms Tristar3.hub9_xzzzxxxzz
#print axioms Tristar3.hub9_xzzzyxxxz
#print axioms Tristar3.hub9_xzzzyyxxx
#print axioms Tristar3.hub9_yxxxxxxyy
#print axioms Tristar3.hub9_yxxxzxxxy
#print axioms Tristar3.hub9_yxxxzzxxx
#print axioms Tristar3.hub9_yyxxxxxxy
#print axioms Tristar3.hub9_yyxxxzxxx
#print axioms Tristar3.hub9_yyyxxxxxx
#print axioms Tristar3.hub9_yyyzzzzzz
#print axioms Tristar3.hub9_yyzzzxzzz
#print axioms Tristar3.hub9_yyzzzzzzy
#print axioms Tristar3.hub9_yzzzxxzzz
#print axioms Tristar3.hub9_yzzzxzzzy
#print axioms Tristar3.hub9_yzzzzzzyy
#print axioms Tristar3.hub9_zxxxyyzzz
#print axioms Tristar3.hub9_zxxxyzzzx
#print axioms Tristar3.hub9_zxxxzzzxx
#print axioms Tristar3.hub9_zxxzzzyxx
#print axioms Tristar3.hub9_zxzzzyyxx
#print axioms Tristar3.hub9_zyxxxzzxx
#print axioms Tristar3.hub9_zyyxxxzxx
#print axioms Tristar3.hub9_zyyyxxxxx
#print axioms Tristar3.hub9_zzxxxyzzz
#print axioms Tristar3.hub9_zzxxxzzzx
#print axioms Tristar3.hub9_zzxxzzzyx
#print axioms Tristar3.hub9_zzxzzzyyx
#print axioms Tristar3.hub9_zzyxxxzzx
#print axioms Tristar3.hub9_zzyyxxxzx
#print axioms Tristar3.hub9_zzyyyxxxx
#print axioms Tristar3.hub9_zzzxxxzzz
#print axioms Tristar3.hub9_zzzxxzzzy
#print axioms Tristar3.hub9_zzzxzzzyy
#print axioms Tristar3.hub9_zzzyxxxzz
#print axioms Tristar3.hub9_zzzyyxxxz
#print axioms Tristar3.hub9_zzzyyyxxx
#print axioms Tristar3.hub9_zzzzyyyxx
#print axioms Tristar3.hub9_zzzzzyyyx
#print axioms Tristar3.hub9_zzzzzzyyy
#print axioms Tristar3.hub9_xxxxxxzzz
#print axioms Tristar3.hub9_xxxxxzzzy
#print axioms Tristar3.hub9_xxxxzzzyy
#print axioms Tristar3.hub9_xxxyxxxzz
#print axioms Tristar3.hub9_xxxyyxxxz
#print axioms Tristar3.hub9_xxxyyyxxx
#print axioms Tristar3.hub9_xxxzyyyxx
#print axioms Tristar3.hub9_xxxzzyyyx
#print axioms Tristar3.hub9_xxxzzzyyy
#print axioms Tristar3.hub9_xxyxxxzzy
#print axioms Tristar3.hub9_xxyyxxxzy
#print axioms Tristar3.hub9_xxyyyxxxy
#print axioms Tristar3.hub9_xxyyyzxxx
#print axioms Tristar3.hub9_xxzyyyxxy
#print axioms Tristar3.hub9_xxzzyyyxy
#print axioms Tristar3.hub9_xxzzzyyyy
#print axioms Tristar3.hub9_xyxxxzzyy
#print axioms Tristar3.hub9_xyyxxxzyy
#print axioms Tristar3.hub9_xyyyxxxyy
#print axioms Tristar3.hub9_xyyyzxxxy
#print axioms Tristar3.hub9_xyyyzzxxx
#print axioms Tristar3.hub9_xzyyyxxyy
#print axioms Tristar3.hub9_xzzyyyxyy
#print axioms Tristar3.hub9_xzzzyyyyy
#print axioms Tristar3.hub9_yxxxyyyxx
#print axioms Tristar3.hub9_yxxxzyyyx
#print axioms Tristar3.hub9_yxxxzzyyy
#print axioms Tristar3.hub9_yxxyyyzxx
#print axioms Tristar3.hub9_yxyyyzzxx
#print axioms Tristar3.hub9_yyxxxyyyx
#print axioms Tristar3.hub9_yyxxxzyyy
#print axioms Tristar3.hub9_yyxxyyyzx
#print axioms Tristar3.hub9_yyxyyyzzx
#print axioms Tristar3.hub9_yyyxxxyyy
#print axioms Tristar3.hub9_yyyxxyyyz
#print axioms Tristar3.hub9_yyyxyyyzz
#print axioms Tristar3.hub9_yyyyyyzzz
#print axioms Tristar3.hub9_yyyyyzzzx
#print axioms Tristar3.hub9_yyyyzzzxx
#print axioms Tristar3.hub9_yyyzxxxyy
#print axioms Tristar3.hub9_yyyzzxxxy
#print axioms Tristar3.hub9_yyyzzzxxx
#print axioms Tristar3.hub9_yyzxxxyyx
#print axioms Tristar3.hub9_yyzzxxxyx
#print axioms Tristar3.hub9_yyzzzxxxx
#print axioms Tristar3.hub9_yzxxxyyxx
#print axioms Tristar3.hub9_yzzxxxyxx
#print axioms Tristar3.hub9_yzzzxxxxx
#print axioms Tristar3.hub9_zxxxxxxzz
#print axioms Tristar3.hub9_zxxxyxxxz
#print axioms Tristar3.hub9_zxxxyyxxx
#print axioms Tristar3.hub9_zyyyxxyyy
#print axioms Tristar3.hub9_zyyyxyyyz
#print axioms Tristar3.hub9_zyyyyyyzz
#print axioms Tristar3.hub9_zzxxxxxxz
#print axioms Tristar3.hub9_zzxxxyxxx
#print axioms Tristar3.hub9_zzyyyxyyy
#print axioms Tristar3.hub9_zzyyyyyyz
#print axioms Tristar3.hub9_zzzxxxxxx
#print axioms Tristar3.hub9_zzzyyyyyy
#print axioms Tristar3.p2_xxxxxxyyyyyy
#print axioms Tristar3.p2_xxxxxxzzzzzz
#print axioms Tristar3.p2_xxxyyyxxxzzz
#print axioms Tristar3.p2_xxxyyyyyyxxx
#print axioms Tristar3.p2_xxxyyyzzzyyy
#print axioms Tristar3.p2_xxxzzzxxxyyy
#print axioms Tristar3.p2_xxxzzzyyyzzz
#print axioms Tristar3.p2_xxxzzzzzzxxx
#print axioms Tristar3.p2_xxyxxzzzyzzx
#print axioms Tristar3.p2_xxyxzzzyyzzx
#print axioms Tristar3.p2_xxyyxxxzzzzx
#print axioms Tristar3.p2_xxyyyxxxzzzx
#print axioms Tristar3.p2_xxyyyzxxzzzy
#print axioms Tristar3.p2_xxyyyzxzzzyy
#print axioms Tristar3.p2_xxyyyzyxxxzz
#print axioms Tristar3.p2_xxyyyzyyxxxz
#print axioms Tristar3.p2_xxyyyzzyyyxx
#print axioms Tristar3.p2_xxyyyzzzyyyx
#print axioms Tristar3.p2_xxyyzyyyxxzx
#print axioms Tristar3.p2_xxyzyyyxxzzx
#print axioms Tristar3.p2_xxyzzyyyxzzx
#print axioms Tristar3.p2_xxzxxyyyzyyx
#print axioms Tristar3.p2_xxzxyyyzzyyx
#print axioms Tristar3.p2_xxzyyzzzxyyx
#print axioms Tristar3.p2_xxzyzzzxxyyx
#print axioms Tristar3.p2_xxzzxxxyyyyx
#print axioms Tristar3.p2_xxzzyzzzxxyx
#print axioms Tristar3.p2_xxzzzxxxyyyx
#print axioms Tristar3.p2_xxzzzyxxyyyz
#print axioms Tristar3.p2_xxzzzyxyyyzz
#print axioms Tristar3.p2_xxzzzyyyzzzx
#print axioms Tristar3.p2_xxzzzyyzzzxx
#print axioms Tristar3.p2_xxzzzyzxxxyy
#print axioms Tristar3.p2_xxzzzyzzxxxy
#print axioms Tristar3.p2_xyxxxzzyzzzx
#print axioms Tristar3.p2_xyxxzzzyzzxx
#print axioms Tristar3.p2_xyyxxzzzyzxx
#print axioms Tristar3.p2_xyyxzzzyyzxx
#print axioms Tristar3.p2_xyyyxxxzzzxx
#print axioms Tristar3.p2_xyyyyxxxzzxx
#print axioms Tristar3.p2_xyyyzyyxxxzx
#print axioms Tristar3.p2_xyyyzzxxzzzy
#print axioms Tristar3.p2_xyyyzzxzzzyy
#print axioms Tristar3.p2_xyyyzzyxxxzz
#print axioms Tristar3.p2_xyyyzzyyxxxz
#print axioms Tristar3.p2_xyyyzzzyyyxx
#print axioms Tristar3.p2_xyyyzzzzyyyx
#print axioms Tristar3.p2_xyyzyyyxxzxx
#print axioms Tristar3.p2_xyyzzyyyxzxx
#print axioms Tristar3.p2_xzxxxyyzyyyx
#print axioms Tristar3.p2_xzxxyyyzyyxx
#print axioms Tristar3.p2_xzzxxyyyzyxx
#print axioms Tristar3.p2_xzzxyyyzzyxx
#print axioms Tristar3.p2_xzzyyzzzxyxx
#print axioms Tristar3.p2_xzzyzzzxxyxx
#print axioms Tristar3.p2_xzzzxxxyyyxx
#print axioms Tristar3.p2_xzzzyyxxyyyz
#print axioms Tristar3.p2_xzzzyyxyyyzz
#print axioms Tristar3.p2_xzzzyyyyzzzx
#print axioms Tristar3.p2_xzzzyyyzzzxx
#print axioms Tristar3.p2_xzzzyyzxxxyy
#print axioms Tristar3.p2_xzzzyyzzxxxy
#print axioms Tristar3.p2_xzzzyzzxxxyx
#print axioms Tristar3.p2_xzzzzxxxyyxx
#print axioms Tristar3.p2_yxxxxyyyzzyy
#print axioms Tristar3.p2_yxxxyyyzzzyy
#print axioms Tristar3.p2_yxxxzxxyyyzy
#print axioms Tristar3.p2_yxxxzzxxyyyz
#print axioms Tristar3.p2_yxxxzzxyyyzz
#print axioms Tristar3.p2_yxxxzzyyzzzx
#print axioms Tristar3.p2_yxxxzzyzzzxx
#print axioms Tristar3.p2_yxxxzzzxxxyy
#print axioms Tristar3.p2_yxxxzzzzxxxy
#print axioms Tristar3.p2_yxxyyzzzxzyy
#print axioms Tristar3.p2_yxxyzzzxxzyy
#print axioms Tristar3.p2_yxxzxxxyyzyy
#print axioms Tristar3.p2_yxxzzxxxyzyy
#print axioms Tristar3.p2_yxyyyzzxzzzy
#print axioms Tristar3.p2_yxyyzzzxzzyy
#print axioms Tristar3.p2_yyxxxyyyzzzy
#print axioms Tristar3.p2_yyxxxzxxyyyz
#print axioms Tristar3.p2_yyxxxzxyyyzz
#print axioms Tristar3.p2_yyxxxzyyzzzx
#print axioms Tristar3.p2_yyxxxzyzzzxx
#print axioms Tristar3.p2_yyxxxzzxxxyy
#print axioms Tristar3.p2_yyxxxzzzxxxy
#print axioms Tristar3.p2_yyxxyyyzzzzy
#print axioms Tristar3.p2_yyxxzxxxyyzy
#print axioms Tristar3.p2_yyxyyzzzxzzy
#print axioms Tristar3.p2_yyxyzzzxxzzy
#print axioms Tristar3.p2_yyxzxxxyyzzy
#print axioms Tristar3.p2_yyxzzxxxyzzy
#print axioms Tristar3.p2_yyyxxxxxxyyy
#print axioms Tristar3.p2_yyyxxxyyyzzz
#print axioms Tristar3.p2_yyyxxxzzzxxx
#print axioms Tristar3.p2_yyyyyyxxxxxx
#print axioms Tristar3.p2_yyyyyyyyyyyy
#print axioms Tristar3.p2_yyyyyyzzzzzz
#print axioms Tristar3.p2_yyyzzzxxxzzz
#print axioms Tristar3.p2_yyyzzzyyyxxx
#print axioms Tristar3.p2_yyyzzzzzzyyy
#print axioms Tristar3.p2_yyzxxzzzyxxy
#print axioms Tristar3.p2_yyzxzzzyyxxy
#print axioms Tristar3.p2_yyzyxxxzzxxy
#print axioms Tristar3.p2_yyzyyxxxzxxy
#print axioms Tristar3.p2_yyzzxzzzyyxy
#print axioms Tristar3.p2_yyzzyyyxxxxy
#print axioms Tristar3.p2_yyzzzxxxzzzy
#print axioms Tristar3.p2_yyzzzxxzzzyy
#print axioms Tristar3.p2_yyzzzxyxxxzz
#print axioms Tristar3.p2_yyzzzxyyxxxz
#print axioms Tristar3.p2_yyzzzxzyyyxx
#print axioms Tristar3.p2_yyzzzxzzyyyx
#print axioms Tristar3.p2_yyzzzyyyxxxy
#print axioms Tristar3.p2_yzyyxxxzxxyy
#print axioms Tristar3.p2_yzyyyxxzxxxy
#print axioms Tristar3.p2_yzzxxzzzyxyy
#print axioms Tristar3.p2_yzzxzzzyyxyy
#print axioms Tristar3.p2_yzzyxxxzzxyy
#print axioms Tristar3.p2_yzzyyxxxzxyy
#print axioms Tristar3.p2_yzzzxxxxzzzy
#print axioms Tristar3.p2_yzzzxxxzzzyy
#print axioms Tristar3.p2_yzzzxxyxxxzz
#print axioms Tristar3.p2_yzzzxxyyxxxz
#print axioms Tristar3.p2_yzzzxxzyyyxx
#print axioms Tristar3.p2_yzzzxxzzyyyx
#print axioms Tristar3.p2_yzzzxzzyyyxy
#print axioms Tristar3.p2_yzzzyyyxxxyy
#print axioms Tristar3.p2_yzzzzyyyxxyy
#print axioms Tristar3.p2_zxxxxzzzyyzz
#print axioms Tristar3.p2_zxxxyxxzzzyz
#print axioms Tristar3.p2_zxxxyyxxzzzy
#print axioms Tristar3.p2_zxxxyyxzzzyy
#print axioms Tristar3.p2_zxxxyyyxxxzz
#print axioms Tristar3.p2_zxxxyyyyxxxz
#print axioms Tristar3.p2_zxxxyyzyyyxx
#print axioms Tristar3.p2_zxxxyyzzyyyx
#print axioms Tristar3.p2_zxxxzzzyyyzz
#print axioms Tristar3.p2_zxxyxxxzzyzz
#print axioms Tristar3.p2_zxxyyxxxzyzz
#print axioms Tristar3.p2_zxxzyyyxxyzz
#print axioms Tristar3.p2_zxxzzyyyxyzz
#print axioms Tristar3.p2_zxzzyyyxyyzz
#print axioms Tristar3.p2_zxzzzyyxyyyz
#print axioms Tristar3.p2_zyyxxyyyzxzz
#print axioms Tristar3.p2_zyyxyyyzzxzz
#print axioms Tristar3.p2_zyyyxxxxyyyz
#print axioms Tristar3.p2_zyyyxxxyyyzz
#print axioms Tristar3.p2_zyyyxxyyzzzx
#print axioms Tristar3.p2_zyyyxxyzzzxx
#print axioms Tristar3.p2_zyyyxxzxxxyy
#print axioms Tristar3.p2_zyyyxxzzxxxy
#print axioms Tristar3.p2_zyyyxyyzzzxz
#print axioms Tristar3.p2_zyyyyzzzxxzz
#print axioms Tristar3.p2_zyyyzzzxxxzz
#print axioms Tristar3.p2_zyyzxxxyyxzz
#print axioms Tristar3.p2_zyyzzxxxyxzz
#print axioms Tristar3.p2_zyzzxxxyxxzz
#print axioms Tristar3.p2_zyzzzxxyxxxz
#print axioms Tristar3.p2_zzxxxyxxzzzy
#print axioms Tristar3.p2_zzxxxyxzzzyy
#print axioms Tristar3.p2_zzxxxyyxxxzz
#print axioms Tristar3.p2_zzxxxyyyxxxz
#print axioms Tristar3.p2_zzxxxyzyyyxx
#print axioms Tristar3.p2_zzxxxyzzyyyx
#print axioms Tristar3.p2_zzxxxzzzyyyz
#print axioms Tristar3.p2_zzxxyxxxzzyz
#print axioms Tristar3.p2_zzxxzzzyyyyz
#print axioms Tristar3.p2_zzxyxxxzzyyz
#print axioms Tristar3.p2_zzxyyxxxzyyz
#print axioms Tristar3.p2_zzxzyyyxxyyz
#print axioms Tristar3.p2_zzxzzyyyxyyz
#print axioms Tristar3.p2_zzyxxyyyzxxz
#print axioms Tristar3.p2_zzyxyyyzzxxz
#print axioms Tristar3.p2_zzyyxyyyzzxz
#print axioms Tristar3.p2_zzyyyxxxyyyz
#print axioms Tristar3.p2_zzyyyxxyyyzz
#print axioms Tristar3.p2_zzyyyxyyzzzx
#print axioms Tristar3.p2_zzyyyxyzzzxx
#print axioms Tristar3.p2_zzyyyxzxxxyy
#print axioms Tristar3.p2_zzyyyxzzxxxy
#print axioms Tristar3.p2_zzyyyzzzxxxz
#print axioms Tristar3.p2_zzyyzzzxxxxz
#print axioms Tristar3.p2_zzyzxxxyyxxz
#print axioms Tristar3.p2_zzyzzxxxyxxz
#print axioms Tristar3.p2_zzzxxxxxxzzz
#print axioms Tristar3.p2_zzzxxxyyyxxx
#print axioms Tristar3.p2_zzzxxxzzzyyy
#print axioms Tristar3.p2_zzzyyyxxxyyy
#print axioms Tristar3.p2_zzzyyyyyyzzz
#print axioms Tristar3.p2_zzzyyyzzzxxx
#print axioms Tristar3.p2_zzzzzzxxxxxx
#print axioms Tristar3.p2_zzzzzzyyyyyy
#print axioms Tristar3.p2_zzzzzzzzzzzz
