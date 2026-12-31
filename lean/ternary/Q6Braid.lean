module

prelude
public import Q6

/-!
# The braid and the trefoil relations hold in the cube law, closed ties

Closed ties in every context (a word `W` after an even count of letters, two words `P W` after an odd one), each written
as its own chain of cube steps and square steps. The square and its links are theorems of `Q6`. Every statement here
holds at every `R` that holds the rules it names, which are in `Prelude3`: assumed, not derived from the act or the
prelude's text. The proofs of the braid ties and of `trefoil_half` take six front clauses each, nested at letters
(`braid_yz` and `braid_zx` read `braid_xy` at relabellings of the letters): no cube step behind a word, no pull-back and
no square. That of `trefoil_centre` also takes the square in front of a word once (`tie_SF_y_x`), and that of
`trefoil_mirror` the square behind a word once (`tie_SB_y_x`); neither takes a cube step behind a word.

* **The braid relation**: `aaa.bbb.aaa ~ bbb.aaa.bbb` for the three pairs of cubes. Each side is also tied to the ninth
  power of the third letter in `Q6Hub` (`xxx.yyy.xxx ~ z^9`); here the two sides are tied by a chain of their own.
  The cubes crossing, `aaa.bbb ~ ccc.aaa`, follow from `Q6Rows` already (its hub classes at count 6, those of `T` and
  `T'`).
* **The trefoil relation**: with the half twist `d = xxx.yyy.xxx` and the turn `T = xxx.yyy`, `d.d ~ T.T.T`, the
  relation `u^2 = v^3` of the trefoil group with `u = d` and `v = T`; and `d.d ~ x^18`, both at the centre three times
  (`T.T.T ~ x^18` is `turn_cubed_P` of `Q6Rows`). The mirror turn `T' = yyy.xxx` three times is `x^18` too.

What these ties say, and no more: the relation of the Artin group of type A2 (the braid group of three strands) holds
among the cubes of Q6. The trefoil group is the same group, presented by `u = aba` and `v = ab`, so `d.d ~ T.T.T` is the
image of a relation that already holds there; what Q6 adds is that both are the centre three times. Q6 does not present
A2. The braid monoid of three strands, its two generators sent to `xxx` and `yyy`, maps onto the monoid that the two
cubes generate in Q6, and that image is a proper quotient: there the two squares are tied (`xxx.xxx ~ yyy.yyy`, the
shared square), while in the braid monoid no relation applies to the square of a generator, so it is alone in its
class, and in the braid group the two squares are apart too. Those are separations, read outside the kernel
(`tests/braid.py`), not here. The levels of the rows of three (the cubes, the nine, the nine', the
palindromes) are a reading of the rows, also read outside the kernel (`tests/braid.py`), not theorems.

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

/-! ## The braid relation of three strands holds among the cubes -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- `xxx.yyy.xxx ~ yyy.xxx.yyy`: the braid relation at the cubes `xxx` and `yyy`, by six front clauses nested at
letters -/
theorem braid_xy (P W : Word) :
    R (tri x x (tri x y (tri y y (tri x x (tri x P W)))))
      (tri y y (tri y x (tri x x (tri y y (tri y P W))))) :=
  tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_N23_x y x (tri x y P) W) (tie_meet (tie_cong (tie_refl y) (tie_F_zxxx P) (tie_refl W)) (tie_N23_x y z (tri x x P) W)))) (tie_meet (tie_N23_y y y x (tri x (tri x y P) W)) (tie_refl (tri y (tri y y x) (tri x (tri x y P) W))))) (tie_meet (tie_F_xyyy (tri x (tri x x P) W)) (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_N23_x x x P W)))))) (tie_meet (tie_meet (tie_N23_y x y (tri y z x) (tri x x (tri y P W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_N23_y x x P W)) (tie_N23_y x x (tri y y x) (tri x (tri x y P) W)))) (tie_meet (tie_meet (tie_F_xyyy (tri x (tri x x y) (tri y P W))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_F_zxxx (tri y P W)) (tie_refl (tri z x (tri x x (tri y P W))))) (tie_meet (tie_N23_x x x y (tri y P W)) (tie_refl (tri x (tri x x y) (tri y P W)))))) (tie_meet (tie_N23_z y y x (tri x x (tri y P W))) (tie_refl (tri y (tri y z x) (tri x x (tri y P W)))))))) (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x y x (tri x y y) (tri y P W)) (tie_meet (tie_cong (tie_refl y) (tie_F_zxxx y) (tie_refl (tri y P W))) (tie_N23_x y z (tri x x y) (tri y P W)))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_y x x y (tri y P W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `yyy.zzz.yyy ~ zzz.yyy.zzz`: `braid_xy` read at the relabelling `swap_xz` (`x` read as `z`, `z` as `x`), its two
sides exchanged (`tie_back`) -/
theorem braid_yz (P W : Word) :
    R (tri y y (tri y z (tri z z (tri y y (tri y P W)))))
      (tri z z (tri z y (tri y y (tri z z (tri z P W))))) :=
  tie_back tie_refl tie_meet (braid_xy (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_zyyy P W)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `zzz.xxx.zzz ~ xxx.zzz.xxx`: `braid_yz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as
`x`), one application -/
theorem braid_zx (P W : Word) :
    R (tri z z (tri z x (tri x x (tri z z (tri z P W)))))
      (tri x x (tri x z (tri z z (tri x x (tri x P W))))) :=
  braid_yz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_N23_x tie_F_xzzz tie_F_yxxx P W

/-! ## The trefoil relation holds: the half twist twice is the turn three times, the centre three times -/

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy in
/-- the half twist `d = xxx.yyy.xxx` twice is the turn `T = xxx.yyy` three times: `d.d ~ T.T.T`, by six front clauses
nested at letters -/
theorem trefoil_half (W : Word) :
    R (tri x x (tri x y (tri y y (tri x x (tri x x (tri x x (tri y y (tri y x (tri x x W)))))))))
      (tri x x (tri x y (tri y y (tri x x (tri x y (tri y y (tri x x (tri x y (tri y y W))))))))) :=
  tie_cong (tie_refl x) (tie_refl x) (tie_cong (tie_refl x) (tie_refl y) (tie_cong (tie_refl y) (tie_refl y) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_meet (tie_N23_y x y (tri y z x) (tri x x W)) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl (tri x x W))) (tie_N23_y x x (tri y y x) (tri x x W)))) (tie_meet (tie_meet (tie_F_xyyy (tri x x (tri x y W))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_F_zxxx W)) (tie_meet (tie_N23_z y y x (tri x x W)) (tie_refl (tri y (tri y z x) (tri x x W))))))) (tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_meet (tie_N23_x y x (tri x y y) W) (tie_meet (tie_cong (tie_refl y) (tie_F_zxxx y) (tie_refl W)) (tie_N23_x y z (tri x x y) W))) (tie_cong (tie_refl y) (tie_refl x) (tie_N23_y x x y W))) (tie_cong (tie_refl y) (tie_refl z) (tie_N23_x x x y W)))) (tie_meet (tie_N23_y y y x (tri x x (tri y y W))) (tie_refl (tri y (tri y y x) (tri x x (tri y y W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_y y y x (tri x x W))))) (tie_meet (tie_meet (tie_N23_y x y (tri y z x) (tri x x (tri y y W))) (tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl (tri x x (tri y y W)))) (tie_N23_y x x (tri y y x) (tri x x (tri y y W))))) (tie_cong (tie_refl x) (tie_refl y) (tie_meet (tie_meet (tie_N23_z y y x (tri x x (tri y y W))) (tie_refl (tri y (tri y z x) (tri x x (tri y y W))))) (tie_cong (tie_refl y)
    (tie_refl y) (tie_F_zxxx (tri y y W))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z in
/-- and the centre three times: `d.d ~ x^18` -/
theorem trefoil_centre (W : Word) :
    R (tri x x (tri x y (tri y y (tri x x (tri x x (tri x x (tri y y (tri y x (tri x x W)))))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W))))))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x x) (tri x x (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl y) (tie_F_yxxx x) (tie_refl (tri x x (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x y x (tri x z x) (tri x x (tri y y (tri y x (tri x x W)))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x x (tri x x (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push
  tie_refl tie_cong (tie_F_yxxx (tri z x (tri x x (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z x (tri x x (tri y y (tri y x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x z) (tri z x (tri x x (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_F_yxxx z) (tie_refl (tri z x (tri x x (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_N23_x x x (tri x z z) (tri z x (tri x x (tri y y (tri y x (tri x x W)))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_z x x z (tri z x (tri x x (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y (tri y x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push
  tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x z x (tri x y y) (tri y y (tri y x (tri x x W)))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_y x x y (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_zxxx (tri y y (tri y y (tri y x (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x W)))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y (tri y y x) (tri x x W))))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y (tri y y (tri y y x)) (tri x x W)))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_cong (tie_refl x) (tie_SF_y_x tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z x) (tie_refl (tri x x W)))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x (tri x x x)) (tri
  x x W))))))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x x) (tri x x W))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x (tri x x W))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_z in
/-- the mirror turn `T' = yyy.xxx` three times is the centre three times: `T'.T'.T' ~ x^18` -/
theorem trefoil_mirror (W : Word) :
    R (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x W)))))))))
      (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x W))))))))) :=
  tie_meet (tie_cong (tie_refl y) (tie_refl y) (tie_meet (tie_meet (tie_N23_x x x z (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x W))))))) (tie_refl (tri x (tri x x z) (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x W))))))))) (tie_meet (tie_F_yxxx (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x W))))))) (tie_refl (tri y x (tri x x (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x W)))))))))))) (tie_meet (tie_meet (tie_F_yxxx (tri z z (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x W)))))))) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x W)))))))) (tie_meet (tie_N23_x y x (tri x z z) (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x W))))))) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x W)))))))) (tie_N23_x y y (tri x x z) (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x W))))))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z y (tri y x (tri x x (tri y y (tri y x (tri x x W))))))) (tie_meet (tie_N23_z x z (tri z y y) (tri y x (tri x x (tri y y (tri y x (tri x x W)))))) (tie_meet (tie_meet (tie_N23_z x x (tri z z y) (tri y x (tri x x (tri y y (tri y x (tri x x W)))))) (tie_cong (tie_refl x) (tie_F_xzzz y) (tie_refl (tri y x (tri x x (tri y y (tri y x (tri x x W)))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet
    (tie_N23_z z z y (tri y x (tri x x (tri y y (tri y x (tri x x W)))))) (tie_refl (tri z (tri z z y) (tri y x (tri x x (tri y y (tri y x (tri x x W)))))))) (tie_meet (tie_F_xzzz (tri y x (tri x x (tri y y (tri y x (tri x x W)))))) (tie_meet (tie_cong (tie_refl x) (tie_refl z) (tie_N23_y z z x (tri x x (tri y y (tri y x (tri x x W)))))) (tie_meet (tie_N23_z x z (tri z y x) (tri x x (tri y y (tri y x (tri x x W))))) (tie_meet (tie_meet (tie_N23_z x x (tri z z x) (tri x x (tri y y (tri y x (tri x x W))))) (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl (tri x x (tri y y (tri y x (tri x x W))))))) (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_meet (tie_N23_z z z x (tri x x (tri y y (tri y x (tri x x W))))) (tie_refl (tri z (tri z z x) (tri x x (tri y y (tri y x (tri x x W))))))) (tie_meet (tie_cong (tie_refl z) (tie_refl z) (tie_meet (tie_meet (tie_N23_x x x y (tri y y (tri y x (tri x x W)))) (tie_refl (tri x (tri x x y) (tri y y (tri y x (tri x x W)))))) (tie_meet (tie_F_zxxx (tri y y (tri y x (tri x x W)))) (tie_refl (tri z x (tri x x (tri y y (tri y x (tri x x W))))))))) (tie_meet (tie_meet (tie_F_zxxx (tri y y (tri y y (tri y x (tri x x W))))) (tie_meet (tie_cong (tie_refl z) (tie_refl x) (tie_N23_y x x y (tri y y (tri y x (tri x x W))))) (tie_meet (tie_N23_x z x (tri x y y) (tri y y (tri y x (tri x x W)))) (tie_meet (tie_cong (tie_refl z) (tie_F_zxxx y) (tie_refl (tri y y (tri y x (tri x x W))))) (tie_N23_x z z (tri x x y) (tri y y (tri y x (tri x x W))))))))
    (tie_cong (tie_refl x) (tie_refl x) (tie_meet (tie_N23_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N12_y x y y (tri y y (tri y x (tri x x W)))) (tie_meet (tie_N23_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N12_y (tri x y y) y y (tri y x (tri x x W))) (tie_meet (tie_N23_y (tri (tri x y y) y y) y x (tri x x W)) (tie_meet (tie_meet (tie_N12_x x x x (tri x x (tri x x (tri x x W)))) (tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N12_x (tri x x x) x x (tri x x (tri x x W))) (tie_meet (tie_N23_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_N12_x (tri (tri x x x) x x) x x (tri x x W)) (tie_meet (tie_cong (tie_SB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z x) (tie_refl x) (tie_refl (tri x x W))) (tie_N12_y (tri (tri x y y) y y) y x (tri x x W)))))))) (tie_N23_x x x x (tri x x (tri x x (tri x x W))))))))))))))))))))))))))

end

end Tristar3

#print axioms Tristar3.braid_xy
#print axioms Tristar3.braid_yz
#print axioms Tristar3.braid_zx
#print axioms Tristar3.trefoil_half
#print axioms Tristar3.trefoil_centre
#print axioms Tristar3.trefoil_mirror
