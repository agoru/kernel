module

prelude
public import NativeNesting

/-!
# The law with both sides' clauses, at a frame

The law J at the frame `(x, y, z)`: the nesting at the three letters, the cube clauses `b.aaa ~ aaa.c` and the
clauses `a.bbb ~ ccc.a` of its twin, each in front of every word, and the pulls along a doubled letter in front and behind. J is a law of
its own, and each theorem takes its rules as hypotheses. Each of its rules at the frame of the cubes `(xxx, yyy, zzz)` is
a theorem of the cube law there (`NativeCubes`), so each theorem of J holds at that frame.

| theorem | what |
|---|---|
| `J_hub_xy`, `J_hub_yz`, `J_hub_zx` | the squares tied, `aa.W ~ bb.W` in front of every word |
| `hub_TF_<a><bbb>`, `thub_F_<b><aaa>` | the cube law with the squares tied holds the other clauses, and conversely |
| `Jheld_<frame>_<F or B>_<PQ>_<RS>` | `[P Q W] ~ [R S W]` in front of every word (F) or `[W P Q] ~ [W R S]` behind it (B), at the letters (`letter`), at the loads `xxz`, `yyx`, `zzy` (`merge`) and at `xxy`, `zzx`, `yyz` (`mirror`): 54 |
| `Jcross_<frame>_<F or B>_<PQ>_<RS>` | J with one more such congruence as a premise ties two letters |

A *fold tie* is a congruence of two contexts, `[P Q w] ~ [R S w]` or `[w P Q] ~ [w R S]`, that the heap identifies,
and a *cross tie* one that it separates. `X`, `Y`, `Z` are the words of the frame named: `x`, `y`, `z` at the
*letters* frame, `xxz`, `yyx`, `zzy` at the *merge* frame and `xxy`, `zzx`, `yyz` at the *mirror* frame. A *hub* is
the tie of two squares, `aa.w ~ bb.w`.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

section J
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

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z in
/-- J: the hub `xx.W ~ yy.W` in front of every word -/
theorem J_hub_xy (W : Word) :
    R (tri x x W)
      (tri y y W) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x W))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z z z (tri z x x) W)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_F_yzzz x))))) (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_z z y (tri z z x) W)) (tie_back tie_refl tie_meet
    (tie_N23_z z z y (tri z (tri z z x) W)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z x W) (tie_back tie_refl tie_meet (tie_F_yzzz W)))
    (tie_trans tie_refl tie_meet (tie_TF_yzzz W) (tie_back tie_refl tie_meet (tie_N23_x x x y W))))) (tie_trans
    tie_refl tie_meet (tie_N23_z z z y (tri x (tri x x y) W)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_x z y (tri x x y) W))))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_TF_yxxx y)) (tie_N23_z z z (tri z y y) W))))) (tie_N23_y z z y W)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x in
/-- J: the hub `yy.W ~ zz.W` in front of every word: `J_hub_xy` at the letters `y` `z` `x` -/
theorem J_hub_yz (W : Word) :
    R (tri y y W)
      (tri z z W) :=
  (J_hub_xy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_N23_x tie_F_zxxx tie_TF_zyyy
    tie_TF_zxxx tie_pbF_x W)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y in
/-- J: the hub `zz.W ~ xx.W` in front of every word: `J_hub_xy` at the letters `z` `x` `y` -/
theorem J_hub_zx (W : Word) :
    R (tri z z W)
      (tri x x W) :=
  (J_hub_xy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_N23_y tie_F_xyyy tie_TF_xzzz
    tie_TF_xyyy tie_pbF_y W)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z in
/-- J holds the fold tie `XX ~ YY` at the letters frame, in front of every word: `J_hub_xy` -/
theorem Jheld_letter_F_XX_YY (W : Word) :
    R (tri x x W)
      (tri y y W) :=
  (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z W)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y in
/-- J holds the fold tie `XX ~ ZZ` at the letters frame, in front of every word: `J_hub_zx` -/
theorem Jheld_letter_F_XX_ZZ (W : Word) :
    R (tri x x W)
      (tri z z W) :=
  (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy
    tie_TF_xyyy tie_TF_xzzz tie_pbF_y W))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x in
/-- J holds the fold tie `YY ~ ZZ` at the letters frame, in front of every word: `J_hub_xy` at the letters `y` `z`
`x` -/
theorem Jheld_letter_F_YY_ZZ (W : Word) :
    R (tri y y W)
      (tri z z W) :=
  (J_hub_xy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_N23_x tie_F_zxxx tie_TF_zyyy
    tie_TF_zxxx tie_pbF_x W)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_yzzz tie_TF_yxxx tie_TF_yzzz
  tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- J holds the fold tie `YX ~ XZ` at the letters frame, in front of every word -/
theorem Jheld_letter_F_YX_XZ (W : Word) :
    R (tri y x W)
      (tri x z W) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z (tri y x W)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_zyyy W)) (tie_TF_zyyy W))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_TF_zxxx tie_TF_zyyy
  tie_pbF_x tie_pbF_y in
/-- J holds the fold tie `YX ~ ZY` at the letters frame, in front of every word -/
theorem Jheld_letter_F_YX_ZY (W : Word) :
    R (tri y x W)
      (tri z y W) :=
  (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy W))
    (tie_back tie_refl tie_meet (tie_N23_y z y y W))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x
    y)) (tie_trans tie_refl tie_meet (tie_N23_z z z y W) (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x (tri z y W)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_pbF_x tie_pbF_y in
/-- J holds the fold tie `XZ ~ ZY` at the letters frame, in front of every word -/
theorem Jheld_letter_F_XZ_ZY (W : Word) :
    R (tri x z W)
      (tri z y W) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx W)) (tie_trans tie_refl tie_meet
    (tie_TF_yxxx W) (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy
    tie_TF_xzzz tie_pbF_y (tri z y W)))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_TF_yxxx tie_TF_yzzz
  tie_TF_zxxx tie_pbF_x tie_pbF_z in
/-- J holds the fold tie `XY ~ YZ` at the letters frame, in front of every word -/
theorem Jheld_letter_F_XY_YZ (W : Word) :
    R (tri x y W)
      (tri y z W) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx W)) (tie_trans tie_refl tie_meet
    (tie_TF_zxxx W) (tie_back tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z (tri y z W))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_TF_xyyy tie_TF_xzzz
  tie_pbF_x tie_pbF_y in
/-- J holds the fold tie `XY ~ ZX` at the letters frame, in front of every word -/
theorem Jheld_letter_F_XY_ZX (W : Word) :
    R (tri x y W)
      (tri z x W) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx W))
    (tie_back tie_refl tie_meet (tie_N23_x z x x W))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy
    tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))) (tie_trans tie_refl tie_meet (tie_N23_z z z x W) (J_hub_zx tie_refl
    tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y (tri z x W))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_pbF_x tie_pbF_y tie_pbF_z in
/-- J holds the fold tie `YZ ~ ZX` at the letters frame, in front of every word -/
theorem Jheld_letter_F_YZ_ZX (W : Word) :
    R (tri y z W)
      (tri z x W) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z (tri y z W)) (tie_back tie_refl tie_meet
    (tie_F_xyyy W))) (tie_trans tie_refl tie_meet (tie_TF_xyyy W) (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y (tri z x W)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx
  tie_TF_yzzz tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `XX ~ YY` at the letters frame, behind every word -/
theorem Jheld_letter_B_XX_YY (W : Word) :
    R (tri W x x)
      (tri W y y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x W x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz
    tie_pbF_z x)) (tie_back tie_refl tie_meet (tie_N12_y W y x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_pbF_y tie_pbB_x in
/-- J holds the fold tie `XX ~ ZZ` at the letters frame, behind every word -/
theorem Jheld_letter_B_XX_ZZ (W : Word) :
    R (tri W x x)
      (tri W z z) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x W x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy
    tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))) (tie_back tie_refl tie_meet (tie_N12_z W z x x)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx
  tie_TF_zyyy tie_pbF_x tie_pbB_x in
/-- J holds the fold tie `YY ~ ZZ` at the letters frame, behind every word -/
theorem Jheld_letter_B_YY_ZZ (W : Word) :
    R (tri W y y)
      (tri W z z) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y W y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy
    tie_pbF_x x)) (tie_back tie_refl tie_meet (tie_N12_z W z x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_pbF_y tie_pbB_x in
/-- J holds the fold tie `YX ~ XZ` at the letters frame, behind every word -/
theorem Jheld_letter_B_YX_XZ (W : Word) :
    R (tri W y x)
      (tri W x z) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri W y x) x x x) (tie_N12_x W y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yxxx x) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x z x)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y
    z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x z z x) (Nesting.at3 tie_refl
    tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz
    tie_pbF_y x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z x x)) (tie_back tie_refl
    tie_meet (tie_N12_x x z x x)))))) (tie_back tie_refl tie_meet (tie_N12_x W (tri x z x) x x))))) (tie_back tie_refl
    tie_meet (tie_N12_z W x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_yzzz tie_TF_yxxx
  tie_TF_yzzz tie_TF_zyyy tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `YX ~ ZY` at the letters frame, behind every word -/
theorem Jheld_letter_B_YX_ZY (W : Word) :
    R (tri W y x)
      (tri W z y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri W y x) x x x) (tie_N12_x W y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yxxx x) (tie_back tie_refl tie_meet
    (tie_TF_zyyy x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z
    x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x x)) (tie_back tie_refl tie_meet
    (tie_N12_x z y x x)))))) (tie_back tie_refl tie_meet (tie_N12_x W (tri z y x) x x))))) (tie_back tie_refl tie_meet
    (tie_N12_y W z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_F_xzzz tie_F_yzzz tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y
  tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `XZ ~ ZY` at the letters frame, behind every word -/
theorem Jheld_letter_B_XZ_ZY (W : Word) :
    R (tri W x z)
      (tri W z y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri W x z) x x x) (tie_N12_z W x (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))) (tie_F_xzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z z z y x)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl
    tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x y))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y y x) (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx
    tie_TF_yzzz tie_pbF_z x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x x))
    (tie_back tie_refl tie_meet (tie_N12_x z y x x)))))) (tie_back tie_refl tie_meet (tie_N12_x W (tri z y x) x x)))))
    (tie_back tie_refl tie_meet (tie_N12_y W z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_F_yzzz tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbF_z
  tie_pbB_x in
/-- J holds the fold tie `XY ~ YZ` at the letters frame, behind every word -/
theorem Jheld_letter_B_XY_YZ (W : Word) :
    R (tri W x y)
      (tri W y z) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri W x y) x x x) (tie_N12_y W x (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx
    tie_TF_yzzz tie_pbF_z x)) (tie_F_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y
    z x)) (Nesting.at2 tie_refl tie_cong (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y z z
    x) (Nesting.at3 tie_refl tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy
    tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z x
    x)) (tie_back tie_refl tie_meet (tie_N12_x y z x x)))))) (tie_back tie_refl tie_meet (tie_N12_x W (tri y z x) x
    x))))) (tie_back tie_refl tie_meet (tie_N12_z W y x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_TF_yxxx
  tie_TF_yzzz tie_TF_zxxx tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `XY ~ ZX` at the letters frame, behind every word -/
theorem Jheld_letter_B_XY_ZX (W : Word) :
    R (tri W x y)
      (tri W z x) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri W x y) x x x) (tie_N12_y W x (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (J_hub_xy
    tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z x))
    (tie_F_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zxxx x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x x x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x))))))
    (tie_back tie_refl tie_meet (tie_N12_x W (tri z x x) x x))))) (tie_back tie_refl tie_meet (tie_N12_x W z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_TF_xyyy
  tie_TF_xzzz tie_pbF_y tie_pbB_x in
/-- J holds the fold tie `YZ ~ ZX` at the letters frame, behind every word -/
theorem Jheld_letter_B_YZ_ZX (W : Word) :
    R (tri W y z)
      (tri W z x) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri W y z) x x x) (tie_N12_z W y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy
    tie_TF_xzzz tie_pbF_y x))) (tie_F_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z
    x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)) (tie_back tie_refl tie_meet (tie_N12_x z x x
    x)))))) (tie_back tie_refl tie_meet (tie_N12_x W (tri z x x) x x))))) (tie_back tie_refl tie_meet (tie_N12_x W z x
    x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_TF_xyyy
  tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_y tie_pbF_z in
/-- J holds the fold tie `XX ~ YY` at the merge frame, in front of every word -/
theorem Jheld_merge_F_XX_YY (W : Word) :
    R (tri (tri x x z) (tri x x z) W)
      (tri (tri y y x) (tri y y x) W) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz
    tie_pbF_z z)) (tie_N12_z y y (tri x x z) W)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz
    tie_pbF_y z))) (tie_back tie_refl tie_meet (tie_N23_z y z z z))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy
    tie_TF_xzzz tie_pbF_y z)) (tie_back tie_refl tie_meet (tie_N12_x y x z z))))) (tie_N23_z y (tri y x x) z W)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y y x (tri z z
    W))) (Nesting.at3 tie_refl tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy
    tie_TF_xyyy tie_TF_xzzz tie_pbF_y W))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y
    y x) x x W)) (Nesting.at2 tie_refl tie_cong (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z x)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y in
/-- J holds the fold tie `XX ~ ZZ` at the merge frame, in front of every word: `Jheld_merge_F_XX_YY` at the letters
`z` `x` `y` -/
theorem Jheld_merge_F_XX_ZZ (W : Word) :
    R (tri (tri x x z) (tri x x z) W)
      (tri (tri z z y) (tri z z y) W) :=
  (tie_back tie_refl tie_meet (Jheld_merge_F_XX_YY (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z
    tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy tie_TF_zxxx tie_TF_zyyy tie_TF_xzzz tie_TF_xyyy
    tie_pbF_x tie_pbF_y W))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_TF_yxxx
  tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- J holds the fold tie `YY ~ ZZ` at the merge frame, in front of every word: `Jheld_merge_F_XX_YY` at the letters
`y` `z` `x` -/
theorem Jheld_merge_F_YY_ZZ (W : Word) :
    R (tri (tri y y x) (tri y y x) W)
      (tri (tri z z y) (tri z z y) W) :=
  (Jheld_merge_F_XX_YY (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_z
    tie_N23_x tie_F_yzzz tie_F_zxxx tie_TF_yzzz tie_TF_yxxx tie_TF_zyyy tie_TF_zxxx tie_pbF_z tie_pbF_x W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- J holds the fold tie `YX ~ XZ` at the merge frame, in front of every word -/
theorem Jheld_merge_F_YX_XZ (W : Word) :
    R (tri (tri y y x) (tri x x z) W)
      (tri (tri x x z) (tri z z y) W) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y y (tri x x z) W)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_yxxx z) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x x z z)) (tie_back tie_refl tie_meet (tie_N12_x x x z z)))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z y (tri x x x) z W)) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x x z) (tie_trans tie_refl tie_meet (tie_F_yxxx z)
    (tie_back tie_refl tie_meet (tie_N23_x x x z z))))) (tie_N12_z x (tri x x z) z W)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_z x (tri x x z) z W) (tie_trans tie_refl tie_meet (tie_N23_x x x z (tri z z
    W)) (Nesting.at3 tie_refl tie_cong (tie_F_xzzz W)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x x z (tri z y W))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x x z (tri z y
    W))) (tie_back tie_refl tie_meet (tie_N23_z (tri x x z) z y W))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zyyy in
/-- J holds the fold tie `YX ~ ZY` at the merge frame, in front of every word: `Jheld_merge_F_YX_XZ` at the letters
`y` `z` `x` -/
theorem Jheld_merge_F_YX_ZY (W : Word) :
    R (tri (tri y y x) (tri x x z) W)
      (tri (tri z z y) (tri y y x) W) :=
  (tie_back tie_refl tie_meet (Jheld_merge_F_YX_XZ (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N23_y tie_N23_x tie_F_zyyy tie_F_yxxx W))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- J holds the fold tie `XZ ~ ZY` at the merge frame, in front of every word: `Jheld_merge_F_YX_XZ` at the letters
`z` `x` `y` -/
theorem Jheld_merge_F_XZ_ZY (W : Word) :
    R (tri (tri x x z) (tri z z y) W)
      (tri (tri z z y) (tri y y x) W) :=
  (Jheld_merge_F_YX_XZ (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z tie_N23_y
    tie_F_xzzz tie_F_zyyy W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_yzzz
  tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_y tie_pbF_z in
/-- J holds the fold tie `XY ~ YZ` at the merge frame, in front of every word -/
theorem Jheld_merge_F_XY_YZ (W : Word) :
    R (tri (tri x x z) (tri y y x) W)
      (tri (tri y y x) (tri z z y) W) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (J_hub_xy tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z z)) (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz
    tie_TF_yxxx tie_TF_yzzz tie_pbF_z x)))) (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z y y (tri x x
    x) W) (tie_N23_z y y (tri x x x) W))) (tie_back tie_refl tie_meet (tie_N23_y y y y (tri z (tri x x x) W))))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x x W)
    (tie_trans tie_refl tie_meet (tie_F_zxxx W) (tie_back tie_refl tie_meet (tie_N23_x x x y W))))) (tie_trans
    tie_refl tie_meet (tie_N23_y y y y (tri x (tri x x y) W)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x y) W)) (tie_back tie_refl tie_meet (tie_N12_x y y
    (tri x x y) W)))))))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y y)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_TF_xyyy
  tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_pbF_y tie_pbF_z in
/-- J holds the fold tie `XY ~ ZX` at the merge frame, in front of every word -/
theorem Jheld_merge_F_XY_ZX (W : Word) :
    R (tri (tri x x z) (tri y y x) W)
      (tri (tri z z y) (tri x x z) W) :=
  (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_xy tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z x))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y z))) (tie_pbF_y (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z (tri x x
    x) W) (tie_N23_z z z (tri x x x) W))) (tie_back tie_refl tie_meet (tie_N23_z y y z (tri z (tri x x x) W))))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x x W)
    (tie_trans tie_refl tie_meet (tie_TF_zxxx W) (tie_back tie_refl tie_meet (tie_N23_y y y z W))))) (tie_trans
    tie_refl tie_meet (tie_N23_z y y z (tri y (tri y y z) W)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y z) W)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y z z (tri y y z) W)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z
    z))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_yzzz
  tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- J holds the fold tie `YZ ~ ZX` at the merge frame, in front of every word: `Jheld_merge_F_XY_YZ` at the letters
`y` `z` `x` -/
theorem Jheld_merge_F_YZ_ZX (W : Word) :
    R (tri (tri y y x) (tri z z y) W)
      (tri (tri z z y) (tri x x z) W) :=
  (Jheld_merge_F_XY_YZ (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_z
    tie_N23_x tie_F_xyyy tie_F_yzzz tie_F_zxxx tie_TF_yzzz tie_TF_yxxx tie_TF_zyyy tie_TF_zxxx tie_pbF_z tie_pbF_x W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz
  tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_y tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `XX ~ YY` at the merge frame, behind every word -/
theorem Jheld_merge_B_XX_YY (W : Word) :
    R (tri W (tri x x z) (tri x x z))
      (tri W (tri y y x) (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (J_hub_xy tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z z)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y W y z (tri x x z))) (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy
    tie_TF_xzzz tie_pbF_y z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z (tri W y y) z z z)) (Nesting.at2 tie_refl tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y z))) (tie_trans tie_refl tie_meet (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri W y y) (tri
    x x z) x x) (tie_N23_z (tri W y y) (tri x x z) x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x (tri W y y) x z (tri z x x))) (tie_back tie_refl tie_meet (tie_N23_z (tri (tri W y y) x x) z x x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_y W y x x))
    (Nesting.at2 tie_refl tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy
    tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri W
    (tri y y x) x) x x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x W (tri y y x) x x)
    (tie_N23_x W (tri y y x) x x))))))) (Nesting.at3 tie_refl tie_cong (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z x)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J holds the fold tie `XX ~ ZZ` at the merge frame, behind every word -/
theorem Jheld_merge_B_XX_ZZ (W : Word) :
    R (tri W (tri x x z) (tri x x z))
      (tri W (tri z z y) (tri z z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y
    z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z W z z (tri x x z))) (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy
    tie_TF_xyyy tie_TF_xzzz tie_pbF_y z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z (tri W z z) z z z)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x
    z)))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_z (tri W z z) (tri y y z) x x) (tie_N23_z (tri W z z) (tri y y z) x x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri W z z) y z (tri z x x))) (tie_back tie_refl tie_meet
    (tie_N23_z (tri (tri W z z) y y) z x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_N12_z W z y y)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_yz
    tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri W (tri z z y) y) y x x)) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y W (tri z z y) y y) (tie_N23_y W (tri z z y) y y)))))))
    (Nesting.at3 tie_refl tie_cong (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_TF_yxxx
  tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `YY ~ ZZ` at the merge frame, behind every word -/
theorem Jheld_merge_B_YY_ZZ (W : Word) :
    R (tri W (tri y y x) (tri y y x))
      (tri W (tri z z y) (tri z z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y W y x (tri y y x)))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_xy tie_refl
    tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z x))) (tie_back
    tie_refl tie_meet (tie_N23_x (tri W y y) x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y W y (tri x x x) x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz
    tie_pbF_z x)) (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx
    tie_TF_zyyy tie_pbF_x (tri y y x))))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y x)) (tie_back tie_refl tie_meet
    (tie_N12_y z z y x)))) (tie_back tie_refl tie_meet (tie_N12_y W (tri z z y) x x)))) (tie_N12_x (tri W (tri z z y)
    y) x x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (J_hub_xy tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y (tri W (tri z z y) y) y x x)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N12_y W (tri z z y) y y) (tie_N23_y W (tri z z y) y y))))))) (Nesting.at3 tie_refl tie_cong
    (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x
    y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz
  tie_pbB_x in
/-- J holds the fold tie `YX ~ XZ` at the merge frame, behind every word -/
theorem Jheld_merge_B_YX_XZ (W : Word) :
    R (tri W (tri y y x) (tri x x z))
      (tri W (tri x x z) (tri z z y)) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y W y x (tri x x z))) (tie_back tie_refl tie_meet (tie_N23_x (tri W y y) x x z)))) (tie_N12_z (tri W y y)
    (tri x x x) x x)) (tie_trans tie_refl tie_meet (tie_N12_y W y (tri (tri x x x) z x) x) (tie_N23_y W y (tri (tri x
    x x) z x) x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y (tri x x x) x x))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x x z) (tie_trans tie_refl tie_meet
    (tie_F_yxxx z) (tie_back tie_refl tie_meet (tie_N23_x x x z z)))))) (tie_trans tie_refl tie_meet (tie_N12_z x (tri
    x x z) x x) (tie_N23_z x (tri x x z) x x)))) (tie_back tie_refl tie_meet (tie_N23_x W y (tri x x z) (tri z x x))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_yxxx z)) (tie_back tie_refl tie_meet (tie_N12_x
    W x (tri x z z) (tri z x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri W x x) x z (tri z x x))) (tie_back tie_refl tie_meet
    (tie_N23_z (tri (tri W x x) x z) z x x))) (tie_trans tie_refl tie_meet (tie_N12_z (tri W x x) x (tri z z x) x)
    (Nesting.at2 tie_refl tie_cong (tie_F_xzzz x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z (tri W x x) z (tri z y x) x)) (Nesting.at1 tie_refl tie_cong (tie_N12_x W x
    z z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri W (tri x x z) z) z x x))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z W (tri x x z) z y) (tie_N23_z W (tri x x z)
    z y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_F_yxxx tie_F_zyyy tie_pbB_x
  in
/-- J holds the fold tie `YX ~ ZY` at the merge frame, behind every word -/
theorem Jheld_merge_B_YX_ZY (W : Word) :
    R (tri W (tri y y x) (tri x x z))
      (tri W (tri z z y) (tri y y x)) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y W y x (tri x x z)))
    (tie_back tie_refl tie_meet (tie_N23_x (tri W y y) x x z)))) (tie_trans tie_refl tie_meet (tie_N12_z (tri W y y)
    (tri x x x) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x x z x) (tie_trans
    tie_refl tie_meet (tie_N23_x x x z x) (tie_back tie_refl tie_meet (tie_F_yxxx x))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri W y y) y (tri x x x) x)) (tie_trans tie_refl tie_meet
    (tie_N23_x (tri (tri W y y) y x) x x x) (tie_N12_x (tri W y y) y x (tri x x x))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_y W y (tri y x x) (tri x x x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x W (tri y y (tri y x x)) x x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_F_zyyy x)) (tie_back tie_refl tie_meet (tie_N23_y z y y x)))) (tie_N12_x z (tri y y y) x
    x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y x x)
    (tie_trans tie_refl tie_meet (tie_N23_y y y x x) (tie_back tie_refl tie_meet (tie_F_zyyy x))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z z (tri y y x) x)) (tie_N23_y (tri z z y) y x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y W (tri z z y) (tri y x x) x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri W (tri z z y) y) y x x)) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N12_y W (tri z z y) y x) (tie_N23_y W (tri z z y) y x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz
  tie_pbB_x in
/-- J holds the fold tie `XZ ~ ZY` at the merge frame, behind every word -/
theorem Jheld_merge_B_XZ_ZY (W : Word) :
    R (tri W (tri x x z) (tri z z y))
      (tri W (tri z z y) (tri y y x)) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x W x z (tri z z y))) (tie_back tie_refl tie_meet (tie_N23_z (tri W x x) z z y)))) (tie_N12_y (tri W x x)
    (tri z z z) x x)) (tie_trans tie_refl tie_meet (tie_N12_x W x (tri (tri z z z) y x) x) (tie_N23_x W x (tri (tri z
    z z) y x) x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri z z z) x x))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z z y) (tie_trans tie_refl tie_meet
    (tie_F_xzzz y) (tie_back tie_refl tie_meet (tie_N23_z z z y y)))))) (tie_trans tie_refl tie_meet (tie_N12_y z (tri
    z z y) x x) (tie_N23_y z (tri z z y) x x)))) (tie_back tie_refl tie_meet (tie_N23_z W x (tri z z y) (tri y x x))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_xzzz y)) (tie_back tie_refl tie_meet (tie_N12_z
    W z (tri z y y) (tri y x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri W z z) z y (tri y x x))) (tie_back tie_refl tie_meet
    (tie_N23_y (tri (tri W z z) z y) y x x))) (tie_trans tie_refl tie_meet (tie_N12_y (tri W z z) z (tri y y x) x)
    (Nesting.at2 tie_refl tie_cong (tie_F_zyyy x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y (tri W z z) y (tri y x x) x)) (Nesting.at1 tie_refl tie_cong (tie_N12_z W z
    y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri W (tri z z y) y) y x x))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y W (tri z z y) y x) (tie_N23_y W (tri z z y)
    y x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_yzzz
  tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_y tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `XY ~ YZ` at the merge frame, behind every word -/
theorem Jheld_merge_B_XY_YZ (W : Word) :
    R (tri W (tri x x z) (tri y y x))
      (tri W (tri y y x) (tri z z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (J_hub_xy tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z z)) (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz
    tie_TF_yxxx tie_TF_yzzz tie_pbF_z x)))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y W y z (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri W y y) z x x)))) (tie_trans
    tie_refl tie_meet (tie_N12_x (tri W y y) (tri z x x) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (tie_N23_x z x x x) (tie_F_zxxx x)))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri W y y) x (tri x y x)
    x)) (Nesting.at1 tie_refl tie_cong (tie_N12_y W y x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y (tri W (tri y y x) x) x x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x W
    (tri y y x) x y) (tie_N23_x W (tri y y x) x y))))))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y
    y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz
  tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_pbF_y tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `XY ~ ZX` at the merge frame, behind every word -/
theorem Jheld_merge_B_XY_ZX (W : Word) :
    R (tri W (tri x x z) (tri y y x))
      (tri W (tri z z y) (tri x x z)) :=
  (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_xy tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z x))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y z))) (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z W z z (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri W z z) z x x)))) (tie_trans
    tie_refl tie_meet (tie_N12_x (tri W z z) (tri z x x) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (tie_N23_x z x x x) (tie_TF_zxxx x)))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri W z z) y (tri y z x)
    x)) (Nesting.at1 tie_refl tie_cong (tie_N12_z W z y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z (tri W (tri z z y) y) y x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y W
    (tri z z y) y z) (tie_trans tie_refl tie_meet (tie_N23_y W (tri z z y) y z) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz
    tie_TF_yxxx tie_TF_yzzz tie_pbF_z z))))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_yzzz
  tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `YZ ~ ZX` at the merge frame, behind every word -/
theorem Jheld_merge_B_YZ_ZX (W : Word) :
    R (tri W (tri y y x) (tri z z y))
      (tri W (tri z z y) (tri x x z)) :=
  (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x y))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z W z x (tri y y
    y))) (tie_back tie_refl tie_meet (tie_N23_y (tri W z z) x y y)))) (tie_trans tie_refl tie_meet (tie_N12_y (tri W z
    z) (tri x y y) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_trans
    tie_refl tie_meet (tie_N23_y x y y x) (tie_F_xyyy x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri W z z) y (tri y z x) x)) (Nesting.at1 tie_refl tie_cong
    (tie_N12_z W z y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri W (tri z z y) y) y
    x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y W (tri z z y) y z) (tie_trans
    tie_refl tie_meet (tie_N23_y W (tri z z y) y z) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z
    z))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_TF_xyyy
  tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_y tie_pbF_z in
/-- J holds the fold tie `XX ~ YY` at the mirror frame, in front of every word -/
theorem Jheld_mirror_F_XX_YY (W : Word) :
    R (tri (tri x x y) (tri x x y) W)
      (tri (tri z z x) (tri z z x) W) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x x (tri x x y) W)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz
    tie_pbF_z y)) (tie_back tie_refl tie_meet (tie_N23_y x y y y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz
    tie_TF_yxxx tie_TF_yzzz tie_pbF_z y))) (tie_back tie_refl tie_meet (tie_N12_x x x y y)))))) (tie_trans tie_refl
    tie_meet (tie_N23_y x (tri x x x) y W) (tie_back tie_refl tie_meet (tie_N12_x x x x (tri y y W))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z
    W))) (tie_back tie_refl tie_meet (tie_N23_x (tri x x x) x x W))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y
    x))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_TF_yxxx
  tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- J holds the fold tie `XX ~ ZZ` at the mirror frame, in front of every word: `Jheld_mirror_F_XX_YY` at the letters
`y` `z` `x` -/
theorem Jheld_mirror_F_XX_ZZ (W : Word) :
    R (tri (tri x x y) (tri x x y) W)
      (tri (tri y y z) (tri y y z) W) :=
  (tie_back tie_refl tie_meet (Jheld_mirror_F_XX_YY (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_z tie_N23_y tie_N23_z tie_N23_x tie_F_yzzz tie_F_zxxx tie_TF_yzzz tie_TF_yxxx tie_TF_zyyy tie_TF_zxxx
    tie_pbF_z tie_pbF_x W))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y in
/-- J holds the fold tie `YY ~ ZZ` at the mirror frame, in front of every word: `Jheld_mirror_F_XX_YY` at the letters
`z` `x` `y` -/
theorem Jheld_mirror_F_YY_ZZ (W : Word) :
    R (tri (tri z z x) (tri z z x) W)
      (tri (tri y y z) (tri y y z) W) :=
  (Jheld_mirror_F_XX_YY (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x
    tie_N23_y tie_F_zxxx tie_F_xyyy tie_TF_zxxx tie_TF_zyyy tie_TF_xzzz tie_TF_xyyy tie_pbF_x tie_pbF_y W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy in
/-- J holds the fold tie `YX ~ XZ` at the mirror frame, in front of every word: `Jheld_merge_F_YX_XZ` at the letters
`x` `z` `y` -/
theorem Jheld_mirror_F_YX_XZ (W : Word) :
    R (tri (tri z z x) (tri x x y) W)
      (tri (tri x x y) (tri y y z) W) :=
  (Jheld_merge_F_YX_XZ (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y
    tie_F_zxxx tie_F_xyyy W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_zxxx tie_F_yzzz in
/-- J holds the fold tie `YX ~ ZY` at the mirror frame, in front of every word: `Jheld_merge_F_YX_ZY` at the letters
`x` `z` `y` -/
theorem Jheld_mirror_F_YX_ZY (W : Word) :
    R (tri (tri z z x) (tri x x y) W)
      (tri (tri y y z) (tri z z x) W) :=
  (Jheld_merge_F_YX_ZY (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z
    tie_F_zxxx tie_F_yzzz W)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz in
/-- J holds the fold tie `XZ ~ ZY` at the mirror frame, in front of every word: `Jheld_merge_F_YX_XZ` at the letters
`y` `x` `z` -/
theorem Jheld_mirror_F_XZ_ZY (W : Word) :
    R (tri (tri x x y) (tri y y z) W)
      (tri (tri y y z) (tri z z x) W) :=
  (Jheld_merge_F_YX_XZ (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z
    tie_F_xyyy tie_F_yzzz W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y in
/-- J holds the fold tie `XY ~ YZ` at the mirror frame, in front of every word -/
theorem Jheld_mirror_F_XY_YZ (W : Word) :
    R (tri (tri x x y) (tri z z x) W)
      (tri (tri z z x) (tri y y z) W) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x x (tri z z x) W)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy
    tie_pbF_x x))) (tie_trans tie_refl tie_meet (tie_TF_xyyy x) (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y (tri z x x)))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x x x (tri z x x) W)) (tie_N23_x (tri x x x) z x W))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx
    tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)))
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y W)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z (tri z z x) z z W)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x
    z))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
  tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- J holds the fold tie `XY ~ ZX` at the mirror frame, in front of every word -/
theorem Jheld_mirror_F_XY_ZX (W : Word) :
    R (tri (tri x x y) (tri z z x) W)
      (tri (tri y y z) (tri x x y) W) :=
  (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y
    tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x x))) (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y (tri y y x) W) (tie_N23_y y y (tri y y
    x) W))) (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y (tri y y x) W)))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y x W) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_F_zyyy W)) (tie_back tie_refl tie_meet (tie_N23_y z y y W))))) (tie_trans
    tie_refl tie_meet (tie_N23_y x x y (tri z (tri y y y) W)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y (tri y y y) W)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_z y y (tri y y y) W)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z
    y))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_TF_yxxx
  tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z in
/-- J holds the fold tie `YZ ~ ZX` at the mirror frame, in front of every word: `Jheld_mirror_F_XY_YZ` at the letters
`z` `x` `y` -/
theorem Jheld_mirror_F_YZ_ZX (W : Word) :
    R (tri (tri z z x) (tri y y z) W)
      (tri (tri y y z) (tri x x y) W) :=
  (Jheld_mirror_F_XY_YZ (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x
    tie_N23_y tie_F_yzzz tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_TF_yzzz tie_TF_yxxx tie_pbF_z tie_pbF_x W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_TF_xyyy
  tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_y tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `XX ~ YY` at the mirror frame, behind every word -/
theorem Jheld_mirror_B_XX_YY (W : Word) :
    R (tri W (tri x x y) (tri x x y))
      (tri W (tri z z x) (tri z z x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x W x y (tri x x y)))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z y)) (tie_back tie_refl tie_meet (tie_N23_y (tri W
    x x) y y y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x W x (tri y y y) y)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz
    tie_pbF_z y))) (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y (tri x x y)))))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x y))
    (tie_back tie_refl tie_meet (tie_N12_x z z x y)))) (tie_back tie_refl tie_meet (tie_N12_x W (tri z z x) y y))))
    (tie_N12_y (tri W (tri z z x) x) y x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx
    tie_TF_yzzz tie_pbF_z x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri W (tri z z x)
    x) x x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x W (tri z z x) x x) (tie_N23_x W
    (tri z z x) x x))))))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_TF_yxxx
  tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `XX ~ ZZ` at the mirror frame, behind every word -/
theorem Jheld_mirror_B_XX_ZZ (W : Word) :
    R (tri W (tri x x y) (tri x x y))
      (tri W (tri y y z) (tri y y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (J_hub_xy tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z y)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y W y y (tri x x y))) (Nesting.at3 tie_refl tie_cong (J_hub_xy
    tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri W y y) y y y)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x y)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri W y y) (tri z z y) x x) (tie_N23_y (tri W y y) (tri z z y) x
    x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri W y y) z y (tri y x x))) (tie_back
    tie_refl tie_meet (tie_N23_y (tri (tri W y y) z z) y x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_y W y z z)) (Nesting.at2 tie_refl tie_cong (J_hub_yz tie_refl
    tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri W (tri y y z) z) z x x)) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N12_z W (tri y y z) z z) (tie_trans tie_refl tie_meet (tie_N23_z W (tri
    y y z) z z) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x z)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J holds the fold tie `YY ~ ZZ` at the mirror frame, behind every word -/
theorem Jheld_mirror_B_YY_ZZ (W : Word) :
    R (tri W (tri z z x) (tri z z x))
      (tri W (tri y y z) (tri y y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x
    x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y W y x (tri z z x))) (Nesting.at3 tie_refl
    tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz
    tie_pbF_y x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri W y y) x x x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))) (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri W y y) (tri z z x) x x)
    (tie_N23_x (tri W y y) (tri z z x) x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri
    W y y) z x (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri (tri W y y) z z) x x x)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_y W y z z)) (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z (tri W (tri y y z) z) z x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z W
    (tri y y z) z z) (tie_trans tie_refl tie_meet (tie_N23_z W (tri y y z) z z) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x z)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_pbB_x in
/-- J holds the fold tie `YX ~ XZ` at the mirror frame, behind every word: `Jheld_merge_B_YX_XZ` at the letters `x`
`z` `y` -/
theorem Jheld_mirror_B_YX_XZ (W : Word) :
    R (tri W (tri z z x) (tri x x y))
      (tri W (tri x x y) (tri y y z)) :=
  (Jheld_merge_B_YX_XZ (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x
    tie_N23_z tie_N23_y tie_F_zxxx tie_F_xyyy tie_pbB_x W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_zxxx tie_F_yzzz tie_pbB_x
  in
/-- J holds the fold tie `YX ~ ZY` at the mirror frame, behind every word: `Jheld_merge_B_YX_ZY` at the letters `x`
`z` `y` -/
theorem Jheld_mirror_B_YX_ZY (W : Word) :
    R (tri W (tri z z x) (tri x x y))
      (tri W (tri y y z) (tri z z x)) :=
  (Jheld_merge_B_YX_ZY (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x
    tie_N23_z tie_F_zxxx tie_F_yzzz tie_pbB_x W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz
  tie_pbB_x in
/-- J holds the fold tie `XZ ~ ZY` at the mirror frame, behind every word: `Jheld_merge_B_XZ_ZY` at the letters `x`
`z` `y` -/
theorem Jheld_mirror_B_XZ_ZY (W : Word) :
    R (tri W (tri x x y) (tri y y z))
      (tri W (tri y y z) (tri z z x)) :=
  (Jheld_merge_B_XZ_ZY (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x
    tie_N23_z tie_N23_y tie_F_yzzz tie_F_xyyy tie_pbB_x W)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J holds the fold tie `XY ~ YZ` at the mirror frame, behind every word -/
theorem Jheld_mirror_B_XY_YZ (W : Word) :
    R (tri W (tri x x y) (tri z z x))
      (tri W (tri z z x) (tri y y z)) :=
  (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y y))) (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z W z y (tri y y x))) (tie_back tie_refl tie_meet (tie_N23_y (tri W z z) y y x)))) (tie_trans
    tie_refl tie_meet (tie_N12_x (tri W z z) (tri y y y) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet (tie_N23_y y y x x) (tie_back tie_refl tie_meet
    (tie_TF_xzzz x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z (tri W z z) x (tri z z x) x)) (Nesting.at1 tie_refl tie_cong (tie_N12_z W z x z))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri W (tri z z x) z) z x x)) (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_z W (tri z z x) z z) (tie_trans tie_refl tie_meet (tie_N23_z W (tri z z x) z
    z) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x z))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
  tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `XY ~ ZX` at the mirror frame, behind every word -/
theorem Jheld_mirror_B_XY_ZX (W : Word) :
    R (tri W (tri x x y) (tri z z x))
      (tri W (tri y y z) (tri x x y)) :=
  (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y
    tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x x))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y W y y (tri y y
    x))) (tie_back tie_refl tie_meet (tie_N23_y (tri W y y) y y x)))) (tie_trans tie_refl tie_meet (tie_N12_x (tri W y
    y) (tri y y y) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans
    tie_refl tie_meet (tie_N23_y y y x x) (tie_back tie_refl tie_meet (tie_F_zyyy x))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri W y y) z (tri y y x) x))
    (Nesting.at1 tie_refl tie_cong (tie_N12_y W y z y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y (tri W (tri y y z) y) y x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y W
    (tri y y z) y y) (tie_trans tie_refl tie_meet (tie_N23_y W (tri y y z) y y) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz
    tie_TF_yxxx tie_TF_yzzz tie_pbF_z y))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz
  tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- J holds the fold tie `YZ ~ ZX` at the mirror frame, behind every word -/
theorem Jheld_mirror_B_YZ_ZX (W : Word) :
    R (tri W (tri z z x) (tri y y z))
      (tri W (tri y y z) (tri x x y)) :=
  (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_xy tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z z))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x))) (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y W y x (tri x x z))) (tie_back tie_refl tie_meet (tie_N23_x (tri W y y) x x z)))) (tie_trans
    tie_refl tie_meet (tie_N12_z (tri W y y) (tri x x x) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_x x x z x) (tie_trans tie_refl tie_meet (tie_N23_x x x z x) (tie_back tie_refl tie_meet
    (tie_TF_zyyy x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y (tri W y y) z (tri y y x) x)) (Nesting.at1 tie_refl tie_cong (tie_N12_y W y z y))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri W (tri y y z) y) y x x)) (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_y W (tri y y z) y y) (tie_trans tie_refl tie_meet (tie_N23_y W (tri y y z) y
    y) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_xy tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_yzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_z y))))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_y in
/-- J with the cross tie `XX ~ YZ` at the merge frame, in front of every word, at the words it is used at: two letters
tie -/
theorem Jcross_merge_F_XX_YZ (h1 : R (tri (tri x x z) (tri x x z) y) (tri (tri y y x) (tri z z y) y)) :
    R x
      y :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx
    tie_TF_zyyy tie_pbF_x x)) (tie_pbB_y (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri y y x) y y y) (Nesting.at2 tie_refl
    tie_cong (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy
    tie_pbF_x y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet h1) (tie_N12_z x x (tri x x z) y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx
    tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y z)))
    (tie_back tie_refl tie_meet (tie_N23_z x z z z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x z))) (tie_back tie_refl tie_meet (tie_N12_y x y z z))))) (tie_N23_z x (tri x y
    y) z y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_yz
    tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri x y y) y y)) (tie_back tie_refl
    tie_meet (tie_N12_y x (tri x y y) y y))))))) (tie_back tie_refl tie_meet (tie_N12_y x x y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `YY ~ ZX` at the merge frame, in front of every word, at the words it is used at: two letters
tie -/
theorem Jcross_merge_F_YY_ZX (h1 : R (tri (tri y y x) (tri y y x) y) (tri (tri z z y) (tri x x z) y)) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y
    (tri x x x))) (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x y y x x))) (tie_N12_x y (tri y x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x x) (tie_N23_x y x x x)) (tie_trans
    tie_refl tie_meet (tie_TF_yxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y x))
    (tie_back tie_refl tie_meet (tie_N12_z z z y x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y y (tri z z z) x x)) (Nesting.at1 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (J_hub_zx tie_refl
    tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y z))))))) (tie_trans
    tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y (tri x x z) y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y (tri x x z)
    y)) (Nesting.at1 tie_refl tie_cong (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet h1) (tie_N12_x y y (tri y y x) y)) (tie_trans tie_refl tie_meet (tie_N23_x y y (tri y y x) y)
    (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (J_hub_yz tie_refl
    tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x) (J_hub_zx tie_refl
    tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)))))))) (tie_N23_x
    x x x y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `ZZ ~ XY` at the merge frame, in front of every word, at the words it is used at: two letters
tie -/
theorem Jcross_merge_F_ZZ_XY (h1 : R (tri (tri z z y) (tri z z y) y) (tri (tri x x z) (tri y y x) y)) :
    R x
      y :=
  (tie_pbF_y (tie_trans tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x) (tie_pbF_y (tie_trans tie_refl tie_meet (J_hub_yz tie_refl
    tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x (tri z z x))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z z x))) (tie_N12_x z (tri z z z) x x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_trans
    tie_refl tie_meet (tie_N23_z z z x x) (tie_back tie_refl tie_meet (tie_TF_xyyy x))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y z x (tri y y x) x)) (tie_N23_y (tri z x y) y x x)))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x (tri z x y)) (tie_back tie_refl tie_meet (tie_N23_z z z x y))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x))) (tie_trans tie_refl tie_meet
    (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x
    (tri y y x) y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x x (tri y y x) y)) (tie_back
    tie_refl tie_meet h1))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y z z (tri z z y) y)
    (tie_N23_y z z (tri z z y) y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x y)))) (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y (tri y (tri y y y) y)))))) (tie_N23_y y y y y)))))) (tie_N12_y y y y
    (tri y x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y (tri y y y) x x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_N23_y y y y y)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `XX ~ YZ` at the merge frame, behind every word, at the words it is used at: two letters
tie -/
theorem Jcross_merge_B_XX_YZ (h1 : R (tri x (tri x x z) (tri x x z)) (tri x (tri y y x) (tri z z y))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x x x x)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)))) (tie_trans tie_refl
    tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x (tri z z x) x x)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z z x x)
    (tie_N23_x z z x x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y
    x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z z x)) (tie_back tie_refl tie_meet
    (tie_N12_z z z z x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri z z z) x x))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z z z) (Nesting.at3 tie_refl tie_cong
    (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y
    z))))))) (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z (tri x x z))) h1) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x) (J_hub_zx tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))) (tie_back tie_refl tie_meet
    (tie_N12_x x x x (tri z z y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz
    tie_pbF_y y)) (tie_back tie_refl tie_meet (tie_N23_x (tri x x x) x x y))) (tie_trans tie_refl tie_meet (tie_N12_x
    x x (tri x x x) y) (tie_N23_x x x (tri x x x) y))))) (tie_N23_x x x x y))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `YY ~ ZX` at the merge frame, behind every word, at the words it is used at: two letters
tie -/
theorem Jcross_merge_B_YY_ZX (h1 : R (tri x (tri y y x) (tri y y x)) (tri x (tri z z y) (tri x x z))) :
    R x
      y :=
  (tie_pbF_y (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x
    (tri y y x))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (J_hub_zx
    tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))
    (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x x))))) (tie_trans tie_refl tie_meet h1 (tie_back tie_refl tie_meet (tie_N12_z x
    z y (tri x x z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x (tri x z z) y x z)) (tie_N12_z x z (tri y x x) z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz
    tie_pbF_y (tri y x x))) (tie_N23_x x x (tri y x x) z))))) (tie_N23_x x y x z)) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (J_hub_zx tie_refl
    tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y z)) (tie_back
    tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx
    tie_TF_zyyy tie_pbF_x z)))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y y z))) (tie_N12_z x (tri y y y) x x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y y y z x) (tie_N23_y y y z x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y x)) (tie_back tie_refl tie_meet
    (tie_N12_y x y y x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x y y) x x))
    (Nesting.at1 tie_refl tie_cong (tie_N23_y x x y y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_TF_xzzz tie_TF_yxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `ZZ ~ XY` at the merge frame, behind every word, at the words it is used at: two letters
tie -/
theorem Jcross_merge_B_ZZ_XY (h1 : R (tri x (tri z z y) (tri z z y)) (tri x (tri x x z) (tri y y x))) :
    R x
      y :=
  (tie_pbF_y (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri y y x) x x x) (tie_N12_x y y (tri x x x) x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_TF_yxxx x) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y x)) (tie_back tie_refl tie_meet (tie_N12_z z z y x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri z z z) x x)) (Nesting.at1 tie_refl
    tie_cong (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x z)))))))) (tie_trans tie_refl tie_meet (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x x (tri y y z) y)) (Nesting.at2 tie_refl tie_cong (tie_F_xyyy z))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y x y (tri y z z) y)) (tie_trans tie_refl tie_meet (tie_N23_z (tri x y y) y z
    y) (tie_N12_y x y y (tri z z y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx
    tie_TF_zyyy tie_pbF_x y)) (tie_trans tie_refl tie_meet h1 (tie_back tie_refl tie_meet (tie_N12_x x x z (tri y y
    x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri x x x) z y x)) (tie_trans tie_refl
    tie_meet (tie_N12_x x x (tri z y y) x) (tie_N23_x x x (tri z y y) x)))))) (tie_N23_y x z y x))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (J_hub_yz tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x)) (tie_TF_xzzz x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x)) (tie_back tie_refl tie_meet (tie_N12_y y y x
    x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy
  tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `XX ~ YZ` at the mirror frame, in front of every word, at the words it is used at: two
letters tie -/
theorem Jcross_mirror_F_XX_YZ (h1 : R (tri (tri x x y) (tri x x y) x) (tri (tri z z x) (tri y y z) x)) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_y (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x x))) (tie_N12_x y (tri y x x) x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x
    x) (tie_trans tie_refl tie_meet (tie_N23_x y x x x) (tie_F_yxxx x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x x z x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y z)) (tie_back tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x z)))) (tie_pbF_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x (tri y y z) x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x (tri y y z) x)) (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy
    tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet h1) (tie_N12_y x x (tri x x y) x)) (tie_trans tie_refl tie_meet (tie_N23_y x x (tri x x y) x)
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x y x y x))))))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x y y
    x y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_TF_yxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `YY ~ ZX` at the mirror frame, in front of every word, at the words it is used at: two
letters tie -/
theorem Jcross_mirror_F_YY_ZX (h1 : R (tri (tri z z x) (tri z z x) x) (tri (tri y y z) (tri x x y) x)) :
    R x
      y :=
  (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x x x x x) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)))) (tie_trans tie_refl
    tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y (tri z z x) x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y y (tri z z x)
    x)) (Nesting.at1 tie_refl tie_cong (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_TF_zxxx tie_TF_zyyy tie_pbF_x x)))) (tie_trans tie_refl tie_meet h1 (tie_trans tie_refl tie_meet (tie_N12_z y
    y (tri x x y) x) (tie_N23_z y y (tri x x y) x))))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y
    y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z y x) (tie_back tie_refl tie_meet
    (tie_TF_yxxx x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl
    tie_meet (tie_N12_x y x x x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `ZZ ~ XY` at the mirror frame, in front of every word, at the words it is used at: two
letters tie -/
theorem Jcross_mirror_F_ZZ_XY (h1 : R (tri (tri y y z) (tri y y z) x) (tri (tri x x y) (tri z z x) x)) :
    R x
      y :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx
    tie_TF_zyyy tie_pbF_x x)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y y x x)
    (tie_N23_x y y x x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y
    x))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z x))) (tie_N12_x y
    (tri y z z) x x)) (tie_trans tie_refl tie_meet (tie_N23_x y (tri y z z) x x) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z y y z (tri x x x))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz
    tie_pbF_y x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z
    (tri y y z) z z x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x
    z))) h1)) (tie_trans tie_refl tie_meet (tie_N12_y x x (tri z z x) x) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (J_hub_zx tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x y x x)) (tie_back tie_refl tie_meet (tie_N12_x x y x x))))) (tie_back
    tie_refl tie_meet (tie_N12_x x (tri x y x) x x))))))) (tie_back tie_refl tie_meet (tie_N12_y x x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy
  tie_TF_xyyy tie_TF_xzzz tie_TF_yxxx tie_TF_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `XX ~ YZ` at the mirror frame, behind every word, at the words it is used at: two letters
tie -/
theorem Jcross_mirror_B_XX_YZ (h1 : R (tri y (tri x x y) (tri x x y)) (tri y (tri z z x) (tri y y z))) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x
    x))) (tie_N12_x y (tri y x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x x) (tie_N23_x y x x x)) (tie_trans tie_refl
    tie_meet (tie_F_yxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z x)) (tie_back
    tie_refl tie_meet (tie_N12_x x x z x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y
    (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x y x x z)))))) (tie_TF_yxxx z)) (tie_trans tie_refl
    tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z y z))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z y) z)) (Nesting.at2 tie_refl tie_cong (tie_TF_yzzz y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y x (tri x y y) z)) (tie_trans tie_refl
    tie_meet (tie_N23_y (tri y x x) x y z) (tie_N12_x y x x (tri y y z))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet h1) (tie_back tie_refl tie_meet (tie_N12_x y x y (tri x x y))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y x x) y x y)) (Nesting.at1
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x y x x x) (tie_N23_x y x x x)) (tie_trans tie_refl tie_meet (tie_F_yxxx x) (tie_back tie_refl
    tie_meet (tie_N23_x x x z x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy
    tie_TF_xyyy tie_TF_xzzz tie_pbF_y z))) (tie_N23_z x z z x)) (tie_trans tie_refl tie_meet (tie_TF_xzzz x)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x)) (tie_back tie_refl tie_meet
    (tie_N12_y y y x x))))))))) (tie_trans tie_refl tie_meet (tie_N12_y y y (tri y x x) y) (tie_N23_y y y (tri y x x)
    y)))))) (tie_N23_x y y x y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_TF_xyyy
  tie_TF_xzzz tie_TF_yxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `YY ~ ZX` at the mirror frame, behind every word, at the words it is used at: two letters
tie -/
theorem Jcross_mirror_B_YY_ZX (h1 : R (tri y (tri z z x) (tri z z x)) (tri y (tri y y z) (tri x x y))) :
    R x
      y :=
  (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x x x x x) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet
    tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)))) (tie_trans tie_refl
    tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y (tri z z x) x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x (tri z z x)))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (J_hub_yz tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x x)) h1)) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y z (tri x x y))) (tie_back tie_refl tie_meet
    (tie_N23_x (tri y y y) z x y))) (tie_trans tie_refl tie_meet (tie_N12_y y y (tri z x x) y) (tie_N23_y y y (tri z x
    x) y))))) (tie_N23_x y z x y))) (tie_N23_z y y (tri x x y) x)))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz
    tie_pbF_y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z y x) (tie_back tie_refl
    tie_meet (tie_TF_yxxx x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back
    tie_refl tie_meet (tie_N12_x y x x x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
  tie_TF_xyyy tie_TF_xzzz tie_TF_zxxx tie_pbF_x tie_pbF_y tie_pbB_x in
/-- J with the cross tie `ZZ ~ XY` at the mirror frame, behind every word, at the words it is used at: two letters
tie -/
theorem Jcross_mirror_B_ZZ_XY (h1 : R (tri y (tri y y z) (tri y y z)) (tri y (tri x x y) (tri z z x))) :
    R x
      y :=
  (tie_pbF_y (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y x))) (tie_back tie_refl
    tie_meet (tie_N23_x x x (tri x y y) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x x y)) (tie_back tie_refl tie_meet (tie_N12_x z x x y))))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y (tri z x x))) (tie_back tie_refl tie_meet (tie_N23_z z z x x)))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x
    tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x)) (tie_trans tie_refl tie_meet (tie_N23_x z x x
    x) (tie_F_zxxx x)))))) (tie_trans tie_refl tie_meet (tie_N12_x x y x y) (tie_N23_x x y x y))))) (tie_N23_y x x
    (tri x x y) x)))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x y (tri x x y) x x) (tie_trans tie_refl tie_meet (tie_N23_x y (tri x x y) x x) (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z
    tie_F_xyyy tie_TF_xyyy tie_TF_xzzz tie_pbF_y x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet h1) (tie_back tie_refl tie_meet (tie_N23_y y (tri y y z) y z))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y y z) y z)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y z y) (tie_back tie_refl tie_meet (tie_TF_zxxx y)))
    (tie_trans tie_refl tie_meet (tie_F_zxxx y) (tie_back tie_refl tie_meet (tie_N23_x x x y y)))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x (tri x x y) y z)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y x x y y) (tie_N23_y x x y y)))) (tie_trans
    tie_refl tie_meet (tie_N23_x x x (tri y y y) z) (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y y
    z) (tie_trans tie_refl tie_meet (tie_F_xyyy z) (tie_back tie_refl tie_meet (tie_N23_y y y z z))))) (tie_N12_z y
    (tri y y z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z y y z x) (tie_N23_z y y z x)) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (J_hub_zx tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_TF_xyyy
    tie_TF_xzzz tie_pbF_y x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y x x)) (tie_back
    tie_refl tie_meet (tie_N12_x y y x x)))))) (tie_back tie_refl tie_meet (tie_N12_x y (tri y y x) x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y x)
    x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y x))
    (tie_back tie_refl tie_meet (tie_N12_y x y y x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y x (tri x y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x x y y))))))))))

end J

/-! ## The cube law with the hub -/

section q6hub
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

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz in
/-- the cube law with the hub: the twin clause `xyyy.W ~ zzzx.W` -/
theorem hub_TF_xyyy (W : Word) (hyz : ∀ (w : Word), R (tri y y w) (tri z z w)) :
    R (tri x y (tri y y W))
      (tri z z (tri z x W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy W) (tie_back tie_refl tie_meet (tie_N23_y y y
    z W))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (hyz z)) (tie_trans tie_refl tie_meet
    (tie_N23_z y z z W) (tie_F_yzzz W))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- the cube law with the hub: the twin clause `xzzz.W ~ yyyx.W`: `hub_TF_xyyy` at the letters `x` `z` `y` -/
theorem hub_TF_xzzz (W : Word) (hyz : ∀ (w : Word), R (tri y y w) (tri z z w)) :
    R (tri x z (tri z z W))
      (tri y y (tri y x W)) :=
  (hub_TF_xyyy (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_xzzz tie_F_zyyy W (fun
    w => tie_back tie_refl tie_meet (hyz w)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- the cube law with the hub: the twin clause `yxxx.W ~ zzzy.W`: `hub_TF_xzzz` at the letters `y` `z` `x` -/
theorem hub_TF_yxxx (W : Word) (hzx : ∀ (w : Word), R (tri z z w) (tri x x w)) :
    R (tri y x (tri x x W))
      (tri z z (tri z y W)) :=
  (hub_TF_xzzz (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_xzzz tie_F_yxxx W hzx)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_zxxx tie_F_yzzz in
/-- the cube law with the hub: the twin clause `yzzz.W ~ xxxy.W`: `hub_TF_xyyy` at the letters `y` `z` `x` -/
theorem hub_TF_yzzz (W : Word) (hzx : ∀ (w : Word), R (tri z z w) (tri x x w)) :
    R (tri y z (tri z z W))
      (tri x x (tri x y W)) :=
  (hub_TF_xyyy (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_F_yzzz tie_F_zxxx W hzx)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy in
/-- the cube law with the hub: the twin clause `zxxx.W ~ yyyz.W`: `hub_TF_xyyy` at the letters `z` `x` `y` -/
theorem hub_TF_zxxx (W : Word) (hxy : ∀ (w : Word), R (tri x x w) (tri y y w)) :
    R (tri z x (tri x x W))
      (tri y y (tri y z W)) :=
  (hub_TF_xyyy (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy W hxy)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zyyy in
/-- the cube law with the hub: the twin clause `zyyy.W ~ xxxz.W`: `hub_TF_xzzz` at the letters `z` `x` `y` -/
theorem hub_TF_zyyy (W : Word) (hxy : ∀ (w : Word), R (tri x x w) (tri y y w)) :
    R (tri z y (tri y y W))
      (tri x x (tri x z W)) :=
  (hub_TF_xzzz (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_yxxx tie_F_zyyy W hxy)

end q6hub

/-! ## The twin with the hub -/

section twhub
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

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_zyyy in
/-- the twin with the hub: the cube clause `yxxx.W ~ xxxz.W` -/
theorem thub_F_yxxx (W : Word) (hyz : ∀ (w : Word), R (tri y y w) (tri z z w)) :
    R (tri y x (tri x x W))
      (tri x x (tri x z W)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_TF_yxxx W) (tie_back tie_refl tie_meet (tie_N23_z z z
    y W))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (hyz y)))
    (tie_trans tie_refl tie_meet (tie_N23_y z y y W) (tie_TF_zyyy W))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_TF_yzzz tie_TF_zxxx in
/-- the twin with the hub: the cube clause `zxxx.W ~ xxxy.W`: `thub_F_yxxx` at the letters `x` `z` `y` -/
theorem thub_F_zxxx (W : Word) (hyz : ∀ (w : Word), R (tri y y w) (tri z z w)) :
    R (tri z x (tri x x W))
      (tri x x (tri x y W)) :=
  (thub_F_yxxx (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_TF_zxxx tie_TF_yzzz W
    (fun w => tie_back tie_refl tie_meet (hyz w)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_TF_xyyy tie_TF_zxxx in
/-- the twin with the hub: the cube clause `xyyy.W ~ yyyz.W`: `thub_F_zxxx` at the letters `y` `z` `x` -/
theorem thub_F_xyyy (W : Word) (hzx : ∀ (w : Word), R (tri z z w) (tri x x w)) :
    R (tri x y (tri y y W))
      (tri y y (tri y z W)) :=
  (thub_F_zxxx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_TF_zxxx tie_TF_xyyy W
    hzx)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_TF_xzzz tie_TF_zyyy in
/-- the twin with the hub: the cube clause `zyyy.W ~ yyyx.W`: `thub_F_yxxx` at the letters `y` `z` `x` -/
theorem thub_F_zyyy (W : Word) (hzx : ∀ (w : Word), R (tri z z w) (tri x x w)) :
    R (tri z y (tri y y W))
      (tri y y (tri y x W)) :=
  (thub_F_yxxx (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_z tie_N23_x tie_TF_zyyy tie_TF_xzzz W
    hzx)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_TF_xzzz tie_TF_yxxx in
/-- the twin with the hub: the cube clause `xzzz.W ~ zzzy.W`: `thub_F_yxxx` at the letters `z` `x` `y` -/
theorem thub_F_xzzz (W : Word) (hxy : ∀ (w : Word), R (tri x x w) (tri y y w)) :
    R (tri x z (tri z z W))
      (tri z z (tri z y W)) :=
  (thub_F_yxxx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_TF_xzzz tie_TF_yxxx W
    hxy)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_TF_xyyy tie_TF_yzzz in
/-- the twin with the hub: the cube clause `yzzz.W ~ zzzx.W`: `thub_F_zxxx` at the letters `z` `x` `y` -/
theorem thub_F_yzzz (W : Word) (hxy : ∀ (w : Word), R (tri x x w) (tri y y w)) :
    R (tri y z (tri z z W))
      (tri z z (tri z x W)) :=
  (thub_F_zxxx (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_TF_xyyy tie_TF_yzzz W
    hxy)

end twhub

end Tristar3
