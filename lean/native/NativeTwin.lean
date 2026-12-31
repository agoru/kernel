module

prelude
public import NativeNesting

/-!
# The law with the other clauses, and one congruence more: two cubes tie

The twin of the cube law has the clauses `a.bbb ~ ccc.a`. With one congruence of two contexts at every word as a premise,
`[P Q w] ~ [R S w]` or `[w P Q] ~ [w R S]`, at the frame of the letters, at the loads `xxz`, `yyx`, `zzy` and at `xxy`, `zzx`,
`yyz`, it ties the cubes, `xxx ~ yyy` (`twin_<frame>_<F or B>_<PQ>_<RS>`).

A *fold tie* is a congruence of two contexts, `[P Q w] ~ [R S w]` or `[w P Q] ~ [w R S]`, that the heap identifies,
and a *cross tie* one that it separates. `X`, `Y`, `Z` are the words of the frame named: `x`, `y`, `z` at the
*letters* frame, `xxz`, `yyx`, `zzy` at the *merge* frame and `xxy`, `zzx`, `yyz` at the *mirror* frame. A *hub* is
the tie of two squares, `aa.w ~ bb.w`.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_TF_zyyy tie_pbF_x tie_pbB_x in
/-- the twin with the cross tie `XX ~ ZY` at the letters frame, in front of every word: two cubes tie -/
theorem twin_letters_F_XX_ZY (hyp : ∀ (w : Word), R (tri x x w) (tri z y w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (hyp x)) (tie_back tie_refl tie_meet (tie_N12_y x z x x))))) (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy y)) (tie_back tie_refl tie_meet (hyp (tri y
    y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_TF_zxxx tie_pbB_x in
/-- the twin with the cross tie `XX ~ YZ` at the letters frame, in front of every word: two cubes tie -/
theorem twin_letters_F_XX_YZ (hyp : ∀ (w : Word), R (tri x x w) (tri y z w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_trans tie_refl tie_meet (hyp x) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x (tri y z x) x x x) (tie_N12_x y z (tri x x x) x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_TF_zxxx x)
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp x)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x y y x x)) (tie_back tie_refl tie_meet (tie_N12_x y y x x))))) (tie_back tie_refl
    tie_meet (tie_N12_x y (tri y y x) x x))))) (tie_back tie_refl tie_meet (tie_N12_y y y x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_TF_zyyy tie_pbB_x tie_pbB_z in
/-- the twin with the cross tie `YY ~ XZ` at the letters frame, in front of every word: two cubes tie -/
theorem twin_letters_F_YY_XZ (hyp : ∀ (w : Word), R (tri y y w) (tri x z w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x x x z z) (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_back tie_refl tie_meet (tie_TF_zyyy
    z)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (hyp z)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x z y z z)) (tie_back tie_refl tie_meet (tie_N12_x z y z z))))))) (tie_back tie_refl
    tie_meet (tie_N12_y x z x x))))) (tie_back tie_refl tie_meet (hyp y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_TF_zxxx tie_pbF_y tie_pbB_x in
/-- the twin with the cross tie `YY ~ ZX` at the letters frame, in front of every word: two cubes tie -/
theorem twin_letters_F_YY_ZX (hyp : ∀ (w : Word), R (tri y y w) (tri z x w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (hyp (tri x x x)) (tie_TF_zxxx x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z x)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y y y z x)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri
    y y y) z x x) (tie_N12_y y y (tri z x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp x))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y x)) (tie_back tie_refl tie_meet (tie_N12_y y y y
    x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y y y) x x)) (Nesting.at1
    tie_refl tie_cong (tie_N23_y y y y y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_TF_xzzz tie_TF_yxxx tie_pbF_y tie_pbB_x
  in
/-- the twin with the cross tie `ZZ ~ YX` at the letters frame, in front of every word: two cubes tie -/
theorem twin_letters_F_ZZ_YX (hyp : ∀ (w : Word), R (tri z z w) (tri y x w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x x x x x)) (tie_back tie_refl tie_meet
    (tie_N23_x y y (tri x x x) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_TF_yxxx x) (hyp (tri z y x)))) (tie_N23_x y y (tri z y x) x)))) (tie_trans tie_refl tie_meet
    (tie_N23_y x z x x) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp x))))) (tie_trans tie_refl
    tie_meet (tie_TF_xzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x)) (tie_back
    tie_refl tie_meet (tie_N12_y y y x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_TF_xyyy tie_TF_yzzz tie_pbF_x tie_pbB_y
  in
/-- the twin with the cross tie `ZZ ~ XY` at the letters frame, in front of every word: two cubes tie:
`twin_letters_F_ZZ_YX` at the letters `y` `x` `z` -/
theorem twin_letters_F_ZZ_XY (hyp : ∀ (w : Word), R (tri z z w) (tri x y w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_back tie_refl tie_meet (twin_letters_F_ZZ_YX (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N23_y tie_N23_x tie_TF_yzzz tie_TF_xyyy tie_pbF_x tie_pbB_y hyp))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_xyyy tie_TF_yxxx tie_pbF_x
  tie_pbF_y tie_pbB_x in
/-- the twin with the cross tie `YX ~ XY` at the letters frame, in front of every word: two cubes tie -/
theorem twin_letters_F_YX_XY (hyp : ∀ (w : Word), R (tri y x w) (tri x y w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_N12_x x (tri x x x) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x x x x x)) (tie_back tie_refl tie_meet (tie_N23_x y y
    (tri x x x) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_yxxx x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z y z (tri z y x) x)) (tie_N23_y (tri y z z) z x x)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (hyp x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y z z) z y x)) (tie_N12_z y z (tri z x y) x))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_TF_xyyy y)) (tie_back tie_refl tie_meet (hyp (tri y y y))))) (tie_trans tie_refl tie_meet (tie_N23_x y y (tri
    y y y) x) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_y x y y x))))))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x y y) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_N23_y x x y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zyyy tie_pbF_z
  tie_pbB_x in
/-- the twin with the cross tie `XZ ~ ZX` at the letters frame, in front of every word: two cubes tie -/
theorem twin_letters_F_XZ_ZX (hyp : ∀ (w : Word), R (tri x z w) (tri z x w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x
    x)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp x)))) (tie_trans tie_refl tie_meet (tie_N23_z
    z x x x) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x z x z x))) (tie_N12_x z (tri x x z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x x x x) (tie_trans
    tie_refl tie_meet (tie_N23_z x x x x) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet (tie_N12_y z y y x)))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y z (tri z y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z z
    y y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_pbF_z
  tie_pbB_x in
/-- the twin with the cross tie `ZY ~ YZ` at the letters frame, in front of every word: two cubes tie -/
theorem twin_letters_F_ZY_YZ (hyp : ∀ (w : Word), R (tri z y w) (tri y z w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x x)))
    (tie_N12_x z (tri z x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (tie_N23_x z x x x)
    (tie_TF_zxxx x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp
    x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y y x)) (tie_back tie_refl tie_meet
    (tie_N12_z y y y x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z (tri y y z) x x))
    (Nesting.at1 tie_refl tie_cong (tie_N23_y z y z y)))))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (hyp y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z y y y)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp y))) (tie_N23_y z z y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_z tie_TF_zyyy tie_pbF_x in
/-- the twin with the cross tie `XX ~ ZY` at the letters frame, behind every word: two cubes tie -/
theorem twin_letters_B_XX_ZY (hyp : ∀ (w : Word), R (tri w x x) (tri w z y)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_trans tie_refl tie_meet (hyp x) (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_TF_zyyy y)) (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z x x y (tri y y y))) (tie_back tie_refl tie_meet (tie_N23_y x (tri x z y) y
    y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet (hyp x))) (tie_trans tie_refl tie_meet (tie_N12_x x x y y)
    (tie_N23_x x x y y)))) (tie_N23_x x x (tri x y y) y)))) (tie_N23_y x x y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_zxxx tie_pbF_x tie_pbB_x
  in
/-- the twin with the cross tie `XX ~ YZ` at the letters frame, behind every word: two cubes tie -/
theorem twin_letters_B_XX_YZ (hyp : ∀ (w : Word), R (tri w x x) (tri w y z)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (hyp x)) (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri x (tri x y z) x) x x x) (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N12_y x x z x)))) (tie_trans tie_refl tie_meet (tie_N12_x (tri x x y) z
    (tri x x x) x) (Nesting.at2 tie_refl tie_cong (tie_TF_zxxx x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri x x y) y (tri y z x) x)) (Nesting.at1 tie_refl tie_cong
    (tie_N12_y x x y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri x (tri x y y) y) y
    x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N23_y x x y
    y)) (tie_back tie_refl tie_meet (hyp (tri x x (tri y y y))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_zyyy tie_pbF_x tie_pbB_x
  tie_pbB_y in
/-- the twin with the cross tie `YY ~ XZ` at the letters frame, behind every word: two cubes tie -/
theorem twin_letters_B_YY_XZ (hyp : ∀ (w : Word), R (tri w y y) (tri w x z)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (hyp (tri x x x)) (tie_trans tie_refl tie_meet
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri x x x) x x x) (tie_N12_x x x
    (tri x z x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_TF_zyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y x))
    (tie_back tie_refl tie_meet (tie_N12_y z y y x))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri z y y) x x)))))
    (tie_back tie_refl tie_meet (tie_N12_y x z y y))))) (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x z y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (hyp x))) (tie_N23_y x x y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_zxxx tie_pbF_x tie_pbF_z
  tie_pbB_x in
/-- the twin with the cross tie `YY ~ ZX` at the letters frame, behind every word: two cubes tie -/
theorem twin_letters_B_YY_ZX (hyp : ∀ (w : Word), R (tri w y y) (tri w z x)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x
    x)) (Nesting.at2 tie_refl tie_cong (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_x z z x x))) (tie_N12_x z (tri z x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_N23_x z x x x))
    (tie_trans tie_refl tie_meet (tie_TF_zxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y
    y z x)) (tie_back tie_refl tie_meet (tie_N12_y y y z x)))))) (tie_back tie_refl tie_meet (tie_N12_z z (tri y y y)
    x x))))) (tie_back tie_refl tie_meet (tie_N12_y z y y z))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (hyp z)) (tie_trans tie_refl tie_meet (tie_N12_x z z y z) (tie_N23_x z z y z))))))) (tie_trans tie_refl
    tie_meet (tie_N23_y x x z x) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_TF_yxxx
  tie_pbF_y tie_pbB_x in
/-- the twin with the cross tie `ZZ ~ YX` at the letters frame, behind every word: two cubes tie -/
theorem twin_letters_B_ZZ_YX (hyp : ∀ (w : Word), R (tri w z z) (tri w y x)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x x x x x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x x) x)) (Nesting.at2 tie_refl tie_cong (tie_TF_yxxx x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y z (tri z y x)
    x)) (Nesting.at1 tie_refl tie_cong (hyp y))) (tie_trans tie_refl tie_meet (tie_N12_x y y (tri z y x) x) (tie_N23_x
    y y (tri z y x) x))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (hyp z))) (tie_N23_z x z z x))) (tie_trans tie_refl tie_meet (tie_TF_xzzz x) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y y y x x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_yzzz
  tie_pbF_x tie_pbB_y in
/-- the twin with the cross tie `ZZ ~ XY` at the letters frame, behind every word: two cubes tie:
`twin_letters_B_ZZ_YX` at the letters `y` `x` `z` -/
theorem twin_letters_B_ZZ_XY (hyp : ∀ (w : Word), R (tri w z z) (tri w x y)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_back tie_refl tie_meet (twin_letters_B_ZZ_YX (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_TF_yzzz tie_TF_xyyy tie_pbF_x tie_pbB_y hyp))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_TF_yzzz
  tie_pbF_y tie_pbB_x in
/-- the twin with the cross tie `YX ~ XY` at the letters frame, behind every word: two cubes tie -/
theorem twin_letters_B_YX_XY (hyp : ∀ (w : Word), R (tri w y x) (tri w x y)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y x x)) (tie_back tie_refl tie_meet
    (tie_N12_x y y x x))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (hyp y)) (tie_N12_y y x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (hyp x)) (tie_back
    tie_refl tie_meet (tie_N12_x y x y x))) (tie_trans tie_refl tie_meet (hyp (tri y x x)) (tie_pbB_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri y x x) x x x) (tie_N12_x y x (tri x y x) x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_TF_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z z x)) (tie_back
    tie_refl tie_meet (tie_N12_z y z z x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y
    (tri y z z) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_z y y z z))))))))))) (tie_N23_z x z z x))) (tie_trans
    tie_refl tie_meet (tie_TF_xzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x))
    (tie_back tie_refl tie_meet (tie_N12_y y y x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_zyyy tie_pbF_z tie_pbB_x
  in
/-- the twin with the cross tie `XZ ~ ZX` at the letters frame, behind every word: two cubes tie -/
theorem twin_letters_B_XZ_ZX (hyp : ∀ (w : Word), R (tri w x z) (tri w z x)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x z z x x)) (tie_back tie_refl tie_meet (tie_N12_x z z x x))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp z))) (tie_N12_z z x x x))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp x)))
    (tie_back tie_refl tie_meet (tie_N12_x z x z x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp
    (tri z x x))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri z x x) x x x)
    (tie_N12_x z x (tri x z x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y z y y x)) (tie_back tie_refl tie_meet (tie_N12_y z y y x))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y z (tri z y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z z y y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_zxxx tie_pbF_z tie_pbB_x
  in
/-- the twin with the cross tie `ZY ~ YZ` at the letters frame, behind every word: two cubes tie -/
theorem twin_letters_B_ZY_YZ (hyp : ∀ (w : Word), R (tri w z y) (tri w y z)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_x z z x x))) (tie_N12_x z (tri z x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_N23_x z x x x))
    (tie_trans tie_refl tie_meet (tie_TF_zxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y
    y z x)) (tie_back tie_refl tie_meet (tie_N12_y y y z x)))))) (tie_back tie_refl tie_meet (tie_N12_z z (tri y y y)
    x x))))) (tie_back tie_refl tie_meet (tie_N12_y z y y z))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (hyp (tri z y y))) (tie_N12_y z y z y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp y))) (tie_back tie_refl tie_meet (tie_N12_z z y y
    y))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp z))) (tie_trans
    tie_refl tie_meet (tie_N12_y z z y y) (tie_N23_y z z y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_zyyy tie_pbF_z tie_pbB_z in
/-- the twin with the cross tie `XX ~ ZY` at the merge frame, in front of every word: two cubes tie -/
theorem twin_merge_F_XX_ZY (hyp : ∀ (w : Word), R (tri (tri x x z) (tri x x z) w) (tri (tri z z y) (tri y y x) w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x x))) (tie_back tie_refl tie_meet
    (tie_N23_z z z (tri z x x) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_TF_xyyy x))) (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z (tri
    x y (tri y y x)) z z) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y y x))) (tie_trans tie_refl tie_meet
    (tie_N12_x x (tri y y y) x z) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y x x)
    (tie_trans tie_refl tie_meet (tie_N23_y y y x x) (tie_back tie_refl tie_meet (tie_TF_xzzz x)))))))) (tie_pbB_z
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_z z (tri x (tri x z (tri z z x)) z) z z) (tie_N23_z z (tri x (tri x z (tri z z x)) z) z z))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z x x (tri z z x) z)) (tie_N23_z (tri x x z) z x z))) (tie_back tie_refl tie_meet (tie_N12_z z
    (tri x x z) (tri z x z) (tri z z z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x (tri
    z (tri x x z) z) z z (tri z z z)) (tie_N12_z z (tri x x z) z (tri x z (tri z z z)))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_TF_xzzz z) (tie_back tie_refl tie_meet (tie_N23_y
    y y x z)))) (tie_N23_z z (tri x x z) z (tri y (tri y y x) z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z (tri y y x) z)) (tie_back tie_refl tie_meet
    (tie_N12_y z z (tri y y x) z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp z)) (tie_N12_z x x
    (tri x x z) z)))) (tie_back tie_refl tie_meet (tie_N23_x z (tri x x z) (tri x z (tri x x z)) z))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x (tri x x z) x z (tri x x z))) (tie_trans tie_refl tie_meet (hyp (tri x x
    z)) (tie_back tie_refl tie_meet (tie_N23_x (tri z z y) (tri y y x) x z)))) (tie_trans tie_refl tie_meet (tie_N12_y
    z z (tri (tri y y x) x x) z) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x y y x x)) (tie_back tie_refl
    tie_meet (tie_N23_y z y (tri y x x) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_TF_xzzz x))) (tie_N23_z z x (tri z z x) x)))) (tie_N23_x z z (tri z (tri z z x) x) z)))))
    (tie_back tie_refl tie_meet (tie_N12_z z z (tri x (tri z (tri z z x) x) z) z)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_back tie_refl tie_meet (tie_TF_xyyy x))))
    (tie_N23_y x x (tri y y x) z))) (tie_back tie_refl tie_meet (tie_N12_x (tri z z z) x (tri y (tri y y x) z) z)))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N23_y y y x z) (tie_back tie_refl tie_meet (tie_TF_xzzz z))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z x z z z)) (tie_back tie_refl tie_meet (tie_N12_z x z z z))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri (tri z z z) x x) (tri x z z) z z)) (Nesting.at1 tie_refl
    tie_cong (tie_N12_x (tri z z z) x (tri x z z) z)))))))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy z)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y z y y z)) (tie_back tie_refl tie_meet (tie_N12_y z y y z))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri z z z) (tri z y y) z z)) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z (tri z y y) y) (tie_N23_z z z (tri z y y) y))))))))))
    (tie_N23_y z z y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the twin with the cross tie `XX ~ YZ` at the merge frame, in front of every word: two cubes tie -/
theorem twin_merge_F_XX_YZ (hyp : ∀ (w : Word), R (tri (tri x x z) (tri x x z) w) (tri (tri y y x) (tri z z y) w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_x (tie_pbF_z (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x (tri z z (tri x x x)))) (tie_back
    tie_refl tie_meet (tie_N23_z z (tri z x x) z (tri x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z z (tri z x x) z (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri z (tri z x x) z) z x
    x))))) (tie_N12_x (tri z (tri z x x) z) (tri z x x) x x)) (tie_trans tie_refl tie_meet (tie_N12_z z (tri z x x)
    (tri (tri z x x) x x) x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x z x x x) (tie_N23_x z x x x)) (tie_trans tie_refl tie_meet (tie_TF_zxxx x) (tie_back tie_refl
    tie_meet (tie_N23_y y y z x))))) (tie_back tie_refl tie_meet (tie_N23_y (tri z x x) z (tri y y z) x))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_zyyy z)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x (tri z x x) x (tri x z z) x)) (Nesting.at1 tie_refl tie_cong (tie_N12_x z x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri z (tri x x
    x) x) x z x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_x z x x x) (tie_TF_zxxx x))) (tie_pbF_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z x))) (tie_trans tie_refl tie_meet (tie_N12_x y (tri y y z) x
    z) (tie_N23_x y (tri y y z) x z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri y
    y z) (tri x x z))) (Nesting.at2 tie_refl tie_cong (tie_TF_xyyy z)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x z (tri z x z) (tri x x z))) (tie_back tie_refl tie_meet
    (tie_N12_x (tri x z z) z z (tri x x z)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N12_z x z z x) (tie_trans tie_refl tie_meet (tie_N23_z x z z x) (tie_TF_xzzz x))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x (tri y y (tri y x x)) z x z))) (tie_N12_z (tri y y (tri y
    x x)) (tri z x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_y y y x x))) (tie_trans tie_refl tie_meet (tie_N12_x y (tri y y x) (tri (tri z x x) z x) x) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y y x (tri (tri z x x) z
    x)) (tie_trans tie_refl tie_meet (tie_N23_x y y x (tri (tri z x x) z x)) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x z x z x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x (tri x x z) x)) (tie_back tie_refl tie_meet
    (tie_N12_z x x (tri x x z) x)))) (tie_trans tie_refl tie_meet (hyp x) (tie_trans tie_refl tie_meet (tie_N23_z (tri
    y y x) z y x) (tie_N12_x y y z (tri z y x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y y y (tri y x z) (tri z y x))) (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_TF_xzzz z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y x (tri
    z z z) (tri z y x))) (tie_N23_z (tri y x z) z z (tri z y x))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y (tri y x z) (tri z z (tri z y x)) x)) (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x y y z z)))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri (tri y y x) z z) (tri y x x) x x))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x (tri (tri y y
    x) z z) y x x) (tie_trans tie_refl tie_meet (tie_N12_z (tri y y x) z y (tri x x x)) (tie_back tie_refl tie_meet
    (hyp (tri x x x))))) (tie_trans tie_refl tie_meet (tie_N12_z x x (tri x x z) (tri x x x)) (tie_trans tie_refl
    tie_meet (tie_N23_z x x (tri x x z) (tri x x x)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x z x z (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri z x x) z x
    x)))))))))))))))))))) (tie_trans tie_refl tie_meet (tie_N12_x (tri z x x) (tri z x x) z x) (tie_trans tie_refl
    tie_meet (tie_N23_x (tri z x x) (tri z x x) z x) (tie_N23_x (tri z x x) z x (tri x z x))))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z (tri z x x) (tri x x (tri
    x z x)) x)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_zyyy x)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri z (tri z x x) z) z (tri y y x) x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri (tri z (tri z x x) z) z y) y x x)) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri z (tri z x x) z) z y y)
    (tie_N12_z z (tri z x x) (tri z y y) y)) (tie_trans tie_refl tie_meet (tie_N23_z z (tri z x x) (tri z y y) y)
    (tie_N23_x z z x (tri z (tri z y y) y)))))))))))) (tie_N23_y z z y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the twin with the cross tie `YY ~ XZ` at the merge frame, in front of every word: two cubes tie -/
theorem twin_merge_F_YY_XZ (hyp : ∀ (w : Word), R (tri (tri y y x) (tri y y x) w) (tri (tri x x z) (tri z z y) w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_y (tie_trans tie_refl tie_meet (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x y y x x))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y x x) x)))) (tie_N12_x x
    (tri x y (tri y x x)) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbF_y (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y x x)))
    (tie_N12_x x (tri y y x) x x))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri (tri y y x) x x) x))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y y (tri (tri y y x) x x) x)) (tie_back tie_refl tie_meet
    (tie_N12_x (tri y y x) (tri y y x) x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (hyp x) (tie_N12_z x x (tri z z y) x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_TF_xzzz y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x y)) (tie_back tie_refl tie_meet
    (tie_N12_y y y x y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x (tri y y y) y x))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y y x) (tie_TF_xyyy x))))))) (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri (tri z z
    (tri z x x)) y x) x x x) (tie_trans tie_refl tie_meet (tie_N12_x (tri z z (tri z x x)) y (tri x x x) x)
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_TF_yxxx x)) (tie_trans tie_refl tie_meet (tie_N23_z (tri (tri z z z) x x) z (tri z y x) x) (tie_N12_x (tri z
    z z) x z (tri z (tri z y x) x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z (tri z z z) (tri x x z) (tri z y x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri x x
    z) z y x)) (tie_back tie_refl tie_meet (hyp x))) (tie_trans tie_refl tie_meet (tie_N12_x y y (tri y y x) x)
    (tie_N23_x y y (tri y y x) x)))) (tie_back tie_refl tie_meet (tie_N12_y (tri z z z) y (tri x (tri y y x) x) x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_z z z y y) (tie_N23_z z z y y))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N12_y x y x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri z z (tri z y y))
    (tri x y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N23_y (tri z z (tri z y y)) x y x) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_TF_yxxx y)) (tie_back tie_refl tie_meet (tie_N23_x y x x y))))) (tie_trans tie_refl
    tie_meet (tie_N12_y y (tri x x x) x (tri y y x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_x x x y x) (tie_N23_x x x y x)))))))))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_TF_yzzz x))) (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) (tri y y x))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z (tri z z x) y
    x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z (tri z z x) y x)) (Nesting.at1 tie_refl
    tie_cong (tie_N23_z z z x y))))))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri
    z z (tri z x y)) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_TF_xyyy y))) (tie_N23_y x x (tri y y y) y)))))))) (tie_N23_y y y y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbB_x in
/-- the twin with the cross tie `YY ~ ZX` at the merge frame, in front of every word: two cubes tie -/
theorem twin_merge_F_YY_ZX (hyp : ∀ (w : Word), R (tri (tri y y x) (tri y y x) w) (tri (tri z z y) (tri x x z) w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_y (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x y y x x))) (tie_trans tie_refl tie_meet (tie_N12_x y (tri y x x) x x)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x x)
    (tie_N23_x y x x x)) (tie_trans tie_refl tie_meet (tie_TF_yxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z z z y x)) (tie_back tie_refl tie_meet (tie_N12_z z z y x)))))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y y (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z z y) (tie_TF_yzzz y))) (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri x
    x (tri x y y)) x x x) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y y)))) (tie_trans
    tie_refl tie_meet (tie_N12_y x (tri x x y) (tri x x x) x) (tie_trans tie_refl tie_meet (tie_N23_y x (tri x x y)
    (tri x x x) x) (tie_N23_x x x y (tri y (tri x x x) x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x y y y (tri y (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x y y y (tri y (tri x x x) x))) (Nesting.at3 tie_refl tie_cong (tie_N23_x y x x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri y y x) y x (tri x x x))) (tie_trans
    tie_refl tie_meet (hyp (tri x x x)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x (tri z z y) x z (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri (tri z z y) x x) z x
    x)))) (tie_trans tie_refl tie_meet (tie_N12_x (tri (tri z z y) x x) (tri z x x) x x) (Nesting.at1 tie_refl
    tie_cong (tie_N12_y z z x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z (tri z y x)
    (tri (tri z x x) x x) x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x z x x x) (tie_N23_x z x x x)) (tie_trans tie_refl tie_meet (tie_TF_zxxx x) (tie_back tie_refl
    tie_meet (tie_N23_y y y z x))))) (tie_back tie_refl tie_meet (tie_N23_y (tri z y x) x (tri y y z) x))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_TF_xyyy z) (tie_back tie_refl
    tie_meet (tie_N23_z z z x z)))) (tie_N12_x z y (tri z (tri z z x) z) x))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z y x (tri z z x) z)) (Nesting.at2 tie_refl tie_cong (tie_TF_xzzz x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y (tri y x x) z)) (tie_N23_x (tri y y y) y x
    z)))) (tie_N23_y z (tri y y y) (tri x x z) x)) (tie_trans tie_refl tie_meet (tie_N23_y z y y (tri y (tri x x z)
    x)) (tie_TF_zyyy (tri y (tri x x z) x))))))) (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z (tri y (tri x x
    z) x)) x) (Nesting.at3 tie_refl tie_cong (tie_N23_z x x (tri y (tri x x z) x) x))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_TF_zxxx (tri z (tri y (tri x x z) x) x)) (tie_back
    tie_refl tie_meet (tie_N23_y y y z (tri z (tri y (tri x x z) x) x)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y y y z (tri z (tri y (tri x x z) x) x))) (tie_back tie_refl tie_meet (tie_N23_z (tri y
    y y) z (tri y (tri x x z) x) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z (tri
    x x z) x)) (tie_back tie_refl tie_meet (tie_N12_y z z (tri x x z) x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (hyp x)) (tie_N23_y (tri y y x) y x x)))) (tie_back tie_refl tie_meet (tie_N12_y (tri y y y)
    (tri y y x) (tri y x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri (tri y y y)
    (tri y y x) y) y x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y (tri y y y) (tri y y x) y x) (tie_N12_y y y (tri (tri y y x) y y) x)) (tie_trans tie_refl tie_meet
    (tie_N23_y y y (tri (tri y y x) y y) x) (Nesting.at3 tie_refl tie_cong (tie_N23_y y (tri y y x) y x)))))))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y x) (tri y y x))) (Nesting.at2
    tie_refl tie_cong (tie_TF_xyyy x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x z (tri
    z x x) (tri y y x))) (tie_trans tie_refl tie_meet (tie_N23_x (tri x z z) z x (tri y y x)) (tie_N12_z x z z (tri x
    x (tri y y x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y x))) (tie_N23_z x z z (tri x (tri x y
    y) x))) (tie_trans tie_refl tie_meet (tie_TF_xzzz (tri x (tri x y y) x)) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y) x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yzzz y)))
    (tie_N23_z y y (tri z z y) x)))) (tie_back tie_refl tie_meet (tie_N23_y y y y (tri z (tri z z y) x))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_z z z y x) (tie_back tie_refl tie_meet (tie_TF_yxxx x)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y y (tri y y y) x (tri x x x))) (tie_back tie_refl tie_meet (tie_N12_y y (tri y y y) x
    (tri x x x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y (tri y y y) y) x x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri y (tri y y y) y) x x x)) (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_N23_y y y y y))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz
  tie_TF_zxxx tie_TF_zyyy tie_pbF_z tie_pbB_y in
/-- the twin with the cross tie `ZZ ~ YX` at the merge frame, in front of every word: two cubes tie -/
theorem twin_merge_F_ZZ_YX (hyp : ∀ (w : Word), R (tri (tri z z y) (tri z z y) w) (tri (tri y y x) (tri x x z) w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z z z z (tri x x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z z z z (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri z z z) z x x))))) (tie_N12_x (tri z z
    z) (tri z x x) y y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_x z x x y) (tie_trans tie_refl tie_meet (tie_N23_x z x x y) (tie_TF_zxxx y)))) (tie_pbB_y (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y (tri z z z) (tri y y (tri y z y)) y y) (tie_N23_y (tri z z z) (tri y y (tri y z y)) y y)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri z z z) y (tri y z y) (tri y y y))) (tie_N23_z (tri
    (tri z z z) y y) y y (tri y y y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_N12_z z z y y)) (tie_N12_y z (tri z z y) y (tri z y (tri y y y)))) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_TF_zyyy y) (tie_back tie_refl tie_meet
    (tie_N23_x x x z y)))) (tie_N23_y z (tri z z y) y (tri x (tri x x z) y))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x z) y)) (tie_back
    tie_refl tie_meet (tie_N12_x y y (tri x x z) y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp
    y)) (tie_N12_y z z (tri z z y) y)))) (tie_back tie_refl tie_meet (tie_N23_z z (tri z z y) (tri z y (tri z z y))
    y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri z z y) z y (tri z z y))) (tie_trans tie_refl tie_meet (hyp
    (tri z z y)) (tie_back tie_refl tie_meet (tie_N23_z (tri y y x) (tri x x z) z y)))) (tie_trans tie_refl tie_meet
    (tie_N12_x y y (tri (tri x x z) z z) y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_z x x z z)) (tie_back
    tie_refl tie_meet (tie_N23_x y x (tri x z z) z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_TF_zyyy z))) (tie_N23_y y z (tri y y z) z)))) (tie_N23_z y y (tri y (tri y y z)
    z) y))))) (tie_N23_y z y (tri z (tri y (tri y y z) z) y) y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_y y y z z) (tie_back tie_refl tie_meet (tie_TF_zxxx z)))) (tie_N23_x z z (tri x x z) y))) (tie_N23_z y z
    (tri x (tri x x z) y) y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z y) (tie_back tie_refl tie_meet
    (tie_TF_zyyy y)))) (tie_N23_y z z (tri y y y) y))) (tie_trans tie_refl tie_meet (tie_TF_yzzz (tri y (tri y y y)
    y)) (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y (tri y y y) y))))))) (tie_back tie_refl tie_meet
    (tie_N23_x z y (tri x x y) (tri y (tri y y y) y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y z (tri y x (tri x x y)) (tri y y y) y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y z (tri y x (tri x x y)) (tri y y y) y)) (tie_back tie_refl tie_meet (tie_N12_y (tri z (tri y x (tri x x
    y)) y) y y y))))))))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_yxxx y)) (tie_N23_z z
    z (tri z y y) y)))) (tie_N23_y z z y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz
  tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the twin with the cross tie `ZZ ~ XY` at the merge frame, in front of every word: two cubes tie -/
theorem twin_merge_F_ZZ_XY (hyp : ∀ (w : Word), R (tri (tri z z y) (tri z z y) w) (tri (tri x x z) (tri y y x) w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_y (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x x))) (tie_back
    tie_refl tie_meet (tie_N23_y z z (tri y x x) x)))) (tie_N12_x z (tri z y (tri y x x)) x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_y z y x x))) (tie_N12_x z (tri y y x) x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z x x (tri (tri y y x) x x) x)) (tie_back tie_refl tie_meet (tie_N12_z x x (tri (tri y y x) x x)
    x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri x x z) (tri y y x) x x)) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (hyp x))) (tie_pbB_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri (tri z z y) (tri z z
    y) x) x x x) (tie_N12_x (tri z z y) (tri z z y) (tri x x x) x)) (tie_trans tie_refl tie_meet (tie_N12_y z z (tri
    (tri z z y) x (tri x x x)) x) (tie_trans tie_refl tie_meet (tie_N23_y z z (tri (tri z z y) x (tri x x x)) x)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y (tri z z y)
    (tri x x x) x) (tie_N23_z y z y (tri x (tri x x x) x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y (tri x x x) x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_yxxx x)) (tie_N23_z z z (tri z y x) x)))) (tie_trans
    tie_refl tie_meet (tie_TF_yzzz (tri z (tri z y x) x)) (tie_back tie_refl tie_meet (tie_N23_x x x y (tri z (tri z y
    x) x)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z
    z (tri x x y) (tri z (tri z y x) x))) (tie_back tie_refl tie_meet (tie_N23_z z (tri z x (tri x x y)) (tri z y x)
    x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z (tri z x (tri x x y)) (tri z y x) x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri z (tri z x (tri x x y)) z) z x x))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_z z (tri z x (tri x x y)) z y) (tie_N23_z z (tri z x (tri x x y)) z y)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_zxxx y)) (tie_back tie_refl tie_meet (tie_N12_y z y (tri y z y)
    (tri z z y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z (tri z y y) y y (tri z z y))
    (tie_N12_y z y y (tri z y (tri z z y)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_z z y z y))) (tie_trans tie_refl tie_meet (tie_N23_y z y y (tri z (tri y z z) y))
    (tie_TF_zyyy (tri z (tri y z z) y))))))))))))))))) (tie_N23_z z x (tri z (tri y z z) y) x))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_N23_z z y z y)) (tie_back tie_refl tie_meet (tie_N12_y z z
    (tri z z y) x))) (tie_trans tie_refl tie_meet (hyp x) (tie_trans tie_refl tie_meet (tie_N23_y (tri x x z) y x x)
    (tie_N12_z x x y (tri y x x)))))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri x z y) (tri y x x)))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z (tri x x (tri x z y)) x x)) (tie_back tie_refl tie_meet
    (tie_N12_y z (tri x x (tri x z y)) x x)))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_TF_zyyy y))) (tie_N23_y z z (tri y y y) y)))) (tie_N23_y y y y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_zxxx tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the twin with the cross tie `YX ~ XY` at the merge frame, in front of every word: two cubes tie -/
theorem twin_merge_F_YX_XY (hyp : ∀ (w : Word), R (tri (tri y y x) (tri x x z) w) (tri (tri x x z) (tri y y x) w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x z z x x))) (tie_N12_x z (tri z x x) y y)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x z x x y) (tie_trans tie_refl tie_meet
    (tie_N23_x z x x y) (tie_TF_zxxx y)))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_y z (tri y y (tri y z y)) x x) (Nesting.at2 tie_refl tie_cong (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z y))) (tie_trans tie_refl
    tie_meet (tie_N12_y y (tri y y z) y x) (tie_N23_y y (tri y y z) y x)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri y y x))) (Nesting.at2 tie_refl tie_cong (tie_TF_xyyy z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x z (tri z x z)
    (tri y y x))) (tie_back tie_refl tie_meet (tie_N12_x (tri x z z) z z (tri y y x)))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z x z z x) (tie_trans tie_refl tie_meet
    (tie_N23_z x z z x) (tie_TF_xzzz x)))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y (tri y y (tri y x x)) z y x))) (tie_trans
    tie_refl tie_meet (tie_N12_x (tri y y (tri y x x)) (tri z y y) x x) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_y y y x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y
    (tri y y x) (tri (tri z y y) x x) x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_x y y x (tri (tri z y y) x x)) (tie_trans tie_refl tie_meet (tie_N23_x y y x (tri (tri
    z y y) x x)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_N12_y z y x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x
    (tri y y x) x)) (tie_back tie_refl tie_meet (tie_N12_z x x (tri y y x) x)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (hyp x)) (tie_trans tie_refl tie_meet (tie_N23_x (tri y y x) x z x) (tie_N12_x y y x
    (tri x z x)))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y (tri y x x) (tri x z
    x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y (tri y y (tri y x x)) z x)) (tie_back
    tie_refl tie_meet (tie_N12_x y (tri y y (tri y x x)) z x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z y (tri y (tri y y (tri y x x)) x) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_xzzz x))) (tie_N23_z y x (tri
    z z x) x))) (tie_back tie_refl tie_meet (tie_N12_x y y (tri z (tri z z x) x) z))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_back tie_refl tie_meet
    (tie_TF_xyyy x)))) (tie_trans tie_refl tie_meet (tie_N23_y (tri y y x) x (tri y y x) z) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y x z) (tie_back tie_refl tie_meet (tie_TF_xzzz z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y y x) x z
    (tri z z z))) (hyp (tri z z z))) (tie_trans tie_refl tie_meet (tie_N12_z x x (tri y y x) (tri z z z)) (tie_trans
    tie_refl tie_meet (tie_N23_z x x (tri y y x) (tri z z z)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N12_y z y x (tri z z z))))))))))))))))))) (tie_trans tie_refl tie_meet (tie_N23_x z (tri z y y) (tri
    z z z) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z z x) (tie_TF_xzzz x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z (tri z y y) y
    (tri y x x))) (tie_back tie_refl tie_meet (tie_N12_y z (tri z y y) y (tri y x x)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y (tri z (tri z y y) y) y x x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y (tri z (tri z y y) y) y x x)) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl
    tie_cong (tie_N23_y z z y y))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the twin with the cross tie `XZ ~ ZX` at the merge frame, in front of every word: two cubes tie -/
theorem twin_merge_F_XZ_ZX (hyp : ∀ (w : Word), R (tri (tri x x z) (tri z z y) w) (tri (tri z z y) (tri x x z) w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_y (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x y y x x))) (tie_N12_x y (tri y x x) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x x)
    (tie_N23_x y x x x)) (tie_trans tie_refl tie_meet (tie_TF_yxxx x) (tie_pbF_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z (tri z y x))) (tie_back tie_refl
    tie_meet (tie_N12_z x x z (tri z y x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri
    x x z) z y x)) (tie_trans tie_refl tie_meet (hyp x) (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x (tri z z y) x z x) (tie_N12_y z z
    x (tri x z x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z (tri z y x) (tri x z x)))
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yxxx x))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z y (tri x x x) (tri x z x))) (tie_N23_x (tri
    z y x) x x (tri x z x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_TF_zyyy x))) (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x z y x (tri z y (tri y y x)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z z z (tri y x x) (tri z y (tri y y x)))) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z x x)) (tie_back tie_refl tie_meet
    (tie_N12_y z z x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_y z y y x))) (tie_back tie_refl tie_meet (tie_N23_z z (tri (tri z z y) x x)
    (tri y y y) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_x (tri z z y) x z (tri y y y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp (tri y y
    y))) (tie_back tie_refl tie_meet (tie_N12_z (tri x x z) z y (tri y y y)))))) (tie_N23_y z (tri (tri x x z) z z)
    (tri y y y) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z (tri x x z) z (tri y (tri
    y y y) x)) (tie_trans tie_refl tie_meet (tie_N23_x z x z (tri z z (tri y (tri y y y) x))) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N12_y y y y x)))) (tie_trans tie_refl tie_meet (tie_TF_xzzz (tri (tri y y y) y x))
    (tie_back tie_refl tie_meet (tie_N23_y y y x (tri (tri y y y) y x)))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z x (tri y y x) (tri (tri y y y) y x))) (Nesting.at2
    tie_refl tie_cong (tie_TF_xyyy x))) (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) (tri (tri y y y) y x))
    (Nesting.at3 tie_refl tie_cong (tie_N23_x z z x (tri (tri y y y) y x))))))))))))))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y y y
    y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_TF_yxxx
  tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the twin with the cross tie `ZY ~ YZ` at the merge frame, in front of every word: two cubes tie -/
theorem twin_merge_F_ZY_YZ (hyp : ∀ (w : Word), R (tri (tri z z y) (tri y y x) w) (tri (tri y y x) (tri z z y) w)) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z
    (tri x x x)))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri x x x)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x y (tri y y (tri y z z)) x x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zxxx z)) (tie_back tie_refl tie_meet (tie_N23_x z
    x x z)))) (tie_trans tie_refl tie_meet (tie_N12_z z (tri x x x) x x) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N12_x x x z x) (tie_trans tie_refl tie_meet (tie_N23_x x x z x) (tie_back tie_refl tie_meet
    (tie_TF_zyyy x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y z z (tri y y x) x)) (hyp x)) (tie_trans tie_refl tie_meet (tie_N12_x y y (tri z z y) x) (tie_N23_x y y
    (tri z z y) x))))) (tie_N23_y y y (tri x (tri z z y) x) x))))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y (tri x (tri z z y) x) x x) (tie_trans tie_refl
    tie_meet (tie_N23_x y (tri x (tri z z y) x) x x) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N12_z x z y x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y (tri x z z) x (tri
    x x x)) (tie_back tie_refl tie_meet (tie_N12_z y x z (tri y x (tri x x x))))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_TF_yxxx x)) (tie_back tie_refl tie_meet (tie_N23_z (tri y x z) z z (tri z y
    x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y x (tri
    z z z) (tri z y x)) (Nesting.at2 tie_refl tie_cong (tie_TF_xzzz z))) (tie_trans tie_refl tie_meet (tie_N23_y y y
    (tri y x z) (tri z y x)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x y y z (tri z y x))) (tie_back tie_refl tie_meet (tie_N23_z (tri y y x) z y
    x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp x)) (tie_trans tie_refl tie_meet (tie_N23_y
    (tri z z y) y x x) (tie_N12_y z z y (tri y x x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z y y (tri z y y) (tri y x x))) (tie_back tie_refl tie_meet (tie_N23_y y (tri
    y z (tri z y y)) x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y z (tri z y
    y)) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_z y y (tri z y y) y))))))))) (tie_N23_y z z y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_zyyy tie_pbF_z tie_pbB_z in
/-- the twin with the cross tie `XX ~ ZY` at the merge frame, behind every word: two cubes tie -/
theorem twin_merge_B_XX_ZY (hyp : ∀ (w : Word), R (tri w (tri x x z) (tri x x z)) (tri w (tri z z y) (tri y y x))) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x x))) (tie_back tie_refl tie_meet
    (tie_N23_z z z (tri z x x) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_TF_xyyy x))) (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z (tri
    x y (tri y y x)) z z) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y y x))) (tie_trans tie_refl tie_meet
    (tie_N12_x x (tri y y y) x z) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y x x)
    (tie_trans tie_refl tie_meet (tie_N23_y y y x x) (tie_back tie_refl tie_meet (tie_TF_xzzz x)))))))) (tie_pbB_z
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_z z (tri x (tri x z (tri z z x)) z) z z) (tie_N23_z z (tri x (tri x z (tri z z x)) z) z z))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z x x (tri z z x) z)) (tie_N23_z (tri x x z) z x z))) (tie_back tie_refl tie_meet (tie_N12_z z
    (tri x x z) (tri z x z) (tri z z z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x (tri
    z (tri x x z) z) z z (tri z z z)) (tie_N12_z z (tri x x z) z (tri x z (tri z z z)))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_TF_xzzz z) (tie_back tie_refl tie_meet (tie_N23_y
    y y x z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z (tri (tri x x z) z z) (tri y y
    x) z)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z (tri x x z) z y (tri y y x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp (tri x x z))) (tie_back tie_refl tie_meet (tie_N12_x
    (tri x x z) x z (tri x x z)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z z (tri (tri x x z) x x) (tri x x z) z)) (tie_back tie_refl
    tie_meet (tie_N12_x (tri z (tri (tri x x z) x x) z) x z z))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N23_x z (tri x x z) x z) (hyp z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z z z y (tri y y x))) (tie_back tie_refl tie_meet (tie_N23_y (tri z z z) y y x))))) (tie_trans tie_refl
    tie_meet (tie_N12_x (tri z z z) (tri y y y) x x) (Nesting.at2 tie_refl tie_cong (tie_N12_y y y x x))))) (tie_N12_x
    (tri z z z) (tri y (tri y y x) x) z z))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_y y y x x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_TF_xzzz x)) (tie_back tie_refl tie_meet (tie_N23_z x z z x))))) (tie_N12_x x (tri z z z) x z)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_trans
    tie_refl tie_meet (tie_N23_z z z x x) (tie_back tie_refl tie_meet (tie_TF_xyyy x))))) (tie_N23_y x x (tri y y x)
    z)))) (tie_back tie_refl tie_meet (tie_N12_x (tri z z z) x (tri y (tri y y x) z) z))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y x z)
    (tie_back tie_refl tie_meet (tie_TF_xzzz z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z
    x z z z)) (tie_back tie_refl tie_meet (tie_N12_z x z z z))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z (tri (tri z z z) x x) (tri x z z) z z)) (Nesting.at1 tie_refl tie_cong (tie_N12_x (tri z z z)
    x (tri x z z) z)))))))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_TF_zyyy z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z
    y y z)) (tie_back tie_refl tie_meet (tie_N12_y z y y z))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y (tri z z z) (tri z y y) z z)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_z z z (tri z y y) y) (tie_N23_z z z (tri z y y) y)))))))))) (tie_N23_y z z y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the twin with the cross tie `XX ~ YZ` at the merge frame, behind every word: two cubes tie -/
theorem twin_merge_B_XX_YZ (hyp : ∀ (w : Word), R (tri w (tri x x z) (tri x x z)) (tri w (tri y y x) (tri z z y))) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_x (tie_pbF_z (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x (tri z z (tri x x x)))) (tie_back
    tie_refl tie_meet (tie_N23_z z (tri z x x) z (tri x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z z (tri z x x) z (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri z (tri z x x) z) z x
    x))))) (tie_N12_x (tri z (tri z x x) z) (tri z x x) x x)) (tie_trans tie_refl tie_meet (tie_N12_z z (tri z x x)
    (tri (tri z x x) x x) x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x z x x x) (tie_N23_x z x x x)) (tie_trans tie_refl tie_meet (tie_TF_zxxx x) (tie_back tie_refl
    tie_meet (tie_N23_y y y z x))))) (tie_back tie_refl tie_meet (tie_N23_y (tri z x x) z (tri y y z) x))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_zyyy z)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x (tri z x x) x (tri x z z) x)) (Nesting.at1 tie_refl tie_cong (tie_N12_x z x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri z (tri x x
    x) x) x z x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_x z x x x) (tie_TF_zxxx x))) (tie_pbF_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z x))) (tie_trans tie_refl
    tie_meet (tie_N12_x y (tri y y z) x z) (tie_N23_x y (tri y y z) x z)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri x x z))) (Nesting.at2 tie_refl tie_cong (tie_TF_xyyy z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x z (tri z x z) (tri x x z))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri x z z) z z (tri x x z))) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z z x) (tie_N23_z x z z x))
    (tie_trans tie_refl tie_meet (tie_TF_xzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y
    y x x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x (tri y y y) x z (tri x x z)) (tie_trans tie_refl tie_meet (hyp (tri y y y)) (tie_back tie_refl
    tie_meet (tie_N23_z (tri y y y) (tri y y x) z y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y y y (tri (tri y y x) z z) y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_N12_x y y z z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y
    (tri y x z) z)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_xzzz z))))))) (tie_trans
    tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y (tri y (tri x
    z (tri z z z)) z) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z y (tri x z (tri z z z)) y x) (tie_N23_z y (tri x z (tri z z z)) y x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y x (tri z z z) (tri z y x))) (tie_N23_z (tri
    y x z) z z (tri z y x))))) (tie_back tie_refl tie_meet (tie_N12_z y (tri y x z) (tri z z (tri z y x)) x))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yxxx x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri y (tri y x z) z) y (tri x x x) x))
    (tie_back tie_refl tie_meet (tie_N12_x (tri (tri y (tri y x z) z) y x) x x x)))))) (tie_pbF_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N12_x (tri y (tri y x z) z) y x x) (tie_trans tie_refl tie_meet (tie_N12_z y (tri y x z)
    (tri y x x) x) (tie_N23_z y (tri y x z) (tri y x x) x)))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y x z)
    (tri z (tri y x x) x)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_y x y x z))) (Nesting.at3 tie_refl tie_cong (tie_N23_x z y x x)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x (tri x (tri y y x) z) y (tri x x x)))
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x (tri y y x)
    z y) (tie_N23_z x (tri y y x) z y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp x)) (tie_back
    tie_refl tie_meet (tie_N12_x x x z (tri x x z))))))) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x x x) (tri x
    x z) (tri x x x)) (tie_trans tie_refl tie_meet (tie_N23_x x x x (tri z (tri x x z) (tri x x x))) (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x z x z (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri z x x) z x x))))))))))))))))))
    (tie_trans tie_refl tie_meet (tie_N12_x (tri z x x) (tri z x x) z x) (tie_trans tie_refl tie_meet (tie_N23_x (tri
    z x x) (tri z x x) z x) (tie_N23_x (tri z x x) z x (tri x z x))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z (tri z x x) (tri x x (tri x z x)) x)) (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_zyyy x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y (tri z (tri z x x) z) z (tri y y x) x)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y (tri (tri z (tri z x x) z) z y) y x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri z (tri z x x) z) z y y) (tie_N12_z z (tri z x x) (tri z y y)
    y)) (tie_trans tie_refl tie_meet (tie_N23_z z (tri z x x) (tri z y y) y) (tie_N23_x z z x (tri z (tri z y y)
    y)))))))))))) (tie_N23_y z z y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the twin with the cross tie `YY ~ XZ` at the merge frame, behind every word: two cubes tie -/
theorem twin_merge_B_YY_XZ (hyp : ∀ (w : Word), R (tri w (tri y y x) (tri y y x)) (tri w (tri x x z) (tri z z y))) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_back tie_refl tie_meet
    (tie_N23_x y y (tri x x x) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_yxxx x))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y
    (tri z z (tri z y x)) x x) (Nesting.at2 tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_z z z y x))) (tie_trans tie_refl tie_meet (tie_N12_x z (tri z z y) x x)
    (tie_N23_x z (tri z z y) x x)))) (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z y) (tri x x x)))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_yzzz y)) (tie_pbB_y (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y x (tri x y y) (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri y x x) x y (tri x x x))) (tie_back
    tie_refl tie_meet (tie_N23_x (tri (tri y x x) x y) y x x))))) (tie_N12_x (tri (tri y x x) x y) (tri y x x) y y))
    (tie_trans tie_refl tie_meet (tie_N23_x (tri (tri y x x) x y) (tri y x x) y y) (tie_trans tie_refl tie_meet
    (tie_N23_x (tri (tri y x x) x y) y x (tri x y y)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_TF_yzzz y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y (tri (tri y x x) x y) y z (tri z z y))) (tie_N12_y (tri y x x) x (tri y y z) (tri z z y))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_xyyy z)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z (tri y x x) z (tri z x z) (tri z z y))) (tie_N23_x (tri (tri y x x) z z) z z (tri z z y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_N12_x y x z z)) (tie_N12_z y (tri x x z) z (tri x z (tri z z y)))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_TF_xzzz y) (tie_back tie_refl tie_meet (tie_N23_y
    y y x y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y (tri (tri x x z) z z) (tri y y
    x) y)) (tie_back tie_refl tie_meet (tie_N12_y y (tri (tri x x z) z z) (tri y y x) y))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y
    (tri x x z) z y) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp y)) (tie_back tie_refl tie_meet
    (tie_N23_y y (tri y y x) y x))))) (tie_N12_x y (tri (tri y y x) y y) (tri y y x) y)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri y y x) y
    x (tri y y x)) (hyp (tri y y x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri y y x)
    (tri x x z) z y)) (tie_back tie_refl tie_meet (tie_N12_z (tri y y x) (tri x x z) z y))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z y (tri (tri y y x) (tri x x z) z) y y)) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_N23_x (tri
    y y x) x z z)) (tie_N23_x y (tri y y x) (tri x z z) z)) (tie_trans tie_refl tie_meet (tie_N23_y y y x (tri x (tri
    x z z) z)) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_z x
    x z z)))))))))))))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y y (tri (tri x x z) z
    z) x)) (tie_trans tie_refl tie_meet (tie_N23_z (tri y y x) (tri x x z) z x) (tie_N23_x (tri y y x) x z (tri z z
    x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_TF_xzzz x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri y y x) x y (tri y x x))) (tie_N12_x y y
    (tri x y y) (tri y x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y (tri y x (tri x y
    y)) x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y x (tri x y y)) x x))
    (Nesting.at1 tie_refl tie_cong (tie_N23_x y y (tri x y y) y)))))))))) (tie_N23_y x x y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the twin with the cross tie `YY ~ ZX` at the merge frame, behind every word: two cubes tie -/
theorem twin_merge_B_YY_ZX (hyp : ∀ (w : Word), R (tri w (tri y y x) (tri y y x)) (tri w (tri z z y) (tri x x z))) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_y (tie_trans tie_refl tie_meet (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x y y x x))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y x x) x)))) (tie_N12_x x
    (tri x y (tri y x x)) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_y (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri x y (tri y x x)) x y y) (tie_trans tie_refl
    tie_meet (tie_N23_x (tri x y (tri y x x)) x y y) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_y x y x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x (tri y y x) x (tri
    x y y)) (tie_N23_x x (tri y y x) x (tri x y y))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_TF_yzzz y))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri y y x) z (tri z z y))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y x (tri y y x) z (tri z z y))) (tie_back tie_refl tie_meet (tie_N23_z (tri x
    (tri y y x) y) z z y))))) (tie_N12_y (tri x (tri y y x) y) (tri z z z) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z y x) (tie_trans tie_refl tie_meet
    (tie_N23_z z z y x) (tie_back tie_refl tie_meet (tie_TF_yxxx x))))) (tie_back tie_refl tie_meet (tie_N12_x (tri x
    (tri y y x) y) y (tri x x x) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x (tri y y x) y x) (tie_N23_y x (tri
    y y x) y x)) (tie_trans tie_refl tie_meet (hyp x) (tie_back tie_refl tie_meet (tie_N23_x x (tri z z y) x z)))))
    (tie_N12_z x (tri (tri z z y) x x) (tri x x x) x)) (tie_trans tie_refl tie_meet (tie_N23_z x (tri (tri z z y) x x)
    (tri x x x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x x x) (tie_trans tie_refl
    tie_meet (tie_TF_zxxx x) (tie_back tie_refl tie_meet (tie_N23_y y y z x)))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x (tri z z y) x (tri y (tri y y z) x))
    (tie_N23_z x z y (tri x x (tri y (tri y y z) x)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y z) x)) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_TF_xyyy z) (tie_back tie_refl tie_meet (tie_N23_z z z x z)))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y (tri z (tri z z x) z) x)) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y x (tri z z x)
    z)) (Nesting.at2 tie_refl tie_cong (tie_TF_xzzz x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y y y (tri y x x) z)) (tie_N23_x (tri y y y) y x z)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N23_y z (tri y y y) (tri x x z) x) (tie_N23_y z y y (tri y (tri x x z) x))) (tie_trans tie_refl
    tie_meet (tie_TF_zyyy (tri y (tri x x z) x)) (tie_back tie_refl tie_meet (tie_N23_x x x z (tri y (tri x x z)
    x))))))) (tie_back tie_refl tie_meet (tie_N23_x x z (tri x x z) (tri y (tri x x z) x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri z x (tri x x z)) (tri x x z)
    x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_TF_zxxx z) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y z z)) (tie_back tie_refl tie_meet (tie_N12_y y y z z))))) (tie_N12_z (tri y y y) z y (tri x x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp (tri y y y))) (tie_back tie_refl tie_meet (tie_N12_y
    (tri y y y) y x (tri y y x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x (tri (tri
    y y y) y y) (tri y y x) x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri x (tri (tri y
    y y) y y) x) y x x)) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y x (tri y y y) y x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x y y
    y)))))))))))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x y (tri y y y)) x
    x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x x (tri y y y) y))))))) (tie_N23_y y y y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz
  tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbF_z tie_pbB_z in
/-- the twin with the cross tie `ZZ ~ YX` at the merge frame, behind every word: two cubes tie -/
theorem twin_merge_B_ZZ_YX (hyp : ∀ (w : Word), R (tri w (tri z z y) (tri z z y)) (tri w (tri y y x) (tri x x z))) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_y (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y y z (tri x x x)))) (tie_back
    tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x y (tri y y (tri y z z)) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_TF_zxxx z)) (tie_back tie_refl tie_meet (tie_N23_x z x x z)))) (tie_trans tie_refl tie_meet
    (tie_N12_z z (tri x x x) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x x z x)
    (tie_trans tie_refl tie_meet (tie_N23_x x x z x) (tie_back tie_refl tie_meet (tie_TF_zyyy x)))))))) (tie_pbB_z
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x y (tri z (tri z y (tri y y x)) x) z z) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z (tri z y (tri y y x)) x z) (tie_N23_x z (tri z y (tri y y x)) x
    z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z z (tri y y x) (tri x x z))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (hyp (tri z z y))) (tie_back tie_refl tie_meet (tie_N12_z (tri z z
    y) z y (tri z z y)))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri (tri z z y) z
    z) (tri z z y) z)) (tie_trans tie_refl tie_meet (tie_N23_z (tri y (tri (tri z z y) z z) y) z y z) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y (tri z z y) z y) (hyp y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y x (tri x x z))) (tie_back tie_refl
    tie_meet (tie_N23_x (tri y y y) x x z)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z
    (tri y y y) (tri x x x) z (tri z y z)) (tie_N23_z (tri y y y) (tri x x x) z (tri z y z))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri y y y) x x (tri z z (tri z y z)))) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yxxx z))) (tie_back tie_refl tie_meet
    (tie_N23_y (tri (tri y y y) x x) x x (tri x x z))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x (tri y y y) x (tri x y x) (tri x x z)) (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_TF_yzzz x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z
    (tri y y y) y (tri z z x) (tri x x z))) (tie_trans tie_refl tie_meet (tie_N23_z (tri (tri y y y) y z) z x (tri x x
    z)) (Nesting.at1 tie_refl tie_cong (tie_N12_y y y y z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_TF_zxxx z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y (tri y (tri y y y) z) z y (tri y z z))) (tie_N12_z y (tri y y y) (tri z y y) (tri y z z)))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y (tri (tri y y y) z (tri z y y)) z z)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri (tri y y y) z (tri z y y)) z z)) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y (tri y y y) (tri z y y) y) (tie_N23_y y y y (tri z
    (tri z y y) y))))))))))))))) (tie_N23_y z z y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_yzzz
  tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the twin with the cross tie `ZZ ~ XY` at the merge frame, behind every word: two cubes tie -/
theorem twin_merge_B_ZZ_XY (hyp : ∀ (w : Word), R (tri w (tri z z y) (tri z z y)) (tri w (tri x x z) (tri y y x))) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbF_x (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_back tie_refl tie_meet (tie_N23_x x x
    (tri x x x) x)))) (tie_N12_x x (tri x x (tri x x x)) z z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_pbB_y (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri (tri x x (tri x x x)) x z) y x x) (tie_trans tie_refl
    tie_meet (tie_N12_z (tri x x (tri x x x)) x (tri y y x) x) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_x x x x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x (tri x x
    x) (tri x z (tri y y x)) x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x (tri x x x) x z (tri y y x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp
    (tri x x x))) (tie_back tie_refl tie_meet (tie_N12_z (tri x x x) z y (tri z z y))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri (tri x x x) z z) (tri z z y) x)) (tie_N23_z (tri x (tri
    (tri x x x) z z) y) z y x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (Nesting.at2 tie_refl tie_cong (tie_N12_x x x z z))) (tie_trans tie_refl tie_meet (tie_N12_y x (tri x
    (tri x x z) z) z (tri z y x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy z)) (tie_back tie_refl tie_meet (tie_N23_y z y y z)))))
    (tie_N12_z z (tri y y y) y z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_y y y z y) (tie_trans tie_refl tie_meet (tie_N23_y y y z y) (tie_back tie_refl tie_meet
    (tie_TF_zxxx y))))) (tie_N23_x z z (tri x x y) z)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z x z (tri x (tri x x y) z) (tri z y x))) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_x x x y z) (tie_back tie_refl tie_meet (tie_TF_yzzz z))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri x z z) y (tri z z z) (tri z y x))) (tie_N23_z (tri
    (tri x z z) y z) z z (tri z y x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_z x z y z)) (tie_trans tie_refl tie_meet (tie_N12_z x
    (tri z z y) z (tri z z (tri z y x))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_TF_yxxx x)) (tie_back tie_refl tie_meet (tie_N23_x y x x x)))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri (tri z z y) z z) (tri x x x)
    x)) (tie_back tie_refl tie_meet (tie_N12_y x (tri (tri z z y) z z) (tri x x x) x))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x (tri z z y)
    z y) (hyp x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri x x z) y x)) (tie_back
    tie_refl tie_meet (tie_N12_y x (tri x x z) y x))))) (tie_N12_x (tri x (tri x x z) y) y (tri x x x) x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N12_x x x z y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_TF_yxxx x) (tie_back tie_refl tie_meet (tie_N23_z z z y x)))) (tie_N12_y (tri x x x) z (tri z (tri z
    z y) x) x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z y (tri z z y) x))
    (Nesting.at2 tie_refl tie_cong (tie_TF_yzzz y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x z x (tri x y y) x)) (tie_N23_y (tri z x x) x y x)))) (tie_back tie_refl tie_meet (tie_N12_x (tri x x x)
    (tri z x x) (tri y y x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri (tri x x x)
    (tri z x x) x) y x x)) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_N23_x (tri x x x) z x
    x))))))))))) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x x x) (tri x x x) z) (tie_back tie_refl tie_meet
    (tie_N12_x x x x (tri z (tri x x x) z)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x x z) (tie_TF_zxxx z))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y (tri x x x) x y (tri y z z))) (tie_N12_x x x (tri x y y) (tri y z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri x x (tri x y y)) z z)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x x (tri x y y)) z z)) (Nesting.at1 tie_refl
    tie_cong (tie_N23_x x x (tri x y y) y)))))))) (tie_N23_y x x y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_TF_yxxx
  tie_TF_yzzz tie_TF_zyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_z in
/-- the twin with the cross tie `YX ~ XY` at the merge frame, behind every word: two cubes tie -/
theorem twin_merge_B_YX_XY (hyp : ∀ (w : Word), R (tri w (tri y y x) (tri x x z)) (tri w (tri x x z) (tri y y x))) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x x) x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_TF_yxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y x)) (tie_back
    tie_refl tie_meet (tie_N12_z z z y x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y
    (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_z y z z y) (tie_TF_yzzz y))) (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y y))) (tie_N12_y x (tri x x y) x x)))
    (tie_back tie_refl tie_meet (tie_N23_x x x (tri (tri x x y) y x) x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x x x (tri (tri x x y) y x) x)) (Nesting.at2 tie_refl tie_cong (tie_N12_y x x y x)))))
    (tie_N12_x (tri x x x) (tri x (tri x y y) x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri
    x (tri x y y) x) x z z) (tie_trans tie_refl tie_meet (tie_N12_x x (tri x y y) (tri x x z) z) (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y x (tri x x z)) (hyp x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri x x z) y x)) (tie_back tie_refl
    tie_meet (tie_N12_y x (tri x x z) y x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y
    x (tri x (tri x x z) y) x z) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z y)
    (tie_back tie_refl tie_meet (tie_TF_zyyy y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y x z (tri y y y) (tri y x z))) (tie_N23_y (tri x z y) y y (tri y x z))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_y x z y (tri y y (tri y x z))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_xzzz z))) (tie_back tie_refl tie_meet (tie_N23_x x (tri z y
    y) z (tri z z z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x x (tri z y y) z (tri z z z))) (tie_back tie_refl tie_meet (tie_N23_z (tri x (tri z y y) x) z z z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri x (tri z y y) x) z z z)) (Nesting.at1
    tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_N23_y x z y x))))))))) (tie_N23_z (tri x x x) (tri x z (tri
    y y x)) z x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z
    (tri x x x) x (tri y y x) (tri z z x))) (Nesting.at1 tie_refl tie_cong (tie_N12_x x x x z))) (tie_trans tie_refl
    tie_meet (tie_N12_z x (tri x x x) (tri y y x) (tri z z x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_x x x z (tri y y x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp x)) (tie_back
    tie_refl tie_meet (tie_N12_y x y x (tri x x z))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x (tri x y y) (tri x x z) (tri z z x)))
    (tie_N23_x (tri x (tri x y y) x) x z (tri z z x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_TF_xzzz x)) (tie_back tie_refl tie_meet (tie_N23_y (tri x (tri x y y) x) x y (tri y x x))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x (tri x y y) (tri x y y) (tri y x x)) (tie_back
    tie_refl tie_meet (tie_N23_y x (tri (tri x y y) x (tri x y y)) x x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y x (tri (tri x y y) x (tri x y y)) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_x x (tri x y y) (tri x y y) y) (tie_N23_y x x y (tri x (tri x y y) y))))))))))))))
    (tie_N23_y x x y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_TF_zyyy tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the twin with the cross tie `XZ ~ ZX` at the merge frame, behind every word: two cubes tie -/
theorem twin_merge_B_XZ_ZX (hyp : ∀ (w : Word), R (tri w (tri x x z) (tri z z y)) (tri w (tri z z y) (tri x x z))) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbF_x (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x x x (tri x x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x x x x (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri x x x) x x x))))) (tie_trans tie_refl
    tie_meet (tie_N12_x (tri x x x) (tri x x x) y y) (tie_N23_x (tri x x x) (tri x x x) y y))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N23_x (tri x x x) x x (tri x y y)) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_TF_yzzz y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y
    (tri x x x) x z (tri z z y))) (tie_N12_x x x (tri x y z) (tri z z y))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yzzz z))) (tie_trans tie_refl
    tie_meet (tie_N23_z x y (tri z z z) (tri z z y)) (Nesting.at3 tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x (tri
    z z z) (tri z z y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_xzzz z)) (tie_back
    tie_refl tie_meet (tie_N12_y x y (tri y x z) (tri z z y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x (tri x y y) y z (tri z z y))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x)) (tie_trans
    tie_refl tie_meet (tie_TF_xyyy x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_N12_x (tri z z z) x z (tri z z y))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (hyp (tri z z z)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x (tri z z z) (tri z z y) x z)) (tie_N12_z z z (tri (tri z z y) x x) z))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_y z z
    x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z (tri z y x) x)) (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yxxx x)))))) (tie_trans tie_refl tie_meet (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z (tri z (tri y x (tri x x x)) x) x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x z (tri y x (tri x x x)) z x) (tie_N23_x z (tri y x (tri x x x)) z x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x z y (tri x x x) (tri x z x))) (tie_N23_x (tri z y x) x x (tri x z
    x))))) (tie_back tie_refl tie_meet (tie_N12_x z (tri z y x) (tri x x (tri x z x)) x)))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_zyyy x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y (tri z (tri z y x) x) z (tri y y x) x)) (tie_back tie_refl tie_meet
    (tie_N12_y (tri (tri z (tri z y x) x) z y) y x x)))))) (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y (tri
    z (tri z y x) x) z y y) (tie_trans tie_refl tie_meet (tie_N12_x z (tri z y x) (tri z y y) y) (tie_N23_x z (tri z y
    x) (tri z y y) y)))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri z y x) (tri x (tri z y y) y)))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z y x))) (Nesting.at3
    tie_refl tie_cong (tie_N23_y x z y y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x (tri x (tri z z y) x) z (tri y y y))) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x (tri z z y) x z) (tie_N23_x x (tri z z y) x z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (hyp x)) (tie_back tie_refl tie_meet (tie_N12_x x x z
    (tri z z y))))))) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x x x) (tri z z y) (tri y y y)) (tie_N23_x x x x
    (tri z (tri z z y) (tri y y y))))))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z x y (tri z z y) (tri y y y))) (tie_back tie_refl tie_meet (tie_N23_y x (tri y z (tri
    z z y)) y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri y z (tri z z y)) y y))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_yzzz y))
    (tie_N23_x x x (tri x y y) y))))))))) (tie_N23_y x x y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_TF_yxxx
  tie_TF_zxxx tie_TF_zyyy tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the twin with the cross tie `ZY ~ YZ` at the merge frame, behind every word: two cubes tie -/
theorem twin_merge_B_ZY_YZ (hyp : ∀ (w : Word), R (tri w (tri z z y) (tri y y x)) (tri w (tri y y x) (tri z z y))) :
    R (tri x x x)
      (tri y y y) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_x (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri z z (tri x x x)))) (tie_back
    tie_refl tie_meet (tie_N23_z x (tri x x x) z (tri x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z x (tri x x x) z (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri x (tri x x x) z) z x
    x))))) (tie_trans tie_refl tie_meet (tie_N12_x (tri x (tri x x x) z) (tri z x x) x x) (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (tie_N23_x z x x x)
    (tie_TF_zxxx x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri x (tri x x x) z) y
    (tri y z x) x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri (tri x (tri x x x) z) y
    y) y x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y
    (tri x (tri x x x) z) y y z) (tie_N12_z x (tri x x x) (tri y y y) z)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x x x z (tri y y y))) (tie_back tie_refl tie_meet (tie_N23_x z z
    (tri x x z) (tri y y y)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_zxxx z)) (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z y (tri y z z) (tri y y y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri z y y) (tri y z z) y y)) (tie_back
    tie_refl tie_meet (tie_N12_y (tri z y y) (tri y z z) y y))))) (tie_trans tie_refl tie_meet (tie_N12_y (tri (tri z
    y y) (tri y z z) y) y x x) (tie_N12_y (tri z y y) (tri y z z) (tri y y x) x))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_z y z y (tri y y x)) (hyp y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z y (tri y y x) z y)) (tie_back tie_refl tie_meet (tie_N12_z y (tri y y x) z y))))) (tie_N23_z (tri z y
    y) (tri y (tri y y x) z) y x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_y y y x z) (tie_back tie_refl tie_meet (tie_TF_xzzz z)))) (tie_back tie_refl tie_meet (tie_N12_z
    (tri z y y) x (tri z z z) (tri z y x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N23_z (tri (tri z y y) x z) z z (tri z y x)) (Nesting.at1 tie_refl tie_cong (tie_N12_y z y
    x z))) (tie_trans tie_refl tie_meet (tie_N12_z z (tri y y x) z (tri z z (tri z y x))) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx x)) (tie_back tie_refl tie_meet
    (tie_N23_x y x x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y z (tri (tri y y x) z z) (tri x x x) x)) (tie_back tie_refl tie_meet (tie_N12_y z (tri (tri y y x) z z)
    (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri z (tri (tri y y x) z z)
    y) x x x)) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_N23_z z (tri y y x) z y))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (hyp z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z
    z z y (tri y y x))) (tie_back tie_refl tie_meet (tie_N23_y (tri z z z) y y x))))) (tie_N12_x (tri z z z) (tri y y
    y) x x)) (tie_trans tie_refl tie_meet (tie_N12_z z z (tri (tri y y y) x x) x) (tie_trans tie_refl tie_meet
    (tie_N23_z z z (tri (tri y y y) x x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x z (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z y y x))))))))))
    (tie_back tie_refl tie_meet (tie_N12_x x (tri z y (tri y y x)) x z)))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_z (tri x (tri z y (tri y y x)) x) x x x) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_TF_zyyy x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z x)) (tie_back tie_refl
    tie_meet (tie_N12_x x x z x))))) (tie_back tie_refl tie_meet (tie_N12_z x (tri x x x) x x)))) (tie_N12_x (tri x
    (tri x x x) z) x (tri x z x) x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_TF_zyyy x))) (tie_back tie_refl tie_meet (tie_N12_y (tri x (tri x x x)
    z) z (tri y y x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri (tri x (tri x x x)
    z) z y) y x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y (tri x (tri x x x) z) z y y) (tie_N12_z x (tri x x x) (tri z y y) y)) (tie_trans tie_refl tie_meet
    (tie_N23_z x (tri x x x) (tri z y y) y) (tie_N23_x x x x (tri z (tri z y y) y)))))))))))) (tie_N23_y z z y y)))

end tw

end Tristar3
