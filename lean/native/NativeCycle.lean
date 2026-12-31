module

prelude
public import NativeTwin

/-!
# The law with the other clauses, with the squares tied at the letters

The twin (`NativeTwin`) with the squares tied at the letters as premises, `bb.a ~ cc.a` (`hub_<b><c>_<a>`): it ties each congruence of
two contexts at each letter, in front and behind (`twin_cycle_<frame>_<F or B>_<PQ>_<RS>_<a>`).
`twin_cycle_hub_<b><c>_<a>` takes the pull at one pair as its premise (`pb`) instead.

A *fold tie* is a congruence of two contexts, `[P Q w] ~ [R S w]` or `[w P Q] ~ [w R S]`, that the heap identifies,
and a *cross tie* one that it separates. `X`, `Y`, `Z` are the words of the frame named: `x`, `y`, `z` at the
*letters* frame, `xxz`, `yyx`, `zzy` at the *merge* frame and `xxy`, `zzx`, `yyz` at the *mirror* frame. A *hub* is
the tie of two squares, `aa.w ~ bb.w`.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}

section twc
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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_pbB_y in
/-- the twin with the pull-back along the cube map at one pair, a premise (`pb`): the hub `xx.x ~ yy.x`, the twin's
own `x^6.xxx ~ y^6.xxx` read back -/
theorem twin_cycle_hub_xy_x (pb : R (tri (tri x x x) (tri x x x) (tri x x x)) (tri (tri y y y) (tri y y y) (tri x x x)) → R (tri x x x) (tri y y x)) :
    R (tri x x x)
      (tri y y x) :=
  (pb (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x (tri x x x) (tri x x x) x x)) (tie_back tie_refl tie_meet (tie_N12_x (tri x x x) (tri x x x) x
    x))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_y (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri (tri x x x) (tri x x x) x) y y y) (tie_N12_x (tri x
    x x) (tri x x x) (tri y y y) y)) (tie_trans tie_refl tie_meet (tie_N23_x (tri x x x) (tri x x x) (tri y y y) y)
    (tie_back tie_refl tie_meet (tie_N12_x (tri x x x) x x (tri x (tri y y y) y))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_x x x x x)) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_y x y y y) (tie_trans tie_refl tie_meet (tie_TF_xyyy y) (tie_back tie_refl
    tie_meet (tie_N23_z z z x y)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri x (tri
    x x x) x) x (tri z z x) y)) (tie_N12_x x (tri x x x) (tri x z (tri z z x)) y)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_TF_xzzz x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri x x x) x y (tri y x x))) (tie_N12_x x x
    (tri x y y) (tri y x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x (tri x x (tri x y y)) x x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_TF_yzzz y)) (tie_back tie_refl tie_meet (tie_N23_z y z z y)))) (tie_N12_y y (tri z z z) y x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z y y) (tie_trans
    tie_refl tie_meet (tie_N23_z z z y y) (tie_back tie_refl tie_meet (tie_TF_yxxx y))))) (tie_N23_x y y (tri x x y)
    x))))) (tie_trans tie_refl tie_meet (tie_N23_y x y (tri x (tri x x y) x) x) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x y x)
    (tie_back tie_refl tie_meet (tie_TF_yzzz x)))) (tie_N23_z y y (tri z z x) x)))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_TF_xyyy (tri z (tri z z x) x)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z z z x (tri z (tri z z x) x))) (tie_back tie_refl tie_meet (tie_N12_z z z x (tri z (tri z z x)
    x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri z z
    z) x (tri z z x) x)) (Nesting.at2 tie_refl tie_cong (tie_TF_xzzz x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y (tri z z z) y (tri y x x) x)) (tie_N23_x (tri (tri z z z) y y) y x x)))))) (tie_N23_y
    x (tri (tri z z z) y y) (tri x x x) y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri
    z z z) y (tri y (tri x x x) y))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x x y)
    (tie_trans tie_refl tie_meet (tie_TF_yxxx y) (tie_back tie_refl tie_meet (tie_N23_z z z y y))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri x (tri z z z) y) y (tri
    z z y) y)) (Nesting.at2 tie_refl tie_cong (tie_TF_yzzz y))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x (tri x (tri z z z) y) x (tri x y y) y)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y (tri (tri x (tri z z z) y) x x) x y y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri x (tri z z z) y) x x y) (tie_N12_y x (tri z z z) (tri x x x)
    y)) (tie_trans tie_refl tie_meet (tie_N23_y x (tri z z z) (tri x x x) y) (Nesting.at3 tie_refl tie_cong (tie_N23_x
    y x x y))))))))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_TF_yxxx y)) (tie_back tie_refl
    tie_meet (tie_N23_z x (tri z z z) z (tri z y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z x (tri z z z) z (tri z y y))) (tie_back tie_refl tie_meet (tie_N23_z (tri x
    (tri z z z) z) z y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri x (tri z z z) z)
    z y y)) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_N23_z x z z z)))))))) (tie_trans
    tie_refl tie_meet (tie_N12_z (tri x z (tri z z z)) z x x) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_TF_xzzz z) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x z)) (tie_back
    tie_refl tie_meet (tie_N12_y y y x z)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z
    (tri y y y) x (tri z z x) x) (Nesting.at2 tie_refl tie_cong (tie_TF_xzzz x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y (tri y y y) y (tri y x x) x)) (tie_trans tie_refl tie_meet (tie_N23_x (tri
    (tri y y y) y y) y x x) (tie_N12_y (tri y y y) y y (tri x x x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_pbF_y in
/-- the twin with the pull-back along the cube map at one pair, a premise (`pb`): the hub `xx.x ~ zz.x`, the twin's
own `x^6.xxx ~ z^6.xxx` read back -/
theorem twin_cycle_hub_xz_x (pb : R (tri (tri x x x) (tri x x x) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x)) → R (tri x x x) (tri z z x)) :
    R (tri x x x)
      (tri z z x) :=
  (pb (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri x x x)
    (tri x x x) x x)) (tie_back tie_refl tie_meet (tie_N12_x (tri x x x) (tri x x x) x x))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_x x x (tri x x x) x) (tie_N23_x x x (tri x x x) x))) (tie_back tie_refl tie_meet (tie_N23_x y y x (tri x
    (tri x x x) x))))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y x x) (tri x (tri x x x) x)))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_xzzz x))) (tie_trans tie_refl
    tie_meet (tie_N23_z y x (tri z z x) (tri x (tri x x x) x)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z x (tri x (tri x x x) x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_xyyy (tri x (tri x x x) x))) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x
    y y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_TF_yxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y x)) (tie_back tie_refl
    tie_meet (tie_N12_z z z y x))))) (tie_back tie_refl tie_meet (tie_N12_y y (tri z z z) x x)))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z z y) (tie_trans tie_refl
    tie_meet (tie_TF_yzzz y) (tie_back tie_refl tie_meet (tie_N23_x x x y y))))) (tie_trans tie_refl tie_meet
    (tie_N12_y x (tri x x y) x x) (tie_N23_y x (tri x x y) x x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x y) (tri y x x))) (Nesting.at2 tie_refl tie_cong
    (tie_TF_yxxx y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x z (tri z y y) (tri y x
    x))) (tie_N23_y (tri x z z) z y (tri y x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_xzzz x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x (tri x z z) z z (tri z z x))) (tie_N12_z x z (tri z x z) (tri z z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_TF_xyyy z))) (tie_back tie_refl tie_meet (tie_N12_y x x (tri y y z) (tri z z x)))) (tie_trans
    tie_refl tie_meet (tie_N23_y (tri x x y) y z (tri z z x)) (tie_N12_y x x y (tri y z (tri z z x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y)
    (tri y z (tri z z x)))) (tie_back tie_refl tie_meet (tie_N23_y y (tri x x (tri x y y)) z (tri z z x)))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yzzz y)) (tie_back
    tie_refl tie_meet (tie_N23_z y z z y)))) (tie_N12_y y (tri z z z) y z)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z y y) (tie_trans tie_refl tie_meet (tie_N23_z z z y
    y) (tie_back tie_refl tie_meet (tie_TF_yxxx y))))) (tie_N23_x y y (tri x x y) z)))) (tie_trans tie_refl tie_meet
    (tie_N23_y y y (tri x (tri x x y) z) (tri z z x)) (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong
    (tie_N23_x x x y z)))))))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yzzz z))))
    (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z z) (tri z z x)) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z z (tri z z x))) (tie_back tie_refl tie_meet
    (tie_N23_z (tri z z z) z z x)))))))) (tie_trans tie_refl tie_meet (tie_N12_x (tri z z z) (tri z z z) x x)
    (tie_N23_x (tri z z z) (tri z z z) x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_pbB_x in
/-- the twin with the pull-back along the cube map at one pair, a premise (`pb`): the hub `yy.x ~ zz.x`, the twin's
own `y^6.xxx ~ z^6.xxx` read back -/
theorem twin_cycle_hub_yz_x (pb : R (tri (tri y y y) (tri y y y) (tri x x x)) (tri (tri z z z) (tri z z z) (tri x x x)) → R (tri y y x) (tri z z x)) :
    R (tri y y x)
      (tri z z x) :=
  (pb (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N23_y (tri y y y) y y (tri x x x)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x y y x x))) (tie_N12_x y (tri y x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x x) (tie_N23_x y x x
    x)) (tie_trans tie_refl tie_meet (tie_TF_yxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z z z y x)) (tie_back tie_refl tie_meet (tie_N12_z z z y x)))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y y (tri z z z) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_z y z z y))))))
    (tie_TF_yzzz y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y y y) y x (tri x y
    y))) (tie_trans tie_refl tie_meet (tie_N12_y y y (tri y x x) (tri x y y)) (tie_back tie_refl tie_meet (tie_N23_x y
    (tri y y (tri y x x)) y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_xzzz x)) (tie_back tie_refl tie_meet (tie_N23_z x z z x))))
    (tie_N12_x x (tri z z z) x y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_z z z x x) (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_back tie_refl tie_meet
    (tie_TF_xyyy x))))) (tie_N23_y x x (tri y y x) y)))) (tie_N23_x y x (tri y (tri y y x) y) y)) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_y y y x y) (tie_back tie_refl tie_meet (tie_TF_xzzz y)))) (tie_N23_z x x (tri z z y)
    y))) (tie_trans tie_refl tie_meet (tie_TF_yxxx (tri z (tri z z y) y)) (tie_back tie_refl tie_meet (tie_N23_z z z y
    (tri z (tri z z y) y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z z z y (tri z (tri z z y) y))) (tie_back tie_refl tie_meet (tie_N23_z (tri z
    z z) y (tri z z y) y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_yzzz y)) (tie_trans
    tie_refl tie_meet (tie_N23_x (tri z z z) x (tri x y y) y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x (tri x y y) x x)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y x)
    (tie_N23_y x y y x)) (tie_trans tie_refl tie_meet (tie_TF_xyyy x) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z z z x x)) (tie_back tie_refl tie_meet (tie_N12_z z z x x))))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x x (tri z z z) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_z x z z x)))))
    (tie_trans tie_refl tie_meet (tie_TF_xzzz x) (tie_back tie_refl tie_meet (tie_N23_y y y x x)))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri z z z) x (tri y y x)
    x)) (Nesting.at2 tie_refl tie_cong (tie_TF_xyyy x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z (tri z z z) z (tri z x x) x)) (tie_trans tie_refl tie_meet (tie_N23_x (tri (tri z z z) z z) z x x)
    (tie_N12_z (tri z z z) z z (tri x x x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_pbB_x in
/-- the twin with the pull-back along the cube map at one pair, a premise (`pb`): the hub `xx.y ~ yy.y`, the twin's
own `x^6.yyy ~ y^6.yyy` read back -/
theorem twin_cycle_hub_xy_y (pb : R (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri y y y) (tri y y y) (tri y y y)) → R (tri x x y) (tri y y y)) :
    R (tri x x y)
      (tri y y y) :=
  (pb (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x (tri x x x) x x (tri y y y))) (tie_back tie_refl tie_meet (tie_N23_y (tri (tri x x x) x x) x y
    y))) (tie_trans tie_refl tie_meet (tie_N12_x (tri x x x) x (tri x y y) y) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yzzz y))) (tie_back tie_refl tie_meet
    (tie_N12_z (tri x x x) y (tri z z y) y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_N12_x x x y z)) (tie_back tie_refl tie_meet (tie_N12_z (tri x (tri x x y) z) z y y)))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x y z) (tie_back tie_refl tie_meet (tie_TF_yzzz z))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri y z (tri z z z)) z x x)
    (tie_trans tie_refl tie_meet (tie_N23_z (tri y z (tri z z z)) z x x) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_z y z z z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y
    (tri z z z) z (tri z x x)) (tie_N23_z y (tri z z z) z (tri z x x))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_xyyy x))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y z z (tri x y
    (tri y y x)))) (tie_back tie_refl tie_meet (tie_N23_x (tri y z z) z y (tri y y x)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x (tri y z z) z y (tri y y x))) (tie_back tie_refl tie_meet (tie_N23_y (tri
    (tri y z z) z x) y y x))))) (tie_N12_x (tri (tri y z z) z x) (tri y y y) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet
    (tie_N23_y y y x x) (tie_back tie_refl tie_meet (tie_TF_xzzz x))))) (tie_N23_z (tri (tri y z z) z x) x (tri z z x)
    x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri y z z) z x (tri z (tri z z x) x))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_TF_xyyy x)) (tie_back tie_refl tie_meet (tie_N23_y x y y x)))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y z z) (tri z x x) (tri y y y) x)) (tie_trans
    tie_refl tie_meet (tie_N12_z y z (tri (tri z x x) x (tri y y y)) x) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri z x x) x y y)) (tie_N12_x z x (tri x y y)
    y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yzzz y)))
    (tie_N23_z z y (tri z z y) y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx (tri z (tri
    z z y) y))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z x x (tri z z y) y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_TF_xzzz y) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y
    y x y)) (tie_back tie_refl tie_meet (tie_N12_y y y x y))))) (tie_back tie_refl tie_meet (tie_N12_x x (tri y y y) y
    y)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y y x)
    (tie_trans tie_refl tie_meet (tie_TF_xyyy x) (tie_back tie_refl tie_meet (tie_N23_z z z x x))))) (tie_trans
    tie_refl tie_meet (tie_N12_x z (tri z z x) y y) (tie_N23_x z (tri z z x) y y))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y x (tri z z x) (tri x y y))) (Nesting.at2
    tie_refl tie_cong (tie_TF_xzzz x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y (tri y
    x x) (tri x y y))) (tie_N23_x (tri y y y) y x (tri x y y)))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y y y) (tri x x (tri
    x y y)) x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_y y y y y)))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yzzz y))) (tie_trans tie_refl tie_meet
    (tie_N23_z (tri (tri y y y) y y) y (tri z z y) x) (tie_N12_y (tri y y y) y y (tri z (tri z z y) x))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_z z z y x) (tie_back tie_refl tie_meet (tie_TF_yxxx x)))) (tie_back tie_refl tie_meet (tie_N23_y (tri y y
    y) (tri y y y) x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri y y y)
    (tri y y y) x (tri x x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri (tri y y y)
    (tri y y y) y) x x x)) (tie_back tie_refl tie_meet (tie_N12_x (tri (tri y y y) (tri y y y) y) x x x))))))))))))))
    (tie_trans tie_refl tie_meet (tie_N12_y (tri y y y) (tri y y y) y y) (tie_N23_y (tri y y y) (tri y y y) y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_pbB_x in
/-- the twin with the pull-back along the cube map at one pair, a premise (`pb`): the hub `xx.y ~ zz.y`, the twin's
own `x^6.yyy ~ z^6.yyy` read back -/
theorem twin_cycle_hub_xz_y (pb : R (tri (tri x x x) (tri x x x) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y)) → R (tri x x y) (tri z z y)) :
    R (tri x x y)
      (tri z z y) :=
  (pb (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N23_x (tri x x x) x x (tri y y y)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_y x x y y))) (tie_N12_y x (tri x y y) x x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y
    x)) (tie_trans tie_refl tie_meet (tie_TF_xyyy x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z z z x x)) (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x x (tri z z z) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_z x z z x))))))
    (tie_TF_xzzz x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri x x x) x y (tri y x
    x))) (tie_trans tie_refl tie_meet (tie_N12_x x x (tri x y y) (tri y x x)) (tie_back tie_refl tie_meet (tie_N23_y x
    (tri x x (tri x y y)) x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yzzz y)) (tie_back tie_refl tie_meet (tie_N23_z y z z y))))
    (tie_N12_y y (tri z z z) y x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_z z z y y) (tie_trans tie_refl tie_meet (tie_N23_z z z y y) (tie_back tie_refl tie_meet
    (tie_TF_yxxx y))))) (tie_N23_x y y (tri x x y) x)))) (tie_N23_y x y (tri x (tri x x y) x) x)) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_x x x y x) (tie_back tie_refl tie_meet (tie_TF_yzzz x)))) (tie_N23_z y y (tri z z x)
    x))) (tie_trans tie_refl tie_meet (tie_TF_xyyy (tri z (tri z z x) x)) (tie_back tie_refl tie_meet (tie_N23_z z z x
    (tri z (tri z z x) x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z z z x (tri z (tri z z x) x))) (tie_back tie_refl tie_meet (tie_N23_z (tri z
    z z) x (tri z z x) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_xzzz x)) (tie_trans
    tie_refl tie_meet (tie_N23_y (tri z z z) y (tri y x x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y (tri y x x) x x)
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x x)
    (tie_N23_x y x x x)) (tie_trans tie_refl tie_meet (tie_TF_yxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z z z y x)) (tie_back tie_refl tie_meet (tie_N12_z z z y x))))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y y (tri z z z) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_z y z z y)))))
    (tie_trans tie_refl tie_meet (tie_TF_yzzz y) (tie_back tie_refl tie_meet (tie_N23_x x x y y)))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri z z z) y (tri x x y)
    y)) (Nesting.at2 tie_refl tie_cong (tie_TF_yxxx y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z (tri z z z) z (tri z y y) y)) (tie_trans tie_refl tie_meet (tie_N23_y (tri (tri z z z) z z) z y y)
    (tie_N12_z (tri z z z) z z (tri y y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_pbF_x in
/-- the twin with the pull-back along the cube map at one pair, a premise (`pb`): the hub `yy.y ~ zz.y`, the twin's
own `y^6.yyy ~ z^6.yyy` read back -/
theorem twin_cycle_hub_yz_y (pb : R (tri (tri y y y) (tri y y y) (tri y y y)) (tri (tri z z z) (tri z z z) (tri y y y)) → R (tri y y y) (tri z z y)) :
    R (tri y y y)
      (tri z z y) :=
  (pb (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri y y y)
    (tri y y y) y y)) (tie_back tie_refl tie_meet (tie_N12_y (tri y y y) (tri y y y) y y))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y (tri y y y) y) (tie_N23_y y y (tri y y y) y)))
    (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y (tri y y y) y))))) (tie_back tie_refl tie_meet (tie_N23_x x x
    (tri x y y) (tri y (tri y y y) y)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_TF_yzzz y))) (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z y) (tri y (tri y y y) y))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N23_z z z y (tri y (tri y y y) y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_TF_yxxx (tri y (tri y y y) y))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y y) y)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_TF_xyyy y) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z z z x y)) (tie_back tie_refl tie_meet (tie_N12_z z z x y))))) (tie_back tie_refl
    tie_meet (tie_N12_x x (tri z z z) y y)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_z x z z x) (tie_trans tie_refl tie_meet (tie_TF_xzzz x) (tie_back tie_refl tie_meet
    (tie_N23_y y y x x))))) (tie_trans tie_refl tie_meet (tie_N12_x y (tri y y x) y y) (tie_N23_x y (tri y y x) y
    y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y x (tri
    y y x) (tri x y y))) (Nesting.at2 tie_refl tie_cong (tie_TF_xyyy x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_z y z (tri z x x) (tri x y y))) (tie_N23_x (tri y z z) z x (tri x y y))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_TF_yzzz y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri y z z) z z (tri z z
    y))) (tie_N12_z y z (tri z y z) (tri z z y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_yxxx z))) (tie_back tie_refl tie_meet
    (tie_N12_x y y (tri x x z) (tri z z y)))) (tie_trans tie_refl tie_meet (tie_N23_x (tri y y x) x z (tri z z y))
    (tie_N12_x y y x (tri x z (tri z z y))))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y x y (tri y x x) (tri x z (tri z z y)))) (tie_back tie_refl tie_meet
    (tie_N23_x x (tri y y (tri y x x)) z (tri z z y)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_TF_xzzz x)) (tie_back tie_refl tie_meet (tie_N23_z x z z x))))
    (tie_N12_x x (tri z z z) x z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_z z z x x) (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_back tie_refl tie_meet
    (tie_TF_xyyy x))))) (tie_N23_y x x (tri y y x) z)))) (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y (tri y y
    x) z) (tri z z y)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_y y y x z) (tie_back tie_refl tie_meet (tie_TF_xzzz z)))) (tie_trans
    tie_refl tie_meet (tie_N23_z x x (tri z z z) (tri z z y)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z z (tri z z y))) (tie_back tie_refl tie_meet (tie_N23_z (tri z
    z z) z z y)))))))))))))) (tie_trans tie_refl tie_meet (tie_N12_y (tri z z z) (tri z z z) y y) (tie_N23_y (tri z z
    z) (tri z z z) y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_pbB_x in
/-- the twin with the pull-back along the cube map at one pair, a premise (`pb`): the hub `xx.z ~ yy.z`, the twin's
own `x^6.zzz ~ y^6.zzz` read back -/
theorem twin_cycle_hub_xy_z (pb : R (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri y y y) (tri y y y) (tri z z z)) → R (tri x x z) (tri y y z)) :
    R (tri x x z)
      (tri y y z) :=
  (pb (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x (tri x x x) x x (tri z z z))) (tie_back tie_refl tie_meet (tie_N23_z (tri (tri x x x) x x) x z z))))
    (tie_N12_z (tri (tri x x x) x x) (tri x z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z z x) (tie_N23_z x z z x)) (tie_trans
    tie_refl tie_meet (tie_TF_xzzz x) (tie_back tie_refl tie_meet (tie_N23_y y y x x))))) (tie_N12_x (tri x x x) x
    (tri y (tri y y x) x) x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x (tri x x (tri
    y (tri y y x) x)) x) (tie_N23_x x x (tri x x (tri y (tri y y x) x)) x)) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y x)
    x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_xyyy x)) (tie_N23_z x z (tri z x x) x))))
    (tie_back tie_refl tie_meet (tie_N12_z x x (tri z (tri z x x) x) x))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x z z x x))) (tie_N23_x (tri x x z) (tri z z x) x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x x (tri z z x) (tri x x x)) (Nesting.at2
    tie_refl tie_cong (tie_TF_xzzz x))) (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) (tri x x x))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x y y x (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri y y x) x x x))) (tie_trans
    tie_refl tie_meet (tie_N12_x y y (tri x x x) x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_TF_yxxx x) (tie_back tie_refl tie_meet (tie_N23_z z z y x))))))))))) (tie_back tie_refl tie_meet (tie_TF_yzzz
    (tri y (tri z (tri z z y) x) x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z (tri z (tri z z y) x) x)))
    (tie_back tie_refl tie_meet (tie_N23_z y z (tri z y (tri z (tri z z y) x)) x))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_TF_yxxx (tri z (tri z z y) x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z y)
    x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_TF_xzzz y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x y)) (tie_back tie_refl tie_meet
    (tie_N12_y y y x y))))) (tie_back tie_refl tie_meet (tie_N12_x x (tri y y y) y x)))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y y x) (tie_trans tie_refl tie_meet
    (tie_TF_xyyy x) (tie_back tie_refl tie_meet (tie_N23_z z z x x))))) (tie_trans tie_refl tie_meet (tie_N12_x z (tri
    z z x) y x) (tie_N23_x z (tri z z x) y x))))) (tie_back tie_refl tie_meet (tie_N23_z y x (tri z z x) (tri x y
    x))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_xzzz x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y y y (tri y x x) (tri x y x))) (tie_N23_x (tri y y y) y x (tri x y x))))))
    (tie_back tie_refl tie_meet (tie_N12_y y (tri y y y) (tri x x (tri x y x)) x)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_y y y y y)))
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yzzz x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z z x)) (tie_back tie_refl tie_meet
    (tie_N12_z y z z x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri (tri y y y) y y)
    (tri y z z) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z (tri (tri y y y) y y) y z
    z) (tie_N12_y (tri y y y) y y (tri z z z))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y in
/-- the twin with the pull-back along the cube map at one pair, a premise (`pb`): the hub `xx.z ~ zz.z`, the twin's
own `x^6.zzz ~ z^6.zzz` read back -/
theorem twin_cycle_hub_xz_z (pb : R (tri (tri x x x) (tri x x x) (tri z z z)) (tri (tri z z z) (tri z z z) (tri z z z)) → R (tri x x z) (tri z z z)) :
    R (tri x x z)
      (tri z z z) :=
  (pb (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri x x x)
    (tri x x x) z z)) (tie_back tie_refl tie_meet (tie_N12_z (tri x x x) (tri x x x) z z))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x (tri x x x) x
    x z) (tie_N12_x x x x (tri x x z)))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x x) (tri x x z))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_TF_yxxx x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z y z (tri z y x) (tri x x z))) (tie_N23_y (tri y z z) z x (tri x x z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y z z (tri y x (tri x x z))) (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x x z)))) (tie_trans tie_refl tie_meet (tie_N23_z y z z
    (tri y (tri x x x) z)) (tie_trans tie_refl tie_meet (tie_TF_yzzz (tri y (tri x x x) z)) (tie_pbF_y (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y x y (tri x x x) z)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y
    x x))))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri y (tri y x x) x) z)))) (tie_back tie_refl tie_meet
    (tie_N23_x y y (tri x x (tri y (tri y x x) x)) z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_TF_yxxx (tri y (tri y x x) x))) (tie_N23_z y z (tri z y (tri y (tri y x x) x)) z))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_TF_xzzz x))) (tie_N23_z z x (tri z z x) x)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x z z (tri z (tri z z x) x) z)) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_back tie_refl tie_meet (tie_TF_xyyy x)))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y (tri z z x) x (tri y y x) z) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y x z) (tie_back tie_refl tie_meet (tie_TF_xzzz z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri z z x) x z (tri z z z))) (tie_N12_x z z
    (tri x x z) (tri z z z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_TF_zxxx z)) (tie_back tie_refl tie_meet (tie_N12_y z y (tri y z z) (tri z z
    z)))) (tie_trans tie_refl tie_meet (tie_N23_z (tri z y y) y z (tri z z z)) (tie_N12_y z y y (tri z z (tri z z
    z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_z z z z z))) (tie_N23_y z y y (tri z (tri z z z) z))) (tie_trans tie_refl tie_meet (tie_TF_zyyy
    (tri z (tri z z z) z)) (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z (tri z z z) z)))))))) (tie_back
    tie_refl tie_meet (tie_N23_x y z (tri x x z) (tri z (tri z z z) z)))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_TF_zxxx z)) (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z z) (tri z (tri z z z) z))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y z (tri z (tri z z z) z)) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z z) z))
    (tie_back tie_refl tie_meet (tie_N12_z z z (tri z z z) z))))))))))))))))) (tie_trans tie_refl tie_meet (tie_N12_z
    (tri z z z) (tri z z z) z z) (tie_N23_z (tri z z z) (tri z z z) z z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_yzzz tie_TF_zxxx tie_TF_zyyy tie_pbF_y tie_pbB_x in
/-- the twin with the pull-back along the cube map at one pair, a premise (`pb`): the hub `yy.z ~ zz.z`, the twin's
own `y^6.zzz ~ z^6.zzz` read back -/
theorem twin_cycle_hub_yz_z (pb : R (tri (tri y y y) (tri y y y) (tri z z z)) (tri (tri z z z) (tri z z z) (tri z z z)) → R (tri y y z) (tri z z z)) :
    R (tri y y z)
      (tri z z z) :=
  (pb (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N12_y y y (tri y y y) (tri z z z)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_y y y y y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y (tri y
    (tri y y y) y) (tri z z z))) (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y (tri y y y) y)))
    (tie_trans tie_refl tie_meet (tie_N12_y y (tri y y (tri y y y)) x x) (tie_N23_y y (tri y y (tri y y y)) x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y (tri y y y)
    (tri y x x))) (tie_N23_y (tri y y y) y y (tri y x x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_TF_xzzz x))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y y y) y z (tri z z x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x (tri y y y) y z (tri z z x))) (tie_back tie_refl tie_meet (tie_N23_z (tri
    (tri y y y) y x) z z x))))) (tie_N12_x (tri (tri y y y) y x) (tri z z z) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_trans tie_refl tie_meet
    (tie_N23_z z z x x) (tie_back tie_refl tie_meet (tie_TF_xyyy x))))) (tie_trans tie_refl tie_meet (tie_N23_y (tri
    (tri y y y) y x) x (tri y y x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y x x)
    (tie_back tie_refl tie_meet (tie_TF_xzzz x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x (tri (tri y y y) y x) x z (tri z z x))) (tie_N12_x (tri y y y) y (tri x x
    z) (tri z z x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_TF_yxxx z) (tie_back tie_refl tie_meet (tie_N23_z z z y z)))) (tie_trans tie_refl tie_meet (tie_N12_y y y
    (tri z (tri z z y) z) (tri z z x)) (tie_back tie_refl tie_meet (tie_N23_z y (tri y y (tri z (tri z z y) z)) z
    x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y (tri z z y) z)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_TF_yzzz y) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x y y)) (tie_back tie_refl tie_meet (tie_N12_x x x y y))))) (tie_back
    tie_refl tie_meet (tie_N12_y y (tri x x x) y z))))) (tie_trans tie_refl tie_meet (tie_N12_z (tri y (tri x x x) y)
    y z z) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x x
    y) (tie_TF_yxxx y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y y)) (tie_back
    tie_refl tie_meet (tie_N12_z z z y y))))))) (tie_trans tie_refl tie_meet (tie_N12_y (tri z z z) y (tri y z z) z)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_zxxx z)))
    (tie_N23_x (tri z z z) z (tri x x z) z))))) (tie_back tie_refl tie_meet (tie_N12_z y (tri z z z) (tri x (tri x x
    z) z) x))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N23_z y z z z)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_back tie_refl
    tie_meet (tie_TF_zyyy z)))) (tie_N23_y (tri y z (tri z z z)) z (tri y y z) x)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y z x)
    (tie_back tie_refl tie_meet (tie_TF_zxxx x)))) (tie_back tie_refl tie_meet (tie_N23_z (tri y z (tri z z z)) z x
    (tri x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri y z (tri z z z)) z x (tri
    x x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri (tri y z (tri z z z)) z z) x x
    x)) (tie_back tie_refl tie_meet (tie_N12_x (tri (tri y z (tri z z z)) z z) x x x))))))))))))))) (tie_trans
    tie_refl tie_meet (tie_N23_z y (tri y z (tri z z z)) z (tri z z z)) (tie_trans tie_refl tie_meet (tie_N23_z y y
    (tri z z z) (tri z z (tri z z z))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z z z z (tri z z (tri z z z)))) (tie_back tie_refl tie_meet (tie_N23_z (tri z z z) z z (tri z z
    z))))))))))

/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the letters
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_letters_F_XX_YY_x (hub_xy_x : R (tri x x x) (tri y y x)) :
    R (tri x x x)
      (tri y y x) :=
  hub_xy_x

/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the letters
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_letters_F_XX_YY_y (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri x x y)
      (tri y y y) :=
  hub_xy_y

/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the letters
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_letters_F_XX_YY_z (hub_xy_z : R (tri x x z) (tri y y z)) :
    R (tri x x z)
      (tri y y z) :=
  hub_xy_z

/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the letters
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_letters_F_XX_ZZ_x (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x x)
      (tri z z x) :=
  hub_xz_x

/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the letters
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_letters_F_XX_ZZ_y (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri x x y)
      (tri z z y) :=
  hub_xz_y

/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the letters
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_letters_F_XX_ZZ_z (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri x x z)
      (tri z z z) :=
  hub_xz_z

include tie_refl tie_meet in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the letters
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_letters_F_YY_ZZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y x)
      (tri z z x) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)

include tie_refl tie_meet in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the letters
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_letters_F_YY_ZZ_y (hub_xy_y : R (tri x x y) (tri y y y)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri y y y)
      (tri z z y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_y) hub_xz_y)

include tie_refl tie_meet in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the letters
frame, in front of every word, at the letter `z`: `twin_cycle_letters_F_YY_ZZ_y` at the letters `x` `z` `y` -/
theorem twin_cycle_letters_F_YY_ZZ_z (hub_xy_z : R (tri x x z) (tri y y z)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri y y z)
      (tri z z z) :=
  (tie_back tie_refl tie_meet (twin_cycle_letters_F_YY_ZZ_y (x := x) (y := z) (z := y) tie_refl tie_meet hub_xz_z
    hub_xy_z))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the letters
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_letters_F_YX_XZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri y x x)
      (tri x z x) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_N23_y y y x x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_TF_xzzz x)) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_z x z z x))) (tie_N12_x x (tri z z z) x x)) (tie_trans tie_refl tie_meet (tie_N23_x x (tri z z z) x x)
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N23_y x
    (tri z z z) y x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_z z z y y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet hub_xz_y)) (tie_back tie_refl tie_meet (tie_N12_x z x y y))))) (tie_N23_y x (tri z x
    x) y x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri z x x) x x)) (tie_back tie_refl
    tie_meet (tie_N12_x x (tri z x x) x x))))))) (tie_back tie_refl tie_meet (tie_N12_x x z x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the letters
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_letters_F_YX_XZ_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri y x y)
      (tri x z y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri y x
    y))) (tie_back tie_refl tie_meet (tie_N23_y x (tri x x x) x y))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back
    tie_refl tie_meet (tie_N12_y x y x x)))))) (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x))))
    (tie_N23_y x x (tri y y x) y)))) (tie_N23_y y y x y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_TF_xzzz y)) (tie_back tie_refl tie_meet (tie_N23_z x z z y)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x z z y)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri
    x z z) x x x) (tie_N12_z x z (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N23_y z z y x))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y z z y x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x x y x) (tie_N23_y x x y x)) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x x)) (tie_back tie_refl tie_meet (tie_N12_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_N12_x x (tri x x x) x x))))) (tie_back tie_refl tie_meet (tie_N12_x x x x x))))))
    (tie_trans tie_refl tie_meet (tie_N12_x x x z y) (tie_N23_x x x z y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_zyyy
  tie_pbF_x tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the letters
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_letters_F_YX_XZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y x z)
      (tri x z z) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri y x
    z))) (tie_back tie_refl tie_meet (tie_N23_y x (tri x x x) x z))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back
    tie_refl tie_meet (tie_N12_y x y x x)))))) (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x))))
    (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) z) (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xy_x))))))) (tie_N23_x y x x z)) (tie_trans tie_refl tie_meet
    (tie_TF_yxxx z) (tie_back tie_refl tie_meet (tie_N23_z z z y z)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z y z)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xz_x) hub_xy_x)) (tie_back tie_refl tie_meet
    (tie_N12_y z y x x))))))) (tie_trans tie_refl tie_meet (tie_N12_y z y y z) (tie_trans tie_refl tie_meet (tie_N23_y
    z y y z) (tie_TF_zyyy z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the letters
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_letters_F_YX_ZY_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri y x x)
      (tri z y x) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri y x
    x))) (tie_back tie_refl tie_meet (tie_N23_y x (tri x x x) x x))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back
    tie_refl tie_meet (tie_N12_y x y x x)))))) (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x))))
    (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x) (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xy_x))))))) (tie_N23_x y x x x)) (tie_trans tie_refl tie_meet
    (tie_TF_yxxx x) (tie_back tie_refl tie_meet (tie_N23_z z z y x)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z y x)) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet hub_xz_z))) (tie_trans tie_refl tie_meet (tie_N12_z x x y x) (tie_N23_z x x y x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the letters
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_letters_F_YX_ZY_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri y x y)
      (tri z y y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri y x
    y))) (tie_back tie_refl tie_meet (tie_N23_y x (tri x x x) x y))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back
    tie_refl tie_meet (tie_N12_y x y x x)))))) (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x))))
    (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) y) (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xy_x))))))) (tie_N23_x y x x y)) (tie_trans tie_refl tie_meet
    (tie_TF_yxxx y) (tie_back tie_refl tie_meet (tie_N23_z z z y y)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z y y)) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet hub_xz_z))) (tie_trans tie_refl tie_meet (tie_N12_z x x y y) (tie_N23_z x x y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the letters
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_letters_F_YX_ZY_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri y x z)
      (tri z y z) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri y x
    z))) (tie_back tie_refl tie_meet (tie_N23_y x (tri x x x) x z))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back
    tie_refl tie_meet (tie_N12_y x y x x)))))) (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x))))
    (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) z) (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xy_x))))))) (tie_N23_x y x x z)) (tie_trans tie_refl tie_meet
    (tie_TF_yxxx z) (tie_back tie_refl tie_meet (tie_N23_z z z y z)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z y z)) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet hub_xz_z))) (tie_trans tie_refl tie_meet (tie_N12_z x x y z) (tie_N23_z x x y z)))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_TF_yxxx tie_pbF_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the letters
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_letters_F_XZ_ZY_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri x z x)
      (tri z y x) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x z x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_z) (tie_N23_z x z
    z x))) (tie_trans tie_refl tie_meet (tie_TF_xzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y x x)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x x x) (tie_trans tie_refl tie_meet (tie_TF_yxxx x) (tie_back
    tie_refl tie_meet (tie_N23_z z z y x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_z z z y x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_z)))
    (tie_trans tie_refl tie_meet (tie_N12_z x x y x) (tie_N23_z x x y x))))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_TF_yxxx tie_pbF_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the letters
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_letters_F_XZ_ZY_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri x z y)
      (tri z y y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x z y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_z) (tie_N23_z x z
    z y))) (tie_trans tie_refl tie_meet (tie_TF_xzzz y) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y x y)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x x y) (tie_trans tie_refl tie_meet (tie_TF_yxxx y) (tie_back
    tie_refl tie_meet (tie_N23_z z z y y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_z z z y y)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_z)))
    (tie_trans tie_refl tie_meet (tie_N12_z x x y y) (tie_N23_z x x y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zyyy tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the letters
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_letters_F_XZ_ZY_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x z z)
      (tri z y z) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y z)) (tie_back tie_refl tie_meet
    (tie_N12_y z y y z)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_y z y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_N12_z z z y z)) (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z y) z))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z x z z y)) (tie_back tie_refl tie_meet (tie_N12_z x z z y))) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z x z x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back
    tie_refl tie_meet (tie_N12_x x x x x)))))) (tie_trans tie_refl tie_meet (tie_N12_x x x z y) (tie_N23_x x x z
    y))))) (tie_N23_x x x (tri x z y) z)))) (tie_N23_z x x y z)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_zxxx tie_pbF_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the letters
frame, in front of every word, at the letter `x`: `twin_cycle_letters_F_XZ_ZY_x` at the letters `x` `z` `y` -/
theorem twin_cycle_letters_F_XY_YZ_x (hub_xz_x : R (tri x x x) (tri z z x)) (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri x y x)
      (tri y z x) :=
  (twin_cycle_letters_F_XZ_ZY_x (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_z
    tie_N23_y tie_TF_xyyy tie_TF_zxxx tie_pbF_x hub_xz_x hub_xy_y)

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_zxxx tie_pbF_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the letters
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_letters_F_XY_YZ_y (hub_xz_x : R (tri x x x) (tri z z x)) (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri x y y)
      (tri y z y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x y y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_y) (tie_N23_y x y
    y y))) (tie_trans tie_refl tie_meet (tie_TF_xyyy y) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z z z x y)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x x y) (tie_trans tie_refl tie_meet (tie_TF_zxxx y) (tie_back
    tie_refl tie_meet (tie_N23_y y y z y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y y y z y)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_y)))
    (tie_trans tie_refl tie_meet (tie_N12_y x x z y) (tie_N23_y x x z y))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_zxxx tie_pbF_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the letters
frame, in front of every word, at the letter `z`: `twin_cycle_letters_F_XZ_ZY_y` at the letters `x` `z` `y` -/
theorem twin_cycle_letters_F_XY_YZ_z (hub_xz_x : R (tri x x x) (tri z z x)) (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri x y z)
      (tri y z z) :=
  (twin_cycle_letters_F_XZ_ZY_y (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_z
    tie_N23_y tie_TF_xyyy tie_TF_zxxx tie_pbF_x hub_xz_x hub_xy_y)

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_pbF_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the letters
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_letters_F_XY_ZX_x (hub_xy_y : R (tri x x y) (tri y y y)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri x y x)
      (tri z x x) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x y x)) (Nesting.at2 tie_refl tie_cong hub_xy_y)) (tie_trans tie_refl tie_meet (tie_N23_y x
    y y x) (tie_TF_xyyy x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z z z x x)) (tie_back tie_refl tie_meet (tie_N12_z z z x x))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_z)) (tie_trans tie_refl tie_meet (tie_N12_z x x x x)
    (tie_N23_z x x x x))))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_pbF_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the letters
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_letters_F_XY_ZX_y (hub_xy_y : R (tri x x y) (tri y y y)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri x y y)
      (tri z x y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x y y)) (Nesting.at2 tie_refl tie_cong hub_xy_y)) (tie_trans tie_refl tie_meet (tie_N23_y x
    y y y) (tie_TF_xyyy y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z z z x y)) (tie_back tie_refl tie_meet (tie_N12_z z z x y))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_z)) (tie_trans tie_refl tie_meet (tie_N12_z x x x y)
    (tie_N23_z x x x y))))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_pbF_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the letters
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_letters_F_XY_ZX_z (hub_xy_y : R (tri x x y) (tri y y y)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri x y z)
      (tri z x z) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x y z)) (Nesting.at2 tie_refl tie_cong hub_xy_y)) (tie_trans tie_refl tie_meet (tie_N23_y x
    y y z) (tie_TF_xyyy z))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z z z x z)) (tie_back tie_refl tie_meet (tie_N12_z z z x z))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_z)) (tie_trans tie_refl tie_meet (tie_N12_z x x x z)
    (tie_N23_z x x x z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the letters
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_letters_F_YZ_ZX_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y z x)
      (tri z x x) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y z x
    x) (tie_N23_x y z x x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xz_x) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z z x)) (tie_back tie_refl tie_meet (tie_N12_z y z z x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans
    tie_refl tie_meet (tie_N12_z y z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet hub_xz_x) hub_xy_x)) (tie_back tie_refl tie_meet (tie_N12_y y y x
    x)))))) (tie_trans tie_refl tie_meet (tie_N12_y y y z x) (tie_N23_y y y z x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_TF_zxxx x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z
    x x x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the letters
frame, in front of every word, at the letter `y`: `twin_cycle_letters_F_YX_ZY_z` at the letters `x` `z` `y` -/
theorem twin_cycle_letters_F_YZ_ZX_y (hub_xz_x : R (tri x x x) (tri z z x)) (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri y z y)
      (tri z x y) :=
  (tie_back tie_refl tie_meet (twin_cycle_letters_F_YX_ZY_z (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_TF_zxxx tie_pbF_x tie_pbB_x hub_xz_x hub_xy_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the letters
frame, in front of every word, at the letter `z`: `twin_cycle_letters_F_YX_ZY_y` at the letters `x` `z` `y` -/
theorem twin_cycle_letters_F_YZ_ZX_z (hub_xz_x : R (tri x x x) (tri z z x)) (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri y z z)
      (tri z x z) :=
  (tie_back tie_refl tie_meet (twin_cycle_letters_F_YX_ZY_y (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_TF_zxxx tie_pbF_x tie_pbB_x hub_xz_x hub_xy_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the letters
frame, behind every word, at the letter `x` -/
theorem twin_cycle_letters_B_XX_YY_x (hub_xy_x : R (tri x x x) (tri y y x)) :
    R (tri x x x)
      (tri x y y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y x y x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the letters
frame, behind every word, at the letter `y` -/
theorem twin_cycle_letters_B_XX_YY_y (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri y x x)
      (tri y y y) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x x
    x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x x x x)) (Nesting.at1 tie_refl tie_cong
    hub_xy_y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_xzzz x)) (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z z x)))
    (tie_N12_x x (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_N23_z z z x x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_TF_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x
    y y x)) (tie_back tie_refl tie_meet (tie_N12_y x y y x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y x (tri x y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x x y y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the letters
frame, behind every word, at the letter `z` -/
theorem twin_cycle_letters_B_XX_YY_z (hub_xy_x : R (tri x x x) (tri y y x)) :
    R (tri z x x)
      (tri z y y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y z y x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the letters
frame, behind every word, at the letter `x`: `twin_cycle_letters_B_XX_YY_x` at the letters `x` `z` `y` -/
theorem twin_cycle_letters_B_XX_ZZ_x (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x x)
      (tri x z z) :=
  (twin_cycle_letters_B_XX_YY_x (x := x) (y := z) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_pbB_x hub_xz_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the letters
frame, behind every word, at the letter `y`: `twin_cycle_letters_B_XX_YY_z` at the letters `x` `z` `y` -/
theorem twin_cycle_letters_B_XX_ZZ_y (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y x x)
      (tri y z z) :=
  (twin_cycle_letters_B_XX_YY_z (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_pbB_x
    hub_xz_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the letters
frame, behind every word, at the letter `z` -/
theorem twin_cycle_letters_B_XX_ZZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri z x x)
      (tri z z z) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri z x x) x x x) (tie_N12_x z x (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N23_y x x y x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y x x y x)) (Nesting.at1 tie_refl tie_cong hub_xz_y))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y z z y x) (tie_N23_y z z y x)) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x z z x x)) (tie_back tie_refl tie_meet (tie_N12_x z z x x))))))) (tie_back tie_refl
    tie_meet (tie_N12_x z (tri z z x) x x))))) (tie_back tie_refl tie_meet (tie_N12_z z z x x))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the letters
frame, behind every word, at the letter `x` -/
theorem twin_cycle_letters_B_YY_ZZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x y y)
      (tri x z z) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y x y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_z x z x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the letters
frame, behind every word, at the letter `y` -/
theorem twin_cycle_letters_B_YY_ZZ_y (hub_xz_x : R (tri x x x) (tri z z x)) (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri y y y)
      (tri y z z) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri y y y))) (tie_back tie_refl
    tie_meet (tie_N23_y x (tri x x x) y y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xz_x) (tie_trans tie_refl tie_meet (tie_N12_x z z y y)
    (tie_N23_x z z y y)))) (tie_N23_z x z (tri x y y) y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y z (tri x y y) x x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x)) (tie_trans tie_refl tie_meet (tie_TF_xyyy x)
    (tie_back tie_refl tie_meet (tie_N23_z z z x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_N23_x z x x x)) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong hub_xz_x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z z x z x)) (tie_back tie_refl tie_meet (tie_N12_z z x z x))))))) (tie_back tie_refl tie_meet (tie_N12_z
    z (tri z x z) x x)))))) (tie_back tie_refl tie_meet (tie_N23_z x z (tri z x z) z))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_TF_xyyy z))) (tie_trans tie_refl tie_meet
    (tie_N23_y x x (tri y y z) z) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y y y z z)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xy_y)) (tie_N12_y x x z z))))))))) (tie_N23_y x x z z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the letters
frame, behind every word, at the letter `z` -/
theorem twin_cycle_letters_B_YY_ZZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri z y y)
      (tri z z z) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y z y x x) (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xy_x))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x z (tri x x x) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_N23_x x x x
    x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y x x y x)) (tie_back tie_refl tie_meet (tie_N12_y x x y x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xz_y) (tie_trans tie_refl tie_meet
    (tie_N12_y z z y x) (tie_N23_y z z y x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet hub_xy_x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x x))
    (tie_back tie_refl tie_meet (tie_N12_x z z x x))))))) (tie_back tie_refl tie_meet (tie_N12_x z (tri z z x) x
    x))))) (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_zyyy
  tie_pbF_x tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the letters
frame, behind every word, at the letter `x` -/
theorem twin_cycle_letters_B_YX_XZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri x y x)
      (tri x x z) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y
    x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x y x)) (Nesting.at1 tie_refl tie_cong
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y x y x x)))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x y x x))) (tie_N12_x x (tri y x x)
    x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x x) (tie_trans tie_refl tie_meet (tie_N23_x y x x x)
    (tie_TF_yxxx x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_y)) (tie_back tie_refl
    tie_meet (tie_N12_x z x y x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y z y x x)))))) (tie_trans tie_refl tie_meet
    (tie_N12_y z y y x) (tie_N23_y z y y x))) (tie_trans tie_refl tie_meet (tie_TF_zyyy x) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z x)) (tie_back tie_refl tie_meet (tie_N12_x x x z x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x x) x x)) (Nesting.at1 tie_refl
    tie_cong (tie_N23_x x x x z))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_TF_zyyy
  tie_pbF_x tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the letters
frame, behind every word, at the letter `y` -/
theorem twin_cycle_letters_B_YX_XZ_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri y y x)
      (tri y x z) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) (tie_pbF_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x x x x x)) (Nesting.at1 tie_refl tie_cong hub_xy_x))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri y y x) x x x) (tie_N12_x y y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_TF_yxxx x)
    (tie_back tie_refl tie_meet (tie_N23_z z z y x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet hub_xz_y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x y
    x)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y z y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y z y y x) (tie_N23_y z y y x)) (tie_trans
    tie_refl tie_meet (tie_TF_zyyy x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z x))
    (tie_back tie_refl tie_meet (tie_N12_x x x z x))))))) (tie_back tie_refl tie_meet (tie_N12_z y (tri x x x) x
    x))))) (Nesting.at2 tie_refl tie_cong hub_xy_x)) (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y x) z)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y
    x y y x)) (tie_back tie_refl tie_meet (tie_N12_y x y y x))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y x y x x) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_back tie_refl tie_meet (tie_N12_x x x x x))))))
    (tie_trans tie_refl tie_meet (tie_N12_x x x y x) (tie_N23_x x x y x))))) (tie_N23_x x x (tri x y x) z))))
    (tie_N23_y x x x z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the letters
frame, behind every word, at the letter `z` -/
theorem twin_cycle_letters_B_YX_XZ_z (hub_xy_y : R (tri x x y) (tri y y y)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri z y x)
      (tri z x z) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y x x x x)) (tie_back tie_refl tie_meet (tie_N12_y x x x x))) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xy_y) (tie_N12_y y y x x))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_y y y x x) (tie_back tie_refl tie_meet (tie_TF_xzzz x))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z z x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xz_z)) (tie_N23_x x x z x))))))) (tie_back tie_refl tie_meet (tie_N12_z z
    x x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the letters
frame, behind every word, at the letter `x` -/
theorem twin_cycle_letters_B_YX_ZY_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri x y x)
      (tri x z y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri x y x) x x x) (tie_N12_x x y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_TF_yxxx x)
    (tie_back tie_refl tie_meet (tie_N23_z z z y x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet hub_xz_y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x y
    x)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y z y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y z y y x) (tie_N23_y z y y x)) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x x)) (tie_back tie_refl tie_meet (tie_N12_x z y x x)))))))
    (tie_back tie_refl tie_meet (tie_N12_x x (tri z y x) x x))))) (tie_back tie_refl tie_meet (tie_N12_y x z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the letters
frame, behind every word, at the letter `y` -/
theorem twin_cycle_letters_B_YX_ZY_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y x)
      (tri y z y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri y y x) x x x) (tie_N12_x y y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_TF_yxxx x)
    (tie_back tie_refl tie_meet (tie_N23_z z z y x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z z z y x)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z z z x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet hub_xz_x) hub_xy_x)) (tie_back tie_refl tie_meet (tie_N12_y z y x x)))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_y z y y x) (tie_N23_y z y y x)) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x z y x x)) (tie_back tie_refl tie_meet (tie_N12_x z y x x))))))) (tie_back tie_refl tie_meet (tie_N12_x
    y (tri z y x) x x))))) (tie_back tie_refl tie_meet (tie_N12_y y z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the letters
frame, behind every word, at the letter `z` -/
theorem twin_cycle_letters_B_YX_ZY_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri z y x)
      (tri z z y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri z y x) x x x) (tie_N12_x z y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_TF_yxxx x)
    (tie_back tie_refl tie_meet (tie_N23_z z z y x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet hub_xz_y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x y
    x)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y z y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y z y y x) (tie_N23_y z y y x)) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x x)) (tie_back tie_refl tie_meet (tie_N12_x z y x x)))))))
    (tie_back tie_refl tie_meet (tie_N12_x z (tri z y x) x x))))) (tie_back tie_refl tie_meet (tie_N12_y z z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_zyyy tie_pbF_x tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the letters
frame, behind every word, at the letter `x` -/
theorem twin_cycle_letters_B_XZ_ZY_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri x x z)
      (tri x z y) :=
  (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x z))) (tie_N12_z x (tri x x x) x x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z x) (tie_N23_x x x z x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_TF_zyyy x)) (tie_back tie_refl tie_meet (tie_N23_y z y y x)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z y y x)) (Nesting.at1
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y z y x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_back tie_refl tie_meet (tie_N12_x z x x
    x))))))) (tie_trans tie_refl tie_meet (tie_N12_x z x y x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong hub_xz_y) (tie_back tie_refl tie_meet (tie_N12_z z z y x))))))) (tie_trans tie_refl tie_meet (tie_N23_y x
    (tri z z z) x x) (tie_back tie_refl tie_meet (tie_N12_z x z z (tri y x x)))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri x z z) x x x) (tie_N12_z x z (tri x x x)
    x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet
    (tie_N23_y z z y x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z z y x)) (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_y x x y x) (tie_N23_y x x y x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet hub_xy_x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x
    x)) (tie_back tie_refl tie_meet (tie_N12_x x x x x))))))) (tie_back tie_refl tie_meet (tie_N12_x x (tri x x x) x
    x))))) (tie_back tie_refl tie_meet (tie_N12_x x x x x))))) (tie_N12_x x x z (tri y x x))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri x x z) x x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y x (tri x x z) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x x x z y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the letters
frame, behind every word, at the letter `y` -/
theorem twin_cycle_letters_B_XZ_ZY_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y x z)
      (tri y z y) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri y x z) x x x) (tie_N12_z y x (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N23_z x z z x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z x z z x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z x z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x x x x x)))))) (tie_N12_x x
    x z x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x z x) (tie_back tie_refl
    tie_meet (tie_TF_zyyy x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xy_x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x x)) (tie_back tie_refl
    tie_meet (tie_N12_x z y x x))))))) (tie_back tie_refl tie_meet (tie_N12_x y (tri z y x) x x))))) (tie_back
    tie_refl tie_meet (tie_N12_y y z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the letters
frame, behind every word, at the letter `z` -/
theorem twin_cycle_letters_B_XZ_ZY_z (hub_xz_x : R (tri x x x) (tri z z x)) (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri z x z)
      (tri z z y) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri z x z) x x x) (tie_trans tie_refl
    tie_meet (tie_N12_z z x (tri x x x) x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong hub_xz_x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z z x))
    (tie_back tie_refl tie_meet (tie_N12_z x z z x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z z (tri x z z) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_N12_z x z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x x x x x)))))) (tie_N23_x z x x z)) (tie_trans tie_refl tie_meet
    (tie_TF_zxxx z) (tie_back tie_refl tie_meet (tie_N23_y y y z z)))))) (tie_trans tie_refl tie_meet (tie_N12_z y
    (tri y y z) x x) (tie_N23_z y (tri y y z) x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y z (tri z x x))) (tie_back tie_refl
    tie_meet (tie_N23_z (tri y y y) z x x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet hub_xz_x)) (tie_N23_x (tri y y y) x x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_y)) (tie_N12_y x x x (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x y x) x x)) (tie_back tie_refl
    tie_meet (tie_N12_x x (tri x y x) x x))))))) (tie_back tie_refl tie_meet (tie_N12_y x x x x)))) (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x y)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z x z x x)))))) (tie_N23_z
    x x z y)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_zxxx tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the letters
frame, behind every word, at the letter `x` -/
theorem twin_cycle_letters_B_XY_YZ_x (hub_xz_x : R (tri x x x) (tri z z x)) (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri x x y)
      (tri x y z) :=
  (tie_trans tie_refl tie_meet hub_xy_y (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y y))) (tie_N12_y x (tri x y y)
    x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x)) (tie_trans tie_refl tie_meet
    (tie_TF_xyyy x) (tie_back tie_refl tie_meet (tie_N23_z z z x x)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_N23_x z x x x))
    (tie_trans tie_refl tie_meet (tie_TF_zxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y
    y z x)) (tie_back tie_refl tie_meet (tie_N12_y y y z x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z x (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_y)) (tie_N23_x x x y z)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_xzzz tie_TF_zyyy tie_pbF_x
  tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the letters
frame, behind every word, at the letter `y` -/
theorem twin_cycle_letters_B_XY_YZ_y (hub_xy_y : R (tri x x y) (tri y y y)) (hub_xz_y : R (tri x x y) (tri z z y)) (hub_xy_z : R (tri x x z) (tri y y z)) :
    R (tri y x y)
      (tri y y z) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x x y)) (tie_back tie_refl tie_meet (tie_N12_y x x x
    y))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xy_y) (tie_N12_y y y x y))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y x y) (tie_back tie_refl tie_meet (tie_TF_xzzz y)))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet hub_xz_y) hub_xy_y)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x z y y))) (tie_N12_y x (tri z y y) x x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y z y y x) (tie_N23_y z y y x)) (tie_trans tie_refl tie_meet (tie_TF_zyyy x) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x z x)) (tie_back tie_refl tie_meet (tie_N12_x x x z x)))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_N23_x x x x z)))))))))) hub_xy_z)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yzzz tie_TF_zyyy
  tie_pbF_x tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the letters
frame, behind every word, at the letter `z` -/
theorem twin_cycle_letters_B_XY_YZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri z x y)
      (tri z y z) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x x y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x (tri x z x) y)) (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_TF_zyyy x))))) (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x)
    y) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y y (tri x x x) x
    x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x x x y x) (tie_N23_x x x y x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_TF_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z z x)) (tie_back tie_refl
    tie_meet (tie_N12_z y z z x)))))) (tie_back tie_refl tie_meet (tie_N12_z y (tri y z z) x x))))))) (tie_back
    tie_refl tie_meet (tie_N23_y x z (tri y z z) z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y x z (tri y z z) z)) (tie_trans tie_refl tie_meet (tie_N23_z (tri x z y) y z
    z) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_z)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri x z y) y x z)) (tie_N12_y x z (tri y x x) z))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x y x x x) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y y y x x)))))) (tie_TF_zyyy y))) (tie_N23_x x x
    (tri x z y) z)))))) (tie_N23_z x x y z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_xyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the letters
frame, behind every word, at the letter `x` -/
theorem twin_cycle_letters_B_XY_ZX_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri x x y)
      (tri x z x) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x (tri x x y) x x x) (tie_trans tie_refl tie_meet (tie_N12_y x x (tri x x x)
    x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x)
    (tie_TF_xyyy x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x z (tri z x x) x))
    (tie_trans tie_refl tie_meet (tie_N23_x (tri x z z) z x x) (tie_N12_z x z z (tri x x x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y x (tri z z z) y x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_z z z y y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xz_y)) (tie_back tie_refl tie_meet (tie_N12_x z x y y))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N23_y x (tri z x x) y x) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xy_x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri z x x) x x)) (tie_back
    tie_refl tie_meet (tie_N12_x x (tri z x x) x x))))))) (tie_back tie_refl tie_meet (tie_N12_x x z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_z tie_TF_xyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the letters
frame, behind every word, at the letter `y` -/
theorem twin_cycle_letters_B_XY_ZX_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y x y)
      (tri y z x) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri y x y) x x x) (tie_N12_y y x (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x)
    (tie_TF_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_x z x x x)))))) (tie_back tie_refl tie_meet (tie_N12_x y (tri z x x) x x))))) (tie_back tie_refl tie_meet
    (tie_N12_x y z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_z tie_TF_xyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the letters
frame, behind every word, at the letter `z` -/
theorem twin_cycle_letters_B_XY_ZX_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri z x y)
      (tri z z x) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri z x y) x x x) (tie_N12_y z x (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x)
    (tie_TF_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_x z x x x)))))) (tie_back tie_refl tie_meet (tie_N12_x z (tri z x x) x x))))) (tie_back tie_refl tie_meet
    (tie_N12_x z z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the letters
frame, behind every word, at the letter `x` -/
theorem twin_cycle_letters_B_YZ_ZX_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x y z)
      (tri x z x) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri x y z) x x x) (tie_N12_z x y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N23_z y z z x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z y z z x)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_z y z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet hub_xz_x) hub_xy_x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y z x) (tie_N23_y y y z x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zxxx x)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x z x x x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x))))))) (tie_back tie_refl tie_meet
    (tie_N12_x x (tri z x x) x x))))) (tie_back tie_refl tie_meet (tie_N12_x x z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the letters
frame, behind every word, at the letter `y` -/
theorem twin_cycle_letters_B_YZ_ZX_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y z)
      (tri y z x) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri y y z) x x x) (tie_N12_z y y (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N23_z y z z x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z y z z x)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_z y z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet hub_xz_x) hub_xy_x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y z x) (tie_N23_y y y z x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zxxx x)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x z x x x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x))))))) (tie_back tie_refl tie_meet
    (tie_N12_x y (tri z x x) x x))))) (tie_back tie_refl tie_meet (tie_N12_x y z x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zyyy tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the letters
frame, behind every word, at the letter `z` -/
theorem twin_cycle_letters_B_YZ_ZX_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri z y z)
      (tri z z x) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri z y z) x x x) (tie_N12_z z y (tri x x x)
    x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong hub_xz_x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z z x)) (tie_back
    tie_refl tie_meet (tie_N12_z y z z x))))) (tie_back tie_refl tie_meet (tie_N12_z z (tri y z z) x x)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z y z
    x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet hub_xz_x) hub_xy_x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x)))))) (tie_N23_y z y y z)) (tie_trans
    tie_refl tie_meet (tie_TF_zyyy z) (tie_back tie_refl tie_meet (tie_N23_x x x z z))))) (tie_N12_z x (tri x x z) x
    x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_z x x z x) (tie_N23_z x x z x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet hub_xz_x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x
    x)) (tie_back tie_refl tie_meet (tie_N12_x x x x x)))))) (tie_back tie_refl tie_meet (tie_N12_x x (tri x x x) x
    x)))))) (tie_back tie_refl tie_meet (tie_N12_x x x x x)))) hub_xz_x)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the merge
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_merge_F_XX_YY_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri z x (tri x z x)))
      (tri y y (tri x y (tri y x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x x x (tri x z x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x z x) z
    x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x z x z) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_back
    tie_refl tie_meet (tie_N12_z x z z z))))))) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x z z) z x) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back tie_refl
    tie_meet (tie_N23_x x (tri x z z) x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z x z x x) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_N23_x x x x x)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x x x (tri x x x) x)) (Nesting.at1 tie_refl tie_cong hub_xy_x))) (tie_trans
    tie_refl tie_meet (tie_N12_x y y (tri x x x) x) (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_N23_y x
    y x x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the merge
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_merge_F_XX_YY_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri z x (tri x z y)))
      (tri y y (tri x y (tri y x y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x x x (tri x z y))) (tie_back tie_refl tie_meet (tie_N23_x x (tri x z x) z y))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x z x
    z) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x
    z x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet
    (tie_N12_z z z x x)))))) (tie_N23_z x z z z))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_x z x x x)))))) (tie_back tie_refl tie_meet (tie_N23_z x z x x))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_N23_x x x x x))))) (tie_back tie_refl
    tie_meet (tie_N12_x x x (tri x x x) y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong hub_xy_x) (tie_N12_x y y (tri x x x) y)) (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x)
    y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_N23_y
    x y x y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_N23_z in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the merge
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_merge_F_XX_YY_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_z : R (tri x x z) (tri z z z)) :
    R (tri x x (tri z x (tri x z z)))
      (tri y y (tri x y (tri y x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x z z))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri x x z)
    z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong hub_xz_z) (tie_back tie_refl tie_meet (tie_N23_z x z z z))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_z)) (tie_back tie_refl
    tie_meet (tie_N12_x x x z z))))) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x x x) z z) (tie_back tie_refl
    tie_meet (tie_N12_x x x x (tri z z z)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong hub_xy_x) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xz_z)) (tie_back tie_refl tie_meet (tie_N23_x (tri y y x) x x z)))) (tie_trans tie_refl tie_meet
    (tie_N12_x y y (tri x x x) z) (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) z) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_N23_y x y x z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the merge
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_merge_F_XX_ZZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri z x (tri x z x)))
      (tri z z (tri y z (tri z y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z x x x (tri x z x))) (tie_back tie_refl tie_meet (tie_N23_x x (tri x z x) z
    x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x z x z)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x
    x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z
    z z x x)))))) (tie_back tie_refl tie_meet (tie_N12_z x z z z))))) (tie_N23_z x (tri x z z) z x))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N23_x x (tri x z z) x x))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z x z x x) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_N23_x x x x x)))) (tie_back tie_refl tie_meet
    (tie_N12_x x x (tri x x x) x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong hub_xz_x) (tie_N12_x z z (tri x x x) x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x x x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y z y x
    x))))) (tie_N23_x z (tri z y y) x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N23_y z (tri z y y) y x))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y z y y y) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_z y z x x)))))) (tie_back tie_refl tie_meet (tie_N12_z z
    y z y))))) (tie_trans tie_refl tie_meet (tie_N23_z z (tri z y z) y x) (tie_N23_y z z z (tri z y x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the merge
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_merge_F_XX_ZZ_y (hub_xz_x : R (tri x x x) (tri z z x)) (hub_xy_y : R (tri x x y) (tri y y y)) :
    R (tri x x (tri z x (tri x z y)))
      (tri z z (tri y z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x x x (tri x z y))) (tie_back tie_refl tie_meet (tie_N23_x x (tri x z x) z y))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x z x
    z) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x
    z x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet
    (tie_N12_z z z x x)))))) (tie_N23_z x z z z))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_x z x x x)))))) (tie_back tie_refl tie_meet (tie_N23_z x z x x))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x x x x
    x)))))) (tie_trans tie_refl tie_meet (tie_N23_x x (tri x x x) x y) (tie_back tie_refl tie_meet (tie_N12_x x x x
    (tri x x y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    hub_xz_x) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_y) (tie_back tie_refl tie_meet
    (tie_N23_y (tri z z x) x y y)))) (tie_trans tie_refl tie_meet (tie_N12_x z z (tri x y y) y) (tie_trans tie_refl
    tie_meet (tie_N23_x z z (tri x y y) y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x x y y)) (Nesting.at1
    tie_refl tie_cong hub_xy_y)) (tie_trans tie_refl tie_meet (tie_N12_y y y y y) (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet hub_xy_y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x y x y y)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_N12_x y x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl
    tie_meet (tie_N12_z y z x x))))))) (tie_trans tie_refl tie_meet (tie_N12_z y z y y) (tie_N23_z y z y y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the merge
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_merge_F_XX_ZZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri z x (tri x z z)))
      (tri z z (tri y z (tri z y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x x x (tri x z z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x z x) z
    z)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x z x z) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_back
    tie_refl tie_meet (tie_N12_z x z z z))))))) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x z z) z z) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z x z x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back
    tie_refl tie_meet (tie_N12_x x x x x)))))) (tie_back tie_refl tie_meet (tie_N12_x x x x (tri z z z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xz_x) (tie_trans
    tie_refl tie_meet (tie_N12_x z z x (tri z z z)) (tie_back tie_refl tie_meet (tie_N23_z z (tri z x x) z z))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri z x x) z x x) (tie_N12_x z x (tri z z x) x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x))
    (tie_back tie_refl tie_meet (tie_N23_x x x x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x x x x x)) (Nesting.at1 tie_refl tie_cong hub_xy_x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x y y x x) (tie_N23_x y y x x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    hub_xy_x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y x)) (tie_back tie_refl
    tie_meet (tie_N12_y y y y x))))))) (tie_back tie_refl tie_meet (tie_N12_y z (tri y y y) x x))))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y y y x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_z y z x x)))))) (tie_back tie_refl tie_meet
    (tie_N12_z z y z y))))) (tie_trans tie_refl tie_meet (tie_N23_z z (tri z y z) y z) (tie_N23_y z z z (tri z y
    z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the merge
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_merge_F_YY_ZZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri x y (tri y x x)))
      (tri z z (tri y z (tri z y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y y (tri y x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y y y (tri y x
    x))) (tie_back tie_refl tie_meet (tie_N23_y (tri y y x) y x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet hub_xy_x))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xz_x)
    (tie_N12_x z z (tri x x x) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y z y x x))))) (tie_trans
    tie_refl tie_meet (tie_N23_x z (tri z y y) x x) (Nesting.at3 tie_refl tie_cong hub_xy_x))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z (tri z y y) y x)) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y z y y y) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x))
    (tie_back tie_refl tie_meet (tie_N12_z y z x x)))))) (tie_back tie_refl tie_meet (tie_N12_z z y z y))))))
    (tie_trans tie_refl tie_meet (tie_N23_z z (tri z y z) y x) (tie_N23_y z z z (tri z y x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the merge
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_merge_F_YY_ZZ_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri x y (tri y x y)))
      (tri z z (tri y z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y y (tri y x y))) (tie_back tie_refl tie_meet (tie_N12_x y y y (tri y x y)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri y y x) y x y)) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet hub_xy_x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (Nesting.at1 tie_refl tie_cong hub_xz_x)) (tie_trans tie_refl
    tie_meet (tie_N12_x z z (tri x x x) y) (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) y) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x x x x y)) (Nesting.at1 tie_refl tie_cong hub_xy_x)) (tie_trans tie_refl tie_meet
    (tie_N12_x y y x y) (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x y x x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y y y x
    x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y y
    y)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x)
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_z y z x x))))))) (tie_trans tie_refl tie_meet (tie_N12_z y z y y)
    (tie_N23_z y z y y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the merge
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_merge_F_YY_ZZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri x y (tri y x z)))
      (tri z z (tri y z (tri z y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y y (tri y x z))) (tie_back tie_refl tie_meet (tie_N12_x y y y (tri y x z)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri y y x) y x z)) (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet hub_xy_x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (Nesting.at1 tie_refl tie_cong hub_xz_x)) (tie_trans tie_refl
    tie_meet (tie_N12_x z z (tri x x x) z) (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) z) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x x x x z)) (Nesting.at1 tie_refl tie_cong hub_xy_x)) (tie_trans tie_refl tie_meet
    (tie_N12_x y y x z) (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x y x x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet (tie_N12_y y y x
    x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y y
    z)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x)
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_z y z x x))))))) (tie_trans tie_refl tie_meet (tie_N12_z y z y z)
    (tie_N23_z y z y z)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zyyy tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the merge
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_merge_F_YX_XZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri y y (tri x x (tri x z x)))
      (tri x x (tri z z (tri z y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y x (tri x z x))) (tie_back tie_refl tie_meet (tie_N12_x y y x (tri x z x)))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_N12_x x x x (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x x x) z
    x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_z (tri x x x) x x x) (tie_N12_x x x (tri x z x) x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet
    (tie_N12_y z y y x))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri z y y) x x))))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y z y x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_back tie_refl tie_meet
    (tie_N12_x z x x x)))))) (tie_N23_x x z x y))))) (tie_trans tie_refl tie_meet (tie_N23_z x x (tri x x y) x)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_y) (tie_N23_z z
    z y x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zyyy tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the merge
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_merge_F_YX_XZ_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri y y (tri x x (tri x z y)))
      (tri x x (tri z z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y x (tri x z y))) (tie_back tie_refl tie_meet (tie_N12_x y y x (tri x z y)))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_N12_x x x x (tri x z y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x x x) z
    y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_z (tri x x x) x x x) (tie_N12_x x x (tri x z x) x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet
    (tie_N12_y z y y x))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri z y y) x x))))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y z y x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_back tie_refl tie_meet
    (tie_N12_x z x x x)))))) (tie_N23_x x z x y))))) (tie_trans tie_refl tie_meet (tie_N23_z x x (tri x x y) y)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_y) (tie_N23_z z
    z y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zyyy tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the merge
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_merge_F_YX_XZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri y y (tri x x (tri x z z)))
      (tri x x (tri z z (tri z y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y x (tri x z z))) (tie_back tie_refl tie_meet (tie_N12_x y y x (tri x z z)))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_N12_x x x x (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x x x) z
    z)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_z (tri x x x) x x x) (tie_N12_x x x (tri x z x) x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet
    (tie_N12_y z y y x))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri z y y) x x))))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y z y x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_back tie_refl tie_meet
    (tie_N12_x z x x x)))))) (tie_N23_x x z x y))))) (tie_trans tie_refl tie_meet (tie_N23_z x x (tri x x y) z)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_y) (tie_N23_z z
    z y z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the merge
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_merge_F_YX_ZY_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri x x (tri x z x)))
      (tri z z (tri y y (tri y x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y x (tri x z x))) (tie_back tie_refl tie_meet (tie_N12_x y y x (tri x z x)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y y x) x z x)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_x z z (tri x x z) x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x z x x z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z x z x x)))))) (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z z (tri x z z) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z z x) (tie_N23_z x z z x)) (tie_trans tie_refl tie_meet
    (tie_TF_xzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x)) (tie_back tie_refl
    tie_meet (tie_N12_y y y x x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z (tri y y
    y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z y y x))))))))) (tie_trans tie_refl tie_meet (tie_N23_y z z
    (tri y y x) x) (Nesting.at3 tie_refl tie_cong (tie_N23_y y y x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the merge
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_merge_F_YX_ZY_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri x x (tri x z y)))
      (tri z z (tri y y (tri y x y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y x (tri x z y))) (tie_back tie_refl tie_meet (tie_N12_x y y x (tri x z y)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y y x) x z y)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_x z z (tri x x z) y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x z x x z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z x z x x)))))) (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z z (tri x z z) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z z x) (tie_N23_z x z z x)) (tie_trans tie_refl tie_meet
    (tie_TF_xzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x)) (tie_back tie_refl
    tie_meet (tie_N12_y y y x x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z (tri y y
    y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z y y x))))))))) (tie_trans tie_refl tie_meet (tie_N23_y z z
    (tri y y x) y) (Nesting.at3 tie_refl tie_cong (tie_N23_y y y x y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the merge
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_merge_F_YX_ZY_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri x x (tri x z z)))
      (tri z z (tri y y (tri y x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y x (tri x z z))) (tie_back tie_refl tie_meet (tie_N12_x y y x (tri x z z)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y y x) x z z)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_x z z (tri x x z) z) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x z x x z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z x z x x)))))) (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z z (tri x z z) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z z x) (tie_N23_z x z z x)) (tie_trans tie_refl tie_meet
    (tie_TF_xzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x)) (tie_back tie_refl
    tie_meet (tie_N12_y y y x x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z (tri y y
    y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z y y x))))))))) (tie_trans tie_refl tie_meet (tie_N23_y z z
    (tri y y x) z) (Nesting.at3 tie_refl tie_cong (tie_N23_y y y x z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the merge
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_merge_F_XZ_ZY_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri x x (tri z z (tri z y x)))
      (tri z z (tri y y (tri y x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x x z (tri z y x))) (tie_back tie_refl tie_meet (tie_N23_z x (tri x z z) y x))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y (tri x z z) z x x) (tie_N12_z x z (tri z y x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x (tri y x x) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_N23_x x y x x))))))) (tie_back tie_refl tie_meet (tie_N12_y x x (tri x x x) x)))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_N23_y (tri x x y) y x x))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xz_y) (tie_trans tie_refl tie_meet (tie_N12_y z z
    y (tri y x x)) (tie_N23_y z z y (tri y x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the merge
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_merge_F_XZ_ZY_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri x x (tri z z (tri z y y)))
      (tri z z (tri y y (tri y x y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x x z (tri z y y))) (tie_back tie_refl tie_meet (tie_N23_z x (tri x z z) y y))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y (tri x z z) z x x) (tie_N12_z x z (tri z y x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x (tri y x x) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_N23_x x y x x))))))) (tie_back tie_refl tie_meet (tie_N12_y x x (tri x x x) y)))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_N23_y (tri x x y) y x y))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xz_y) (tie_trans tie_refl tie_meet (tie_N12_y z z
    y (tri y x y)) (tie_N23_y z z y (tri y x y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yxxx tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the merge
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_merge_F_XZ_ZY_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri x x (tri z z (tri z y z)))
      (tri z z (tri y y (tri y x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x x z (tri z y z))) (tie_back tie_refl tie_meet (tie_N23_z x (tri x z z) y z))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y (tri x z z) z x x) (tie_N12_z x z (tri z y x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x (tri y x x) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_N23_x x y x x))))))) (tie_back tie_refl tie_meet (tie_N12_y x x (tri x x x) z)))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_N23_y (tri x x y) y x z))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xz_y) (tie_trans tie_refl tie_meet (tie_N12_y z z
    y (tri y x z)) (tie_N23_y z z y (tri y x z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the merge
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_merge_F_XY_YZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri z y (tri y x x)))
      (tri y y (tri x z (tri z y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y x x))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri y y x)
    x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_z x z z x))) (tie_N12_x x (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_xyyy x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y x y y x)) (tie_back tie_refl tie_meet (tie_N12_y x y y x)))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x x
    y y)))))))) (tie_back tie_refl tie_meet (tie_N12_x x x (tri y y y) x)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xy_x) (tie_N12_x y y (tri y y y) x)) (tie_trans tie_refl
    tie_meet (tie_N23_x y y (tri y y y) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x y y x)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_y x y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_z x z x x))))))) (tie_trans tie_refl tie_meet (tie_N12_z x z y x) (tie_N23_z x z y x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the merge
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_merge_F_XY_YZ_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri z y (tri y x y)))
      (tri y y (tri x z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y x y))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri y y x)
    y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_z x z z x))) (tie_N12_x x (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_xyyy x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y x y y x)) (tie_back tie_refl tie_meet (tie_N12_y x y y x)))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x x
    y y)))))))) (tie_back tie_refl tie_meet (tie_N12_x x x (tri y y y) y)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xy_x) (tie_N12_x y y (tri y y y) y)) (tie_trans tie_refl
    tie_meet (tie_N23_x y y (tri y y y) y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x y y y)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_y x y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_z x z x x))))))) (tie_trans tie_refl tie_meet (tie_N12_z x z y y) (tie_N23_z x z y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the merge
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_merge_F_XY_YZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri z y (tri y x z)))
      (tri y y (tri x z (tri z y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y x z))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri y y x)
    z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_z x z z x))) (tie_N12_x x (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_xyyy x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y x y y x)) (tie_back tie_refl tie_meet (tie_N12_y x y y x)))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x x
    y y)))))))) (tie_back tie_refl tie_meet (tie_N12_x x x (tri y y y) z)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong hub_xy_x) (tie_N12_x y y (tri y y y) z)) (tie_trans tie_refl
    tie_meet (tie_N23_x y y (tri y y y) z) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x y y z)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_y x y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_z x z x x))))))) (tie_trans tie_refl tie_meet (tie_N12_z x z y z) (tie_N23_z x z y z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the merge
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_merge_F_XY_ZX_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri z y (tri y x x)))
      (tri z z (tri y x (tri x z x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y x x))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z x x (tri y y x) x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    hub_xy_x) hub_xz_x)) (tie_TF_xzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x
    x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x x (tri y y y) x x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_y x y y x) (tie_trans tie_refl tie_meet (tie_TF_xyyy x) (tie_back tie_refl tie_meet (tie_N23_z z
    z x x))))) (tie_N12_x z (tri z z x) x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z
    (tri z z x) x x) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet
    (tie_N23_z z (tri z z x) z x)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x))
    (tie_N12_x x x z z)) (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_back tie_refl tie_meet (tie_TF_zyyy
    z))))) (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) x) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y z x)) (Nesting.at1
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_back tie_refl tie_meet (tie_N12_x y x x
    x))))))) (tie_trans tie_refl tie_meet (tie_N12_x y x z x) (tie_N23_x y x z x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the merge
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_merge_F_XY_ZX_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri z y (tri y x y)))
      (tri z z (tri y x (tri x z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y x y))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri y y x)
    y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x)
    hub_xz_x)) (tie_TF_xzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x))
    (tie_back tie_refl tie_meet (tie_N12_y y y x x))))) (tie_back tie_refl tie_meet (tie_N12_x x (tri y y y) x y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_y x y y x) (tie_trans tie_refl tie_meet (tie_TF_xyyy x) (tie_back tie_refl tie_meet (tie_N23_z z
    z x x))))) (tie_N12_x z (tri z z x) x y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_N12_x x x x x)) (tie_trans tie_refl tie_meet (tie_N23_x x x x x) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z x z x x)))))) (tie_back
    tie_refl tie_meet (tie_TF_zyyy z)))))) (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) y) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y
    y y z y)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_back tie_refl
    tie_meet (tie_N12_x y x x x))))))) (tie_trans tie_refl tie_meet (tie_N12_x y x z y) (tie_N23_x y x z y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the merge
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_merge_F_XY_ZX_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri z y (tri y x z)))
      (tri z z (tri y x (tri x z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y x z))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri y y x)
    z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x)
    hub_xz_x)) (tie_TF_xzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x))
    (tie_back tie_refl tie_meet (tie_N12_y y y x x))))) (tie_back tie_refl tie_meet (tie_N12_x x (tri y y y) x z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_y x y y x) (tie_trans tie_refl tie_meet (tie_TF_xyyy x) (tie_back tie_refl tie_meet (tie_N23_z z
    z x x))))) (tie_N12_x z (tri z z x) x z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_N12_x x x x x)) (tie_trans tie_refl tie_meet (tie_N23_x x x x x) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z x z x x)))))) (tie_back
    tie_refl tie_meet (tie_TF_zyyy z)))))) (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) z) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y
    y y z z)) (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_back tie_refl
    tie_meet (tie_N12_x y x x x))))))) (tie_trans tie_refl tie_meet (tie_N12_x y x z z) (tie_N23_x y x z z))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yzzz tie_TF_zxxx
  tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the merge
frame, in front of every word, at the letter `x` -/
theorem twin_cycle_merge_F_YZ_ZX_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri x z (tri z y x)))
      (tri z z (tri y x (tri x z x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y z (tri z y x))) (tie_back tie_refl tie_meet (tie_N12_x y y z (tri z y x)))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_trans tie_refl tie_meet
    (tie_N12_x x x z (tri z y x)) (tie_back tie_refl tie_meet (tie_N23_z x (tri x x z) y x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x z) y x)) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy z)) (tie_back tie_refl tie_meet (tie_N23_y z y y z)))))
    (tie_N12_z z (tri y y y) y x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y z y) (tie_trans tie_refl tie_meet (tie_N23_y y y z y)
    (tie_back tie_refl tie_meet (tie_TF_zxxx y)))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x x
    y))) (tie_N12_y z (tri x x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x y x) (tie_N23_x x x y x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_TF_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z y z z x)) (tie_back tie_refl tie_meet (tie_N12_z y z z x)))))) (tie_back tie_refl tie_meet (tie_N12_z z
    (tri y z z) x x))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_z y z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))) (tie_back tie_refl tie_meet (tie_N12_x z
    y x z)))))) (tie_trans tie_refl tie_meet (tie_N23_x z (tri z y x) z x) (tie_N23_y z z x (tri x z x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yzzz tie_TF_zxxx
  tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the merge
frame, in front of every word, at the letter `y` -/
theorem twin_cycle_merge_F_YZ_ZX_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri x z (tri z y y)))
      (tri z z (tri y x (tri x z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y z (tri z y y))) (tie_back tie_refl tie_meet (tie_N12_x y y z (tri z y y)))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_trans tie_refl tie_meet
    (tie_N12_x x x z (tri z y y)) (tie_back tie_refl tie_meet (tie_N23_z x (tri x x z) y y))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x z) y y)) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy z)) (tie_back tie_refl tie_meet (tie_N23_y z y y z)))))
    (tie_N12_z z (tri y y y) y y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y z y) (tie_trans tie_refl tie_meet (tie_N23_y y y z y)
    (tie_back tie_refl tie_meet (tie_TF_zxxx y)))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x x
    y))) (tie_N12_y z (tri x x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x y x) (tie_N23_x x x y x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_TF_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z y z z x)) (tie_back tie_refl tie_meet (tie_N12_z y z z x)))))) (tie_back tie_refl tie_meet (tie_N12_z z
    (tri y z z) x x))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_z y z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))) (tie_back tie_refl tie_meet (tie_N12_x z
    y x z)))))) (tie_trans tie_refl tie_meet (tie_N23_x z (tri z y x) z y) (tie_N23_y z z x (tri x z y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yzzz tie_TF_zxxx
  tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the merge
frame, in front of every word, at the letter `z` -/
theorem twin_cycle_merge_F_YZ_ZX_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri x z (tri z y z)))
      (tri z z (tri y x (tri x z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y y z (tri z y z))) (tie_back tie_refl tie_meet (tie_N12_x y y z (tri z y z)))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_trans tie_refl tie_meet
    (tie_N12_x x x z (tri z y z)) (tie_back tie_refl tie_meet (tie_N23_z x (tri x x z) y z))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x z) y z)) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy z)) (tie_back tie_refl tie_meet (tie_N23_y z y y z)))))
    (tie_N12_z z (tri y y y) y z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y z y) (tie_trans tie_refl tie_meet (tie_N23_y y y z y)
    (tie_back tie_refl tie_meet (tie_TF_zxxx y)))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x x
    y))) (tie_N12_y z (tri x x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x y x) (tie_N23_x x x y x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_TF_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z y z z x)) (tie_back tie_refl tie_meet (tie_N12_z y z z x)))))) (tie_back tie_refl tie_meet (tie_N12_z z
    (tri y z z) x x))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_z y z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))) (tie_back tie_refl tie_meet (tie_N12_x z
    y x z)))))) (tie_trans tie_refl tie_meet (tie_N23_x z (tri z y x) z z) (tie_N23_y z z x (tri x z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the merge
frame, behind every word, at the letter `x` -/
theorem twin_cycle_merge_B_XX_YY_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri x z (tri x x z)))
      (tri x y (tri y x (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x x z (tri x x z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x z (tri x x
    z))) (tie_back tie_refl tie_meet (tie_N23_x (tri x x x) z x z)))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_trans tie_refl
    tie_meet (tie_N23_z (tri x x x) z z z) (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_N12_z z z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri x x x) z x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_N23_x (tri x x x) x x x))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x x (tri x x x)) (Nesting.at2 tie_refl tie_cong
    hub_xy_x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x) (tie_N23_y x y x (tri y y x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the merge
frame, behind every word, at the letter `y` -/
theorem twin_cycle_merge_B_XX_YY_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y x (tri x z (tri x x z)))
      (tri y y (tri y x (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y x z (tri x x z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y x z (tri x x
    z))) (tie_back tie_refl tie_meet (tie_N23_x (tri y x x) z x z)))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_trans tie_refl
    tie_meet (tie_N23_z (tri y x x) z z z) (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_N12_z z z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri y x x) z x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_N23_x (tri y x x) x x x))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x x (tri x x x)) (Nesting.at2 tie_refl tie_cong
    hub_xy_x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x) (tie_N23_y y y x (tri y y x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ YY` at the merge
frame, behind every word, at the letter `z` -/
theorem twin_cycle_merge_B_XX_YY_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri z x (tri x z (tri x x z)))
      (tri z y (tri y x (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x z x z (tri x x z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x z (tri x x
    z))) (tie_back tie_refl tie_meet (tie_N23_x (tri z x x) z x z)))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_trans tie_refl
    tie_meet (tie_N23_z (tri z x x) z z z) (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_N12_z z z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri z x x) z x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_N23_x (tri z x x) x x x))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x (tri x x x)) (Nesting.at2 tie_refl tie_cong
    hub_xy_x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x) (tie_N23_y z y x (tri y y x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the merge
frame, behind every word, at the letter `x` -/
theorem twin_cycle_merge_B_XX_ZZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri x z (tri x x z)))
      (tri x z (tri z y (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z (tri x x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x z (tri x x z))) (tie_back tie_refl
    tie_meet (tie_N23_x (tri x x x) z x z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z x z x x)))))) (tie_N12_z x z (tri
    z x x) z)) (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) z) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back
    tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z z (tri z z z) x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z z x) (tie_N23_z z z z x)) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x z z x x)) (tie_back tie_refl tie_meet (tie_N12_x z z x x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet hub_xz_x) hub_xy_x)) (tie_trans tie_refl tie_meet (tie_N12_x y y x x) (tie_N23_x y y x x)))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y y y y x)) (tie_back tie_refl tie_meet (tie_N12_y y y y x))))))) (tie_back tie_refl
    tie_meet (tie_N12_y z (tri y y y) x x)))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_z y z x x)))))) (tie_N23_z z y z y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the merge
frame, behind every word, at the letter `y` -/
theorem twin_cycle_merge_B_XX_ZZ_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y x (tri x z (tri x x z)))
      (tri y z (tri z y (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x z (tri x x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y x z (tri x x z))) (tie_back tie_refl
    tie_meet (tie_N23_x (tri y x x) z x z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x y x x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z y z x x)))))) (tie_N12_z y z (tri
    z x x) z)) (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) z) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back
    tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z z (tri z z z) x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z z x) (tie_N23_z z z z x)) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x z z x x)) (tie_back tie_refl tie_meet (tie_N12_x z z x x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet hub_xz_x) hub_xy_x)) (tie_trans tie_refl tie_meet (tie_N12_x y y x x) (tie_N23_x y y x x)))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y y y y x)) (tie_back tie_refl tie_meet (tie_N12_y y y y x))))))) (tie_back tie_refl
    tie_meet (tie_N12_y z (tri y y y) x x)))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_z y z x x)))))) (tie_N23_z z y z y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XX ~ ZZ` at the merge
frame, behind every word, at the letter `z` -/
theorem twin_cycle_merge_B_XX_ZZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri z x (tri x z (tri x x z)))
      (tri z z (tri z y (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x z (tri x x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x z (tri x x z))) (tie_back tie_refl
    tie_meet (tie_N23_x (tri z x x) z x z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_N12_z z z (tri
    z x x) z)) (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) z) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back
    tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z z (tri z z z) x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z z x) (tie_N23_z z z z x)) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x z z x x)) (tie_back tie_refl tie_meet (tie_N12_x z z x x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet hub_xz_x) hub_xy_x)) (tie_trans tie_refl tie_meet (tie_N12_x y y x x) (tie_N23_x y y x x)))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xy_x) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y y y y x)) (tie_back tie_refl tie_meet (tie_N12_y y y y x))))))) (tie_back tie_refl
    tie_meet (tie_N12_y z (tri y y y) x x)))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_z y z x x)))))) (tie_N23_z z y z y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the merge
frame, behind every word, at the letter `x` -/
theorem twin_cycle_merge_B_YY_ZZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x y (tri y x (tri y y x)))
      (tri x z (tri z y (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x y x (tri y y x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xy_x)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z x z x (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri x z z) x x x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_trans tie_refl tie_meet
    (tie_N23_y (tri x z z) y x x) (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x y
    x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet
    (tie_N12_y y y x x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y (tri x z z) y y y)) (tie_N12_z x z (tri y y y) y)) (tie_trans tie_refl tie_meet (tie_N23_z x z (tri y y
    y) y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_z y z x x)))))) (tie_N23_z z y z y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the merge
frame, behind every word, at the letter `y` -/
theorem twin_cycle_merge_B_YY_ZZ_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri y x (tri y y x)))
      (tri y z (tri z y (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y x (tri y y x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xy_x)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z y z x (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri y z z) x x x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_trans tie_refl tie_meet
    (tie_N23_y (tri y z z) y x x) (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x y
    x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet
    (tie_N12_y y y x x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y (tri y z z) y y y)) (tie_N12_z y z (tri y y y) y)) (tie_trans tie_refl tie_meet (tie_N23_z y z (tri y y
    y) y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_z y z x x)))))) (tie_N23_z z y z y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YY ~ ZZ` at the merge
frame, behind every word, at the letter `z` -/
theorem twin_cycle_merge_B_YY_ZZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri z y (tri y x (tri y y x)))
      (tri z z (tri z y (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y z y x (tri y y x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xy_x)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z z z x (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri z z z) x x x))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_trans tie_refl tie_meet
    (tie_N23_y (tri z z z) y x x) (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x y
    x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xy_x) (tie_back tie_refl tie_meet
    (tie_N12_y y y x x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y (tri z z z) y y y)) (tie_N12_z z z (tri y y y) y)) (tie_trans tie_refl tie_meet (tie_N23_z z z (tri y y
    y) y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_back tie_refl tie_meet
    (tie_N12_z y z x x)))))) (tie_N23_z z y z y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the merge
frame, behind every word, at the letter `x` -/
theorem twin_cycle_merge_B_YX_XZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri x y (tri y x (tri x x z)))
      (tri x x (tri x z (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x y x (tri x x z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri y y x) x
    z)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xy_x)) (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_N23_x x x x x)))))) (tie_trans tie_refl
    tie_meet (tie_N23_x x x (tri x x x) z) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_z x (tri x x x) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z x) (tie_N23_x x x z x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet (tie_N12_y z y y x)))))) (tie_back tie_refl
    tie_meet (tie_N12_y x (tri z y y) x x)))))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri z y y) y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x (tri z y y)
    y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y
    z y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x))
    (tie_back tie_refl tie_meet (tie_N12_x z x x x)))))) (tie_N23_x (tri x x x) z x y))) (tie_trans tie_refl tie_meet
    (tie_N12_x x x z (tri x x y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xz_y) (tie_N23_x x x
    z (tri z z y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the merge
frame, behind every word, at the letter `y` -/
theorem twin_cycle_merge_B_YX_XZ_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri y y (tri y x (tri x x z)))
      (tri y x (tri x z (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y x (tri x x z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y (tri y y x) x
    z)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xy_x)) (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_N23_x x x x x)))))) (tie_trans tie_refl
    tie_meet (tie_N23_x y x (tri x x x) z) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_z x (tri x x x) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z x) (tie_N23_x x x z x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet (tie_N12_y z y y x)))))) (tie_back tie_refl
    tie_meet (tie_N12_y x (tri z y y) x x)))))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri z y y) y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y x (tri z y y)
    y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y
    z y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x))
    (tie_back tie_refl tie_meet (tie_N12_x z x x x)))))) (tie_N23_x (tri y x x) z x y))) (tie_trans tie_refl tie_meet
    (tie_N12_x y x z (tri x x y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xz_y) (tie_N23_x y x
    z (tri z z y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ XZ` at the merge
frame, behind every word, at the letter `z` -/
theorem twin_cycle_merge_B_YX_XZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri z y (tri y x (tri x x z)))
      (tri z x (tri x z (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y z y x (tri x x z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z (tri y y x) x
    z)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet hub_xy_x)) (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_N23_x x x x x)))))) (tie_trans tie_refl
    tie_meet (tie_N23_x z x (tri x x x) z) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_z x (tri x x x) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z x) (tie_N23_x x x z x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet (tie_N12_y z y y x)))))) (tie_back tie_refl
    tie_meet (tie_N12_y x (tri z y y) x x)))))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri z y y) y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x (tri z y y)
    y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y
    z y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x))
    (tie_back tie_refl tie_meet (tie_N12_x z x x x)))))) (tie_N23_x (tri z x x) z x y))) (tie_trans tie_refl tie_meet
    (tie_N12_x z x z (tri x x y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong hub_xz_y) (tie_N23_x z x
    z (tri z z y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the merge
frame, behind every word, at the letter `x` -/
theorem twin_cycle_merge_B_YX_ZY_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x y (tri y x (tri x x z)))
      (tri x z (tri z y (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y x (tri x x z)))
    (tie_back tie_refl tie_meet (tie_N23_x x (tri y y x) x z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_trans tie_refl tie_meet (tie_N12_x z z x x) (tie_N23_x z z x x))))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri x x x) z) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z x z x x))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z (tri x z z) x x) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z z x) (tie_N23_z x z z
    x)) (tie_trans tie_refl tie_meet (tie_TF_xzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y x x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x))))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x z (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z y y x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xzzz tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the merge
frame, behind every word, at the letter `y` -/
theorem twin_cycle_merge_B_YX_ZY_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri y x (tri x x z)))
      (tri y z (tri z y (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x z)))
    (tie_back tie_refl tie_meet (tie_N23_x y (tri y y x) x z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_trans tie_refl tie_meet (tie_N12_x z z x x) (tie_N23_x z z x x))))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri x x x) z) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z x z x x))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z (tri x z z) x x) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z z x) (tie_N23_z x z z
    x)) (tie_trans tie_refl tie_meet (tie_TF_xzzz x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y x x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x))))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x z (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z y y x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_xzzz
  tie_TF_yxxx tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YX ~ ZY` at the merge
frame, behind every word, at the letter `z` -/
theorem twin_cycle_merge_B_YX_ZY_z (hub_xy_y : R (tri x x y) (tri y y y)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri z y (tri y x (tri x x z)))
      (tri z z (tri z y (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x y x x z))) (tie_N12_z y (tri x x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z x)
    (tie_N23_x x x z x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_zyyy x)) (tie_back tie_refl
    tie_meet (tie_N23_y z y y x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_y) hub_xz_y)) (tie_N23_z z z y x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x))))))) (tie_back tie_refl
    tie_meet (tie_N12_x y (tri y x x) x x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z
    y (tri y x x) x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_TF_xzzz x)) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z z x))) (tie_N12_x x (tri z z z) x x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_z z z x x) (tie_N23_z z z x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_TF_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y x)) (tie_back tie_refl
    tie_meet (tie_N12_y x y y x)))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri x y y) x x))))) (tie_back tie_refl
    tie_meet (tie_N12_y x x y y))))))) (tie_trans tie_refl tie_meet (tie_N23_y z (tri x x y) y x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_y) (tie_N23_z z z y (tri y y x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_TF_yxxx tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the merge
frame, behind every word, at the letter `x` -/
theorem twin_cycle_merge_B_XZ_ZY_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri x x (tri x z (tri z z y)))
      (tri x z (tri z y (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_z x z z y))) (tie_N12_y x (tri z z z) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z y x)
    (tie_N23_z z z y x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x))))))
    (tie_back tie_refl tie_meet (tie_N12_x x (tri y x x) x x)))))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri y x
    x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x (tri y x x) x)) (tie_N23_x (tri x
    x x) y x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x y (tri x x x)) (Nesting.at3
    tie_refl tie_cong hub_xy_x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_y) (tie_N23_z x z
    y (tri y y x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_TF_yxxx tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the merge
frame, behind every word, at the letter `y` -/
theorem twin_cycle_merge_B_XZ_ZY_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri y x (tri x z (tri z z y)))
      (tri y z (tri z y (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_z x z z y))) (tie_N12_y x (tri z z z) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z y x)
    (tie_N23_z z z y x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x))))))
    (tie_back tie_refl tie_meet (tie_N12_x x (tri y x x) x x)))))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri y x
    x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y x (tri y x x) x)) (tie_N23_x (tri y
    x x) y x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x y (tri x x x)) (Nesting.at3
    tie_refl tie_cong hub_xy_x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_y) (tie_N23_z y z
    y (tri y y x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_TF_yxxx tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XZ ~ ZY` at the merge
frame, behind every word, at the letter `z` -/
theorem twin_cycle_merge_B_XZ_ZY_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_y : R (tri x x y) (tri z z y)) :
    R (tri z x (tri x z (tri z z y)))
      (tri z z (tri z y (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_z x z z y))) (tie_N12_y x (tri z z z) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z y x)
    (tie_N23_z z z y x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yxxx x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x))))))
    (tie_back tie_refl tie_meet (tie_N12_x x (tri y x x) x x)))))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri y x
    x) x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x (tri y x x) x)) (tie_N23_x (tri z
    x x) y x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x y (tri x x x)) (Nesting.at3
    tie_refl tie_cong hub_xy_x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_y) (tie_N23_z z z
    y (tri y y x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_TF_yxxx
  tie_TF_yzzz tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the merge
frame, behind every word, at the letter `x` -/
theorem twin_cycle_merge_B_XY_YZ_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri x z (tri y y x)))
      (tri x y (tri y x (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x x z (tri y y x))) (tie_back tie_refl tie_meet (tie_N12_x x x z (tri y y x)))) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x)
    hub_xz_x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri x x x) z z x)) (tie_N12_x x x
    (tri z z z) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z z z) x)
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x
    (tri z z z) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_N23_z z z x x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_TF_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y x))
    (tie_back tie_refl tie_meet (tie_N12_y x y y x)))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri x y y) x
    x)))))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x y y) y)))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_TF_yzzz y)) (tie_pbB_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_z y z z y))) (tie_N12_y y (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z y x) (tie_trans tie_refl tie_meet
    (tie_N23_z z z y x) (tie_back tie_refl tie_meet (tie_TF_yxxx x)))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong hub_xz_x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y x z x))
    (tie_back tie_refl tie_meet (tie_N12_z y x z x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z y (tri y x z) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x y y z z)))))))) (tie_trans tie_refl
    tie_meet (tie_N23_y x y (tri x z z) y) (Nesting.at3 tie_refl tie_cong (tie_N23_z y x z y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the merge
frame, behind every word, at the letter `y` -/
theorem twin_cycle_merge_B_XY_YZ_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y x (tri x z (tri y y x)))
      (tri y y (tri y x (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y x z (tri y y x))) (tie_back tie_refl tie_meet (tie_N12_x y x z (tri y y x)))) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x)
    hub_xz_x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri y x x) z z x)) (tie_N12_x y x
    (tri z z z) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri z z z) x)
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x
    (tri z z z) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_N23_z z z x x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_TF_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y x))
    (tie_back tie_refl tie_meet (tie_N12_y x y y x)))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri x y y) x
    x)))))) (tie_back tie_refl tie_meet (tie_N23_x y x (tri x y y) y)))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x
    x x y y)) (tie_back tie_refl tie_meet (tie_N12_x x x y y))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong hub_xy_x) (tie_trans tie_refl tie_meet (tie_N12_x y y y y) (tie_N23_x y y y y))))) (tie_trans tie_refl
    tie_meet (tie_N23_y y y (tri x y y) y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y x y x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x))
    (tie_back tie_refl tie_meet (tie_N12_z x z x x)))))) (tie_N23_z y x z y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_xyyy tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ YZ` at the merge
frame, behind every word, at the letter `z` -/
theorem twin_cycle_merge_B_XY_YZ_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri z x (tri x z (tri y y x)))
      (tri z y (tri y x (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x z x z (tri y y x))) (tie_back tie_refl tie_meet (tie_N12_x z x z (tri y y x)))) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x)
    hub_xz_x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri z x x) z z x)) (tie_N12_x z x
    (tri z z z) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri z z z) x)
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x
    (tri z z z) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_N23_z z z x x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_TF_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y x))
    (tie_back tie_refl tie_meet (tie_N12_y x y y x)))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri x y y) x
    x)))))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) y)))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x
    x x y y)) (tie_back tie_refl tie_meet (tie_N12_x x x y y))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong hub_xy_x) (tie_trans tie_refl tie_meet (tie_N12_x y y y y) (tie_N23_x y y y y))))) (tie_trans tie_refl
    tie_meet (tie_N23_y z y (tri x y y) y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y x y x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet hub_xy_x) hub_xz_x))
    (tie_back tie_refl tie_meet (tie_N12_z x z x x)))))) (tie_N23_z y x z y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the merge
frame, behind every word, at the letter `x` -/
theorem twin_cycle_merge_B_XY_ZX_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x x (tri x z (tri y y x)))
      (tri x z (tri z y (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x x z (tri y y x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x z (tri y y
    x))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x (tri x x x) z x x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z x z x x)))))) (tie_N12_z x z (tri z x x) x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x))))) (tie_trans
    tie_refl tie_meet (tie_N23_x x (tri z x x) x x) (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back
    tie_refl tie_meet (tie_N12_z x z x x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x (tri z x x) z z)) (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri z x x) x x x) (tie_N12_x z x (tri x z x) x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_TF_zyyy x)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xy_x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x x)) (tie_back tie_refl
    tie_meet (tie_N12_x z y x x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z (tri z y x)
    x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z z x x)))))))) (tie_trans tie_refl tie_meet (tie_N23_z x z (tri y
    x x) z) (Nesting.at3 tie_refl tie_cong (tie_N23_x z y x z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the merge
frame, behind every word, at the letter `y` -/
theorem twin_cycle_merge_B_XY_ZX_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y x (tri x z (tri y y x)))
      (tri y z (tri z y (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y x z (tri y y x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y x z (tri y y
    x))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x (tri y x x) z x x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x y x x x) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z y z x x)))))) (tie_N12_z y z (tri z x x) x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x))))) (tie_trans
    tie_refl tie_meet (tie_N23_x y (tri z x x) x x) (Nesting.at3 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong hub_xz_x) (tie_back
    tie_refl tie_meet (tie_N12_z x z x x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x y (tri z x x) z z)) (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri z x x) x x x) (tie_N12_x z x (tri x z x) x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_TF_zyyy x)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xy_x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x x)) (tie_back tie_refl
    tie_meet (tie_N12_x z y x x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z (tri z y x)
    x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y z z x x)))))))) (tie_trans tie_refl tie_meet (tie_N23_z y z (tri y
    x x) z) (Nesting.at3 tie_refl tie_cong (tie_N23_x z y x z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_zxxx tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `XY ~ ZX` at the merge
frame, behind every word, at the letter `z` -/
theorem twin_cycle_merge_B_XY_ZX_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri z x (tri x z (tri y y x)))
      (tri z z (tri z y (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x z x z (tri y y x))) (tie_back tie_refl tie_meet (tie_N12_x z x z (tri y y x)))) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet hub_xy_x)) (tie_back tie_refl tie_meet
    (tie_N23_x (tri z x x) z x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong hub_xz_x) (tie_back tie_refl tie_meet (tie_N12_z z z x x)))))) (tie_N12_z z z (tri z x x) x))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x z (tri z x x) x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x x)
    (tie_N23_x z x x x)) (tie_trans tie_refl tie_meet (tie_TF_zxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y y y z x)) (tie_back tie_refl tie_meet (tie_N12_y y y z x)))))) (tie_back tie_refl tie_meet
    (tie_N12_z z (tri y y y) x x))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet hub_xy_x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))) (tie_N23_x z y x
    z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yzzz tie_TF_zxxx
  tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the merge
frame, behind every word, at the letter `x` -/
theorem twin_cycle_merge_B_YZ_ZX_x (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri x y (tri y x (tri z z y)))
      (tri x z (tri z y (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y x (tri z z y)))
    (tie_back tie_refl tie_meet (tie_N23_z x (tri y y x) z y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet hub_xy_x)) (tie_N12_x x x z z)) (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_back
    tie_refl tie_meet (tie_TF_zyyy z))))) (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y z) y) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y z y) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_TF_zxxx y)) (tie_back tie_refl tie_meet (tie_N23_x z x x y)))))
    (tie_N12_y z (tri x x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x y x) (tie_N23_x x x y x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_TF_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y
    z z x)) (tie_back tie_refl tie_meet (tie_N12_z y z z x)))))) (tie_back tie_refl tie_meet (tie_N12_z z (tri y z z)
    x x))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_N12_z y z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))) (tie_N23_x z y x z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yzzz tie_pbB_x
  in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the merge
frame, behind every word, at the letter `y` -/
theorem twin_cycle_merge_B_YZ_ZX_y (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri y y (tri y x (tri z z y)))
      (tri y z (tri z y (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x (tri z z y)))
    (tie_back tie_refl tie_meet (tie_N23_z y (tri y y x) z y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet hub_xy_x) hub_xz_x)) (tie_trans tie_refl tie_meet (tie_N12_x z z z z) (tie_N23_x z z z z))))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri x z z) y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_N12_z x z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x x x x x)))))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y
    z (tri x x x) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x x x y x) (tie_N23_x x x y x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_TF_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z z x))
    (tie_back tie_refl tie_meet (tie_N12_z y z z x)))))) (tie_back tie_refl tie_meet (tie_N12_z z (tri y z z) x
    x)))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_N12_z y z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))) (tie_N23_x z y x z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_TF_yzzz tie_TF_zxxx
  tie_TF_zyyy tie_pbB_x in
/-- the twin with the squares tied at the letters (`hub_<b><c>_<a>`, premises): the fold tie `YZ ~ ZX` at the merge
frame, behind every word, at the letter `z` -/
theorem twin_cycle_merge_B_YZ_ZX_z (hub_xy_x : R (tri x x x) (tri y y x)) (hub_xz_x : R (tri x x x) (tri z z x)) :
    R (tri z y (tri y x (tri z z y)))
      (tri z z (tri z y (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y x (tri z z y)))
    (tie_back tie_refl tie_meet (tie_N23_z z (tri y y x) z y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet hub_xy_x)) (tie_N12_x x x z z)) (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_back
    tie_refl tie_meet (tie_TF_zyyy z))))) (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) y) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y z y) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_TF_zxxx y)) (tie_back tie_refl tie_meet (tie_N23_x z x x y)))))
    (tie_N12_y z (tri x x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x y x) (tie_N23_x x x y x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_TF_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y
    z z x)) (tie_back tie_refl tie_meet (tie_N12_z y z z x)))))) (tie_back tie_refl tie_meet (tie_N12_z z (tri y z z)
    x x))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_N12_z y z x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    hub_xz_x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))) (tie_N23_x z y x z)))))))

end twc

end Tristar3
