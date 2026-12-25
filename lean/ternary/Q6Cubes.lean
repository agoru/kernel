module

prelude
public import Q6Colour
public import Q6Levels5

/-!
# The frame of the cubes: the pull-backs along a doubled cube, the frame, and a theorem read at it

Over `Q6Colour`, whose closed ties are the law's rules at the frame of the cubes `(x^3, y^3, z^3)` that name a letter
and tie by `R` alone, and `Q6Levels5`, whose vertex is read at that frame here. Nothing here is assumed.

At the pull law a frame lists, for every rule that names a letter and ties by `R` alone, the theorem written before that
is that rule with each letter read as its word: the nesting at the cubes (`colour_N12_<a>`, `colour_N23_<a>`) and the
cube clauses in front (`colour_F_<b><a>`) of `Q6Colour`, closed ties, and the pull-back along a doubled cube in front and
behind (`pbF3_<a>`, `pbB3_<a>`), derived rules written here, each from its one premise. So every rule of the law has its
image. The emitter checks that each is the image of its rule, and writes the frame's list here. A theorem read at the frame is applied at those alone: its letters are the three cubes,
and each rule it names is passed as its image. So the theorem at the frame is a substitution instance of a closed tie at
those theorems: no map on words is written, and no word but the three cubes is read.

* **The pull-back along a doubled cube** (`pbF3_<a>` in front, undo at `a^3`; `pbB3_<a>` behind, odnu at `a^3`): from
  `[a^3 a^3 u] ~ [a^3 a^3 v]`, `u ~ v`, a chain from the premise: `a^3 a^3` written as three doubled letters by the
  nesting at `a` (`unnest3_<a>`, `unnest3b_<a>`, three steps each) on each side, then the pull-back along the doubled `a`
  three times.
* **The vertex at the cubes** (`theta_YP_XT_cube`, `theta_YP_ZTp_cube`): the vertex of `Q6Levels5` read at the frame
  `cube`, one application of the theorem at the letters.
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

/-! ## The pull-back along a doubled cube, in front and behind, from the pull-back along the doubled letter -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- `x^3 x^3` in front of every word, as three doubled letters: the nesting at `x` and the form alone -/
theorem unnest3_x (w : Word) :
    R (Word.tri (Word.tri x x x) (Word.tri x x x) w)
      (Word.tri x x (Word.tri x x (Word.tri x x w))) :=
  tie_meet (tie_meet (tie_N23_x x x (Word.tri x x x) w) (tie_meet (tie_N12_x x x (Word.tri x x x) w) (tie_refl (Word.tri (Word.tri x x x) (Word.tri x x x) w)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x x x w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x in
/-- the pull-back along `x^3 x^3` in front (undo at `x^3`): the nesting at `x` on each side (the steps of
`unnest3_x`, written out), then the pull-back along the doubled `x` three times -/
theorem pbF3_x {u v : Word}
    (h1 : R (Word.tri (Word.tri x x x) (Word.tri x x x) u) (Word.tri (Word.tri x x x) (Word.tri x x x) v)) :
    R u
      v :=
  tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x x x u)) (tie_meet (tie_N23_x x x (Word.tri x x x) u) (tie_meet (tie_meet (tie_N23_x x x (Word.tri x x x) v) (tie_meet (tie_N12_x x x (Word.tri x x x) v) (tie_meet (h1) (tie_N12_x x x (Word.tri x x x) u)))) (tie_cong (tie_refl x) (tie_refl x) (tie_N23_x x x x v)))))))

include tie_refl tie_meet tie_N12_x tie_N23_x in
/-- `x^3 x^3` behind every word, as three doubled letters: the nesting at `x` and the form alone -/
theorem unnest3b_x (w : Word) :
    R (Word.tri w (Word.tri x x x) (Word.tri x x x))
      (Word.tri (Word.tri (Word.tri w x x) x x) x x) :=
  tie_meet (tie_N12_x w x x (Word.tri x x x)) (tie_meet (tie_N23_x (Word.tri w x x) x x x) (tie_meet (tie_N12_x (Word.tri w x x) x x x) (tie_refl (Word.tri (Word.tri (Word.tri w x x) x x) x x))))

include tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x in
/-- the pull-back along `x^3 x^3` behind (odnu at `x^3`): `unnest3b_x` on each side, then the pull-back along the doubled `x` three times -/
theorem pbB3_x {u v : Word}
    (h1 : R (Word.tri u (Word.tri x x x) (Word.tri x x x)) (Word.tri v (Word.tri x x x) (Word.tri x x x))) :
    R u
      v :=
  tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (unnest3b_x tie_refl tie_meet tie_N12_x tie_N23_x u)) (tie_trans tie_refl tie_meet (h1) (unnest3b_x tie_refl tie_meet tie_N12_x tie_N23_x v)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- `y^3 y^3` in front of every word, as three doubled letters: `unnest3_x` read at the relabelling `swap_xy` (`x`
and `y` exchanged), one application -/
theorem unnest3_y (w : Word) :
    R (Word.tri (Word.tri y y y) (Word.tri y y y) w)
      (Word.tri y y (Word.tri y y (Word.tri y y w))) :=
  unnest3_x (x := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y w

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y in
/-- the pull-back along `y^3 y^3` in front (undo at `y^3`): `pbF3_x` read at the relabelling `swap_xy` (`x` and `y`
exchanged), one application -/
theorem pbF3_y {u v : Word}
    (h1 : R (Word.tri (Word.tri y y y) (Word.tri y y y) u) (Word.tri (Word.tri y y y) (Word.tri y y y) v)) :
    R u
      v :=
  pbF3_x (x := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y (h1)

include tie_refl tie_meet tie_N12_y tie_N23_y in
/-- `y^3 y^3` behind every word, as three doubled letters: `unnest3b_x` read at the relabelling `swap_xy` (`x` and
`y` exchanged), one application -/
theorem unnest3b_y (w : Word) :
    R (Word.tri w (Word.tri y y y) (Word.tri y y y))
      (Word.tri (Word.tri (Word.tri w y y) y y) y y) :=
  unnest3b_x (x := y) tie_refl tie_meet tie_N12_y tie_N23_y w

include tie_refl tie_meet tie_N12_y tie_N23_y tie_pbB_y in
/-- the pull-back along `y^3 y^3` behind (odnu at `y^3`): `pbB3_x` read at the relabelling `swap_xy` (`x` and `y`
exchanged), one application -/
theorem pbB3_y {u v : Word}
    (h1 : R (Word.tri u (Word.tri y y y) (Word.tri y y y)) (Word.tri v (Word.tri y y y) (Word.tri y y y))) :
    R u
      v :=
  pbB3_x (x := y) tie_refl tie_meet tie_N12_y tie_N23_y tie_pbB_y (h1)

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- `z^3 z^3` in front of every word, as three doubled letters: `unnest3_x` read at the relabelling `cyc_xzy` (`x`
read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem unnest3_z (w : Word) :
    R (Word.tri (Word.tri z z z) (Word.tri z z z) w)
      (Word.tri z z (Word.tri z z (Word.tri z z w))) :=
  unnest3_x (x := z) tie_refl tie_meet tie_cong tie_N12_z tie_N23_z w

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z in
/-- the pull-back along `z^3 z^3` in front (undo at `z^3`): `pbF3_x` read at the relabelling `cyc_xzy` (`x` read as
`z`, `y` as `x`, `z` as `y`), one application -/
theorem pbF3_z {u v : Word}
    (h1 : R (Word.tri (Word.tri z z z) (Word.tri z z z) u) (Word.tri (Word.tri z z z) (Word.tri z z z) v)) :
    R u
      v :=
  pbF3_x (x := z) tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z (h1)

include tie_refl tie_meet tie_N12_z tie_N23_z in
/-- `z^3 z^3` behind every word, as three doubled letters: `unnest3b_x` read at the relabelling `cyc_xzy` (`x` read
as `z`, `y` as `x`, `z` as `y`), one application -/
theorem unnest3b_z (w : Word) :
    R (Word.tri w (Word.tri z z z) (Word.tri z z z))
      (Word.tri (Word.tri (Word.tri w z z) z z) z z) :=
  unnest3b_x (x := z) tie_refl tie_meet tie_N12_z tie_N23_z w

include tie_refl tie_meet tie_N12_z tie_N23_z tie_pbB_z in
/-- the pull-back along `z^3 z^3` behind (odnu at `z^3`): `pbB3_x` read at the relabelling `cyc_xzy` (`x` read as
`z`, `y` as `x`, `z` as `y`), one application -/
theorem pbB3_z {u v : Word}
    (h1 : R (Word.tri u (Word.tri z z z) (Word.tri z z z)) (Word.tri v (Word.tri z z z) (Word.tri z z z))) :
    R u
      v :=
  pbB3_x (x := z) tie_refl tie_meet tie_N12_z tie_N23_z tie_pbB_z (h1)

/-! ## The frame `cube`: `x` as `[x x x]`, `y` as `[y y y]`, `z` as `[z z z]`. The image of each rule, a theorem written
before, a closed tie or, for a rule with a premise, a derived rule from that premise: `tie_N12_x` is `colour_N12_x`,
`tie_N12_y` is `colour_N12_y`, `tie_N12_z` is `colour_N12_z`, `tie_N23_x` is `colour_N23_x`, `tie_N23_y` is
`colour_N23_y`, `tie_N23_z` is `colour_N23_z`, `tie_F_yxxx` is `colour_F_yx`, `tie_F_zxxx` is `colour_F_zx`,
`tie_F_xyyy` is `colour_F_xy`, `tie_F_zyyy` is `colour_F_zy`, `tie_F_xzzz` is `colour_F_xz`, `tie_F_yzzz` is
`colour_F_yz`, `tie_pbF_x` is `pbF3_x`, `tie_pbF_y` is `pbF3_y`, `tie_pbF_z` is `pbF3_z`, `tie_pbB_x` is `pbB3_x`,
`tie_pbB_y` is `pbB3_y`, `tie_pbB_z` is `pbB3_z` -/

/-! ## The vertex read at the frame of the cubes: one application of the theorem at the letters -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the vertex `yyy.P ~ xxx.T` at the frame of the cubes `(x^3, y^3, z^3)`, in every context `U W`: `theta_YP_XT` read at the frame `cube`, each rule it names at its image there -/
theorem theta_YP_XT_cube (U W : Word) :
    R (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) U W)))))
      (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) U W))))) :=
  theta_YP_XT (x := (Word.tri x x x)) (y := (Word.tri y y y)) (z := (Word.tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_N23_z tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (colour_F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (colour_F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) U W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the vertex `yyy.P ~ zzz.T'` at the frame of the cubes `(x^3, y^3, z^3)`, in every context `U W`: `theta_YP_ZTp` read at the frame `cube`, each rule it names at its image there -/
theorem theta_YP_ZTp_cube (U W : Word) :
    R (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) U W)))))
      (Word.tri (Word.tri z z z) (Word.tri z z z) (Word.tri (Word.tri z z z) (Word.tri y y y) (Word.tri (Word.tri y y y) (Word.tri y y y) (Word.tri (Word.tri x x x) (Word.tri x x x) (Word.tri (Word.tri x x x) U W))))) :=
  theta_YP_ZTp (x := (Word.tri x x x)) (y := (Word.tri y y y)) (z := (Word.tri z z z)) tie_refl tie_meet tie_cong (colour_N23_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (colour_N23_y tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (colour_F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) U W

end

end Tristar3

#print axioms Tristar3.unnest3_x
#print axioms Tristar3.pbF3_x
#print axioms Tristar3.unnest3b_x
#print axioms Tristar3.pbB3_x
#print axioms Tristar3.unnest3_y
#print axioms Tristar3.pbF3_y
#print axioms Tristar3.unnest3b_y
#print axioms Tristar3.pbB3_y
#print axioms Tristar3.unnest3_z
#print axioms Tristar3.pbF3_z
#print axioms Tristar3.unnest3b_z
#print axioms Tristar3.pbB3_z
#print axioms Tristar3.theta_YP_XT_cube
#print axioms Tristar3.theta_YP_ZTp_cube
