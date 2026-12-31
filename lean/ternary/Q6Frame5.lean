module

prelude
public import Q6Levels5

/-!
# The cube law read at the frame `(x^5, y^5, z^5)`: a theorem at another frame

Over `Q6Levels5` and the files under it, whose law is in `Prelude3` (the cube clauses and the pull-backs, assumed
there). Nothing here is assumed.

**The frame** `lv5` reads each letter `a` as the word `a^5 = [a a [a a a]]`, and lists, for every rule of the law that
names a letter and ties by `R` alone, the theorem written before that is that rule with each letter read so: the
nesting (`nest12_<a>5`, `nest23_<a>5`) and the cube clauses in front (`lv5F_*`) of `Q6Levels5`, closed ties, and the
pull-back along a doubled `a^5` in front and behind (`pbF5_*`, `pbB5_*`), derived rules written here, each from its
one premise. So every rule of the law has its image: the law's 21 rules hold at `lv5`, each a theorem that Lean
checks. A theorem read at the frame is applied at those alone: its letters are the frame's three words, and each rule it names is passed as its image. So the theorem at
the frame is a substitution instance of a closed tie, at those theorems: no map on words is written, and no word but
the frame's three is read.

* **The pull-back along a doubled `a^5`** (`pbF5_*` in front; `pbB5_*` behind): from `[a^5 a^5 u] ~ [a^5 a^5 v]`,
  `u ~ v`, a chain from the premise: `a^5 a^5` written as five doubled letters by the nesting at `a` (`unnest5_*`,
  `unnest5b_*`, six steps each) on each side, then the pull-back along the doubled `a` five times.

* **The vertex at the frame** (`theta_YP_XT_frame5`, `theta_YP_ZTp_frame5`): `theta_YP_XT` and `theta_YP_ZTp` read at
  the frame, one application each. They are the ties of `theta_YP_XT_level5` and `theta_YP_ZTp_level5`, which
  rewrite each cube step by hand.
* **Twice** (`theta_YP_XT_frame25`): `theta_YP_XT_frame5` read at the frame again, the vertex at
  `(x^25, y^25, z^25)`.

Each tie says that its pair holds, and no more.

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

/-! ## The pull-back along a doubled `a^5`, in front and behind: derived rules, each a chain from its one premise -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- `x^5 x^5` in front of every word, as five doubled letters: the nesting at `x` and the form alone -/
theorem unnest5_x (w : Word) :
    R (tri (tri x x (tri x x x)) (tri x x (tri x x x)) w)
      (tri x x (tri x x (tri x x (tri x x (tri x x w))))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl (tri x x (tri x x x))) (tie_refl w)) (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x (tri x x (tri x x x)) w)) (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x (tri x x (tri x x x)) w))) (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x (tri x x x) w))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_N23_x x x x w))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbF_x in
/-- the pull-back along `x^5 x^5` in front: `unnest5_x` on each side, then the pull-back along the doubled `x` five
times -/
theorem pbF5_x {u v : Word}
    (h1 : R (tri (tri x x (tri x x x)) (tri x x (tri x x x)) u) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) v)) :
    R u
      v :=
  tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (unnest5_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x u)) (tie_trans tie_refl tie_meet (h1) (unnest5_x tie_refl tie_meet tie_cong tie_N12_x tie_N23_x v)))))))

include tie_refl tie_meet tie_N12_x tie_N23_x in
/-- `x^5 x^5` behind of every word, as five doubled letters: the nesting at `x` and the form alone -/
theorem unnest5b_x (w : Word) :
    R (tri w (tri x x (tri x x x)) (tri x x (tri x x x)))
      (tri (tri (tri (tri (tri w x x) x x) x x) x x) x x) :=
  tie_meet (tie_N12_x w x (tri x x x) (tri x x (tri x x x))) (tie_meet (tie_N12_x (tri w x x) x x (tri x x (tri x x x))) (tie_meet (tie_N23_x (tri (tri w x x) x x) x x (tri x x x)) (tie_meet (tie_N12_x (tri (tri w x x) x x) x x (tri x x x)) (tie_meet (tie_N23_x (tri (tri (tri w x x) x x) x x) x x x) (tie_meet (tie_N12_x (tri (tri (tri w x x) x x) x x) x x x) (tie_refl (tri (tri (tri (tri (tri w x x) x x) x x) x x) x x)))))))

include tie_refl tie_meet tie_N12_x tie_N23_x tie_pbB_x in
/-- the pull-back along `x^5 x^5` behind: `unnest5b_x` on each side, then the pull-back along the doubled `x` five times
-/
theorem pbB5_x {u v : Word}
    (h1 : R (tri u (tri x x (tri x x x)) (tri x x (tri x x x))) (tri v (tri x x (tri x x x)) (tri x x (tri x x x)))) :
    R u
      v :=
  tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (unnest5b_x tie_refl tie_meet tie_N12_x tie_N23_x u)) (tie_trans tie_refl tie_meet (h1) (unnest5b_x tie_refl tie_meet tie_N12_x tie_N23_x v)))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- `y^5 y^5` in front of every word, as five doubled letters: `unnest5_x` read at the relabelling `swap_xy` (`x` and
`y` exchanged), one application -/
theorem unnest5_y (w : Word) :
    R (tri (tri y y (tri y y y)) (tri y y (tri y y y)) w)
      (tri y y (tri y y (tri y y (tri y y (tri y y w))))) :=
  unnest5_x (x := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y w

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y in
/-- the pull-back along `y^5 y^5` in front: `pbF5_x` read at the relabelling `swap_xy` (`x` and `y`
exchanged), one application -/
theorem pbF5_y {u v : Word}
    (h1 : R (tri (tri y y (tri y y y)) (tri y y (tri y y y)) u) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) v)) :
    R u
      v :=
  pbF5_x (x := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbF_y (h1)

include tie_refl tie_meet tie_N12_y tie_N23_y in
/-- `y^5 y^5` behind of every word, as five doubled letters: `unnest5b_x` read at the relabelling `swap_xy` (`x` and
`y` exchanged), one application -/
theorem unnest5b_y (w : Word) :
    R (tri w (tri y y (tri y y y)) (tri y y (tri y y y)))
      (tri (tri (tri (tri (tri w y y) y y) y y) y y) y y) :=
  unnest5b_x (x := y) tie_refl tie_meet tie_N12_y tie_N23_y w

include tie_refl tie_meet tie_N12_y tie_N23_y tie_pbB_y in
/-- the pull-back along `y^5 y^5` behind: `pbB5_x` read at the relabelling `swap_xy` (`x` and `y`
exchanged), one application -/
theorem pbB5_y {u v : Word}
    (h1 : R (tri u (tri y y (tri y y y)) (tri y y (tri y y y))) (tri v (tri y y (tri y y y)) (tri y y (tri y y y)))) :
    R u
      v :=
  pbB5_x (x := y) tie_refl tie_meet tie_N12_y tie_N23_y tie_pbB_y (h1)

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- `z^5 z^5` in front of every word, as five doubled letters: `unnest5_x` read at the relabelling `cyc_xzy` (`x`
read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem unnest5_z (w : Word) :
    R (tri (tri z z (tri z z z)) (tri z z (tri z z z)) w)
      (tri z z (tri z z (tri z z (tri z z (tri z z w))))) :=
  unnest5_x (x := z) tie_refl tie_meet tie_cong tie_N12_z tie_N23_z w

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z in
/-- the pull-back along `z^5 z^5` in front: `pbF5_x` read at the relabelling `cyc_xzy` (`x` read as
`z`, `y` as `x`, `z` as `y`), one application -/
theorem pbF5_z {u v : Word}
    (h1 : R (tri (tri z z (tri z z z)) (tri z z (tri z z z)) u) (tri (tri z z (tri z z z)) (tri z z (tri z z z)) v)) :
    R u
      v :=
  pbF5_x (x := z) tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_pbF_z (h1)

include tie_refl tie_meet tie_N12_z tie_N23_z in
/-- `z^5 z^5` behind of every word, as five doubled letters: `unnest5b_x` read at the relabelling `cyc_xzy` (`x` read
as `z`, `y` as `x`, `z` as `y`), one application -/
theorem unnest5b_z (w : Word) :
    R (tri w (tri z z (tri z z z)) (tri z z (tri z z z)))
      (tri (tri (tri (tri (tri w z z) z z) z z) z z) z z) :=
  unnest5b_x (x := z) tie_refl tie_meet tie_N12_z tie_N23_z w

include tie_refl tie_meet tie_N12_z tie_N23_z tie_pbB_z in
/-- the pull-back along `z^5 z^5` behind: `pbB5_x` read at the relabelling `cyc_xzy` (`x` read as
`z`, `y` as `x`, `z` as `y`), one application -/
theorem pbB5_z {u v : Word}
    (h1 : R (tri u (tri z z (tri z z z)) (tri z z (tri z z z))) (tri v (tri z z (tri z z z)) (tri z z (tri z z z)))) :
    R u
      v :=
  pbB5_x (x := z) tie_refl tie_meet tie_N12_z tie_N23_z tie_pbB_z (h1)

/-! ## The frame `(x^5, y^5, z^5)`: each letter read as its fifth power, each rule of the law at its image -/

/-! ## The frame `lv5`: `x` as `[x x [x x x]]`, `y` as `[y y [y y y]]`, `z` as `[z z [z z z]]`. The image of each rule,
a theorem written before, a closed tie or, for a rule with a premise, a derived rule from that premise: `tie_N12_x` is
`nest12_x5`, `tie_N12_y` is `nest12_y5`, `tie_N12_z` is `nest12_z5`, `tie_N23_x` is `nest23_x5`, `tie_N23_y` is
`nest23_y5`, `tie_N23_z` is `nest23_z5`, `tie_F_yxxx` is `lv5F_yx`, `tie_F_zxxx` is `lv5F_zx`, `tie_F_xyyy` is
`lv5F_xy`, `tie_F_zyyy` is `lv5F_zy`, `tie_F_xzzz` is `lv5F_xz`, `tie_F_yzzz` is `lv5F_yz`, `tie_pbF_x` is `pbF5_x`,
`tie_pbF_y` is `pbF5_y`, `tie_pbF_z` is `pbF5_z`, `tie_pbB_x` is `pbB5_x`, `tie_pbB_y` is `pbB5_y`, `tie_pbB_z` is
`pbB5_z` -/

/-! ## The vertex read at the frame: one application of the theorem at level n, and of that one again -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the vertex `yyy.P ~ xxx.T` at the frame `(x^5, y^5, z^5)`, in every context `U W`: `theta_YP_XT` read at
the frame `lv5`, each rule it names at its image there; the tie of `theta_YP_XT_level5` -/
theorem theta_YP_XT_frame5 (U W : Word) :
    R (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) U W)))))
      (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) U W))))) :=
  theta_YP_XT (x := (tri x x (tri x x x))) (y := (tri y y (tri y y y))) (z := (tri z z (tri z z z))) tie_refl tie_meet tie_cong (nest23_x5 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (nest23_y5 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (nest23_z5 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (lv5F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (lv5F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) U W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the vertex `yyy.P ~ zzz.T'` at the frame `(x^5, y^5, z^5)`, in every context `U W`: `theta_YP_ZTp` read
at the frame `lv5`, each rule it names at its image there; the tie of `theta_YP_ZTp_level5` -/
theorem theta_YP_ZTp_frame5 (U W : Word) :
    R (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) U W)))))
      (tri (tri z z (tri z z z)) (tri z z (tri z z z)) (tri (tri z z (tri z z z)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) U W))))) :=
  theta_YP_ZTp (x := (tri x x (tri x x x))) (y := (tri y y (tri y y y))) (z := (tri z z (tri z z z))) tie_refl tie_meet tie_cong (nest23_x5 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (nest23_y5 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (lv5F_zy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy) U W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the vertex `yyy.P ~ xxx.T` at the frame `(x^25, y^25, z^25)`, in every context `U W`:
`theta_YP_XT_frame5` read at the frame `lv5` again -/
theorem theta_YP_XT_frame25 (U W : Word) :
    R (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) U W)))))
      (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri (tri x x (tri x x x)) (tri x x (tri x x x)) (tri x x (tri x x x)))) (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) (tri (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri (tri y y (tri y y y)) (tri y y (tri y y y)) (tri y y (tri y y y)))) U W))))) :=
  theta_YP_XT_frame5 (x := (tri x x (tri x x x))) (y := (tri y y (tri y y y))) (z := (tri z z (tri z z z))) tie_refl tie_meet tie_cong (nest12_x5 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (nest12_y5 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (nest12_z5 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (nest23_x5 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x) (nest23_y5 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y) (nest23_z5 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z) (lv5F_yx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) (lv5F_zx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx) U W

end

end Tristar3

#print axioms Tristar3.unnest5_x
#print axioms Tristar3.pbF5_x
#print axioms Tristar3.unnest5b_x
#print axioms Tristar3.pbB5_x
#print axioms Tristar3.unnest5_y
#print axioms Tristar3.pbF5_y
#print axioms Tristar3.unnest5b_y
#print axioms Tristar3.pbB5_y
#print axioms Tristar3.unnest5_z
#print axioms Tristar3.pbF5_z
#print axioms Tristar3.unnest5b_z
#print axioms Tristar3.pbB5_z
#print axioms Tristar3.theta_YP_XT_frame5
#print axioms Tristar3.theta_YP_ZTp_frame5
#print axioms Tristar3.theta_YP_XT_frame25
