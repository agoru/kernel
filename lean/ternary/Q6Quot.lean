module

prelude
public import Q6

/-!
# The law of M read at the merged frame: its rules and the kernel's pull-back there

Over `Q6`, whose law is in `Prelude3` (the cube clauses and the pull-backs, assumed there). Nothing here is
assumed.

**The reading.** M' is the kernel's relation `R` read at the merged frame `X = [x x z]`, `Y = [y y x]`, `Z = [z z y]`: a word
of M written in its letters is read with each letter as its merged word, and two such words are tied in M' when `R`
ties their readings. Nothing is added to the law: no relation of M's own, no map listed, no pull-back into `R`.
So M' is the relation induced on the words of M by the kernel's law at the merge, written with no assumption.

* **M's law at the merged frame** (`mq_F1`, `mq_F2`, `mq_B1`, `mq_B2`, `mq_N12_*`, `mq_N23_*`): each rule of M restated
  at its frame's letters (the form, the nesting at the three letters, M's four centre clauses) read at `(X, Y, Z)`, a
  closed tie of `R`. The form (`tie_refl`, `tie_meet`, `tie_cong`) is `R`'s own. So every theorem of M over those 13
  rules holds at M' by one application, its rules passed as these ties: M is inside M'.
* **M's nesting at the image of its centre** (`mq_N12_XYZ`, `mq_N23_XYZ`): the nesting at `[X Y Z]`, the merged
  reading of M's centre `[x y z]`, by nine and eleven steps of the nesting at letters. At each word the
  frame writes, the nesting is a chain of such steps; at a variable word it is not stated.
* **The kernel's pull-back at the merged frame** (`mq_pbF_*`, `mq_pbB_*`): from `[C C u] ~ [C C v]`, `u ~ v`, and from
  `[u C C] ~ [v C C]`, `u ~ v`, at each merged letter `C`, derived rules. They are the kernel's pull-backs read at the
  frame, and no rule of M's law gives them (that M's law does not is read in a model). Each is a chain through named
  steps, closed ties of `R` (`mq_pbF_<C>_<k>`, `mq_pbB_<C>_<k>`).

So M' holds M's law and, beyond it, the read-back at its doubled letters: as a law of rules, M' is more than M.
Its closed ties are M's exactly when the merge adds none, which is a family of separations, not proved here.

Each chain of single steps applies a cube clause or the square at its place, and the words go from one bracketing
to the next by the nestings at letters; a lift or a nesting at a written word is written out as steps at letters.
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

/-! ## The four centre clauses of M at the merged frame -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- `[Y X w] ~ [X Z w]`: M's first front clause `yx ~ xz` at the merged frame -/
theorem mq_F1 (w : Word) :
    R (tri (tri y y x) (tri x x z) w)
      (tri (tri x x z) (tri z z y) w) :=
  tie_meet (tie_meet (tie_cong (tie_refl x) (tie_refl x) (tie_F_xzzz w)) (tie_meet (tie_F_yxxx (tri z z w)) (tie_meet (tie_cong (tie_refl y) (tie_refl x) (tie_N23_z x x z w)) (tie_meet (tie_N23_x y x (tri x z z) w) (tie_meet (tie_cong (tie_refl y) (tie_F_yxxx z) (tie_refl w)) (tie_meet (tie_N12_x y y (tri x x z) w) (tie_refl (tri (tri y y x) (tri x x z) w)))))))) (tie_meet (tie_N23_z x x z (tri z y w)) (tie_meet (tie_N12_z x x z (tri z y w)) (tie_meet (tie_N23_z (tri x x z) z y w) (tie_refl (tri (tri x x z) (tri z z y) w)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz in
/-- `[X Z w] ~ [Z Y w]`: `mq_F1` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one
application -/
theorem mq_F2 (w : Word) :
    R (tri (tri x x z) (tri z z y) w)
      (tri (tri z z y) (tri y y x) w) :=
  mq_F1 (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z tie_N23_y tie_F_xzzz tie_F_zyyy w

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- `[w Y X] ~ [w X Z]`: M's first back clause at the merged frame -/
theorem mq_B1 (w : Word) :
    R (tri w (tri y y x) (tri x x z))
      (tri w (tri x x z) (tri z z y)) :=
  tie_pbB_x (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_N12_x w x z (tri z z y))) (tie_refl x) (tie_refl x)) (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_N23_z (tri w x x) z z y)) (tie_refl x) (tie_refl x)) (tie_N12_y (tri w x x) (tri z z z) x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri w x x)) (tie_N12_z z z y x) (tie_refl x)) (tie_cong (tie_refl (tri w x x)) (tie_N23_z z z y x) (tie_refl x))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri w x x)) (tie_back tie_refl tie_meet (tie_F_xzzz x)) (tie_refl x)) (tie_N12_x w x (tri x z (tri z z x)) x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_refl w) (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z x))) (tie_refl x)) (tie_cong (tie_refl w) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z x))) (tie_refl x))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl w) (tie_back tie_refl tie_meet (tie_N23_x y x (tri x z z) x)) (tie_refl x)) (tie_cong (tie_refl w) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl x)) (tie_refl x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_refl w) (tie_back tie_refl tie_meet (tie_N12_x y y (tri x x z) x)) (tie_refl x)) (tie_cong (tie_refl w) (tie_back tie_refl tie_meet
    (tie_N12_x (tri y y x) x z x)) (tie_refl x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z w (tri (tri y y x) x x) x x)) (tie_cong (tie_N23_x w (tri y y x) x z) (tie_refl x) (tie_refl x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbB_z in
/-- `[w X Z] ~ [w Z Y]`: `mq_B1` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one
application -/
theorem mq_B2 (w : Word) :
    R (tri w (tri x x z) (tri z z y))
      (tri w (tri z z y) (tri y y x)) :=
  mq_B1 (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_y tie_F_xzzz tie_F_zyyy tie_pbB_z w

/-! ## The nesting of M at the three merged letters -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x in
/-- M's first nesting at the merged letter `X`: the nesting at its three letters -/
theorem mq_N12_X (a b d e : Word) :
    R (tri (tri a b (tri x x z)) d e)
      (tri a (tri b (tri x x z) d) e) :=
  tie_meet (tie_meet (tie_N12_z a (tri b x x) d e) (tie_cong (tie_N23_x a b x z) (tie_refl d) (tie_refl e))) (tie_cong (tie_refl a) (tie_N12_x b x z d) (tie_refl e))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x in
/-- M's second nesting at the merged letter `X`: the nesting at its three letters, in three steps, the second nesting at
`x` inside and at the root, and the first nesting at `z` read back inside. -/
theorem mq_N23_X (a b d e : Word) :
    R (tri a (tri b (tri x x z) d) e)
      (tri a b (tri (tri x x z) d e)) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_refl a) (tie_N23_x b x z d) (tie_refl e)) (tie_N23_x a b (tri x z d) e))
    (tie_cong (tie_refl a) (tie_refl b) (tie_back tie_refl tie_meet (tie_N12_z x x d e)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y in
/-- M's first nesting at the merged letter `Y`: `mq_N12_X` read at the relabelling `cyc_xyz` (`x` read as `y`, `y`
as `z`, `z` as `x`), one application -/
theorem mq_N12_Y (a b d e : Word) :
    R (tri (tri a b (tri y y x)) d e)
      (tri a (tri b (tri y y x) d) e) :=
  mq_N12_X (x := y) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y a b d e

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_y in
/-- M's second nesting at the merged letter `Y`: `mq_N23_X` read at the relabelling `cyc_xyz` (`x` read as `y`, `y`
as `z`, `z` as `x`), one application -/
theorem mq_N23_Y (a b d e : Word) :
    R (tri a (tri b (tri y y x) d) e)
      (tri a b (tri (tri y y x) d e)) :=
  mq_N23_X (x := y) (z := x) tie_refl tie_meet tie_cong tie_N12_x tie_N23_y a b d e

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z in
/-- M's first nesting at the merged letter `Z`: `mq_N12_X` read at the relabelling `cyc_xzy` (`x` read as `z`, `y`
as `x`, `z` as `y`), one application -/
theorem mq_N12_Z (a b d e : Word) :
    R (tri (tri a b (tri z z y)) d e)
      (tri a (tri b (tri z z y) d) e) :=
  mq_N12_X (x := z) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z a b d e

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_z in
/-- M's second nesting at the merged letter `Z`: `mq_N23_X` read at the relabelling `cyc_xzy` (`x` read as `z`, `y`
as `x`, `z` as `y`), one application -/
theorem mq_N23_Z (a b d e : Word) :
    R (tri a (tri b (tri z z y) d) e)
      (tri a b (tri (tri z z y) d e)) :=
  mq_N23_X (x := z) (z := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_z a b d e

/-! ## The nesting of M at the image of its centre [x y z], by the nesting at letters -/

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z in
/-- the nesting `[[a b C] d e] ~ [a [b C d] e]` at `C = [X Y Z]`, the image of the centre `[x y z]`: nine steps of
the nesting at letters -/
theorem mq_N12_XYZ (a b d e : Word) :
    R (tri (tri a b (tri (tri x x z) (tri y y x) (tri z z y))) d e)
      (tri a (tri b (tri (tri x x z) (tri y y x) (tri z z y)) d) e) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_push tie_refl tie_cong (tie_N12_z x x (tri y y x) (tri z z y))) (tie_refl d) (tie_refl e)) (tie_cong (tie_back tie_refl tie_meet (tie_N23_x a b (tri x z (tri y y x)) (tri z z y))) (tie_refl d) (tie_refl e))) (tie_trans tie_refl tie_meet (tie_cong (tie_cong (tie_refl a) (tie_back tie_refl tie_meet (tie_N23_x b x z (tri y y x))) (tie_refl (tri z z y))) (tie_refl d) (tie_refl e)) (tie_cong (tie_back tie_refl tie_meet (tie_N23_z a (tri b (tri x x z) (tri y y x)) z y)) (tie_refl d) (tie_refl e))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y a (tri (tri b (tri x x z) (tri y y x)) z z) d e) (tie_cong (tie_refl a) (tie_N12_z (tri b (tri x x z) (tri y y x)) z y d) (tie_refl e)))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl a) (tie_cong (tie_back tie_refl tie_meet (tie_N23_y b (tri x x z) y x)) (tie_refl (tri z z y)) (tie_refl d)) (tie_refl e))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl a) (tie_N12_x b (tri (tri x x z) y y) (tri z z y) d) (tie_refl e))
    (tie_cong (tie_refl a) (tie_cong (tie_refl b) (tie_N12_y (tri x x z) y x (tri z z y)) (tie_refl d)) (tie_refl e)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z in
/-- the nesting `[a [b C d] e] ~ [a b [C d e]]` at `C = [X Y Z]`, the image of the centre `[x y z]`: eleven steps of
the nesting at letters -/
theorem mq_N23_XYZ (a b d e : Word) :
    R (tri a (tri b (tri (tri x x z) (tri y y x) (tri z z y)) d) e)
      (tri a b (tri (tri (tri x x z) (tri y y x) (tri z z y)) d e)) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_refl a) (tie_cong (tie_refl b) (tie_back tie_refl tie_meet (tie_N12_y (tri x x z) y x (tri z z y))) (tie_refl d)) (tie_refl e)) (tie_cong (tie_refl a) (tie_N23_x b (tri (tri x x z) y y) (tri z z y) d) (tie_refl e))) (tie_trans tie_refl tie_meet (tie_cong (tie_refl a) (tie_N23_y b (tri x x z) y (tri x (tri z z y) d)) (tie_refl e)) (tie_trans tie_refl tie_meet (tie_cong (tie_refl a) (tie_N23_x b x z (tri y y (tri x (tri z z y) d))) (tie_refl e)) (tie_N23_x a b (tri x z (tri y y (tri x (tri z z y) d))) e))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_z x x (tri y y (tri x (tri z z y) d)) e))) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_y (tri x x z) y (tri x (tri z z y) d) e))) (tie_push tie_refl tie_cong (tie_cong (tie_refl (tri (tri x x z) y y)) (tie_back tie_refl tie_meet (tie_N12_z x z y d)) (tie_refl e)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_y (tri (tri x x z) y y) (tri x z z) d e)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_cong (tie_N23_z (tri (tri x x z) y y) x z y) (tie_refl d) (tie_refl e)))
    (tie_push tie_refl tie_cong (tie_cong (tie_N12_y (tri x x z) y x (tri z z y)) (tie_refl d) (tie_refl e))))))

/-! ## the kernel's pull-back at the merged frame: derived rules, each a chain from its one premise -/

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_z in
/-- `xxzxxz` before the tail `W` as a comb of letters, by the nesting alone: a step of `mq_pbF_X` -/
theorem mq_pbF_X_1 (W : Word) :
    R (tri (tri x x z) (tri x x z) W)
      (tri x x (tri z x (tri x z W))) :=
  tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri x x z) W)
    (tie_push tie_refl tie_cong (tie_N23_x z x z W))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz in
/-- `zzzxxz` ~ `yyzzzz` before the tail `W`, by cube clauses and nestings: a step of `mq_pbF_X` -/
theorem mq_pbF_X_2 (W : Word) :
    R (tri z z (tri z x (tri x z W)))
      (tri y y (tri z z (tri z z W))) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri x z W))) (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z z W)))) (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x z) W))) (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yzzz z)) (tie_refl W))) (tie_N23_z y y (tri z z z) W))
    (tie_push tie_refl tie_cong (tie_N23_z z z z W))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y in
/-- `yyxyyx` before the tail `W` as a comb of letters, by the nesting alone: `mq_pbF_X_1` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem mq_pbF_Y_1 (W : Word) :
    R (tri (tri y y x) (tri y y x) W)
      (tri y y (tri x y (tri y x W))) :=
  mq_pbF_X_1 (x := y) (z := x) tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x W

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- `xxxyyx` ~ `zzxxxx` before the tail `W`, by cube clauses and nestings: `mq_pbF_X_2` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem mq_pbF_Y_2 (W : Word) :
    R (tri x x (tri x y (tri y x W)))
      (tri z z (tri x x (tri x x W))) :=
  mq_pbF_X_2 (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N23_y tie_N23_x tie_F_zxxx W

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z in
/-- `zzyzzy` before the tail `W` as a comb of letters, by the nesting alone: `mq_pbF_X_1` read at the relabelling
`cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem mq_pbF_Z_1 (W : Word) :
    R (tri (tri z z y) (tri z z y) W)
      (tri z z (tri y z (tri z y W))) :=
  mq_pbF_X_1 (x := z) (z := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_z tie_N23_y W

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- `yyyzzy` ~ `xxyyyy` before the tail `W`, by cube clauses and nestings: `mq_pbF_X_2` read at the relabelling
`cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem mq_pbF_Z_2 (W : Word) :
    R (tri y y (tri y z (tri z y W)))
      (tri x x (tri y y (tri y y W))) :=
  mq_pbF_X_2 (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N23_z tie_N23_y tie_F_xyyy W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_F_xzzz tie_pbB_z in
/-- `xxzxxzzz` ~ `zzzyyzyy` after the head `W`, by cube clauses behind and nestings: a step of `mq_pbB_X` -/
theorem mq_pbB_X_1 (W : Word) :
    R (tri (tri W (tri x x z) (tri x x z)) z z)
      (tri (tri (tri (tri W z z) z y) y z) y y) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x W (tri x x z) x z)) (tie_refl z) (tie_refl z)) (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_x W x z x)) (tie_refl x) (tie_refl z)) (tie_refl z) (tie_refl z))) (tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z (tri (tri W x x) z x))) (tie_cong (tie_N12_x (tri W x x) z z z) (tie_refl z) (tie_refl y))) (tie_N12_z (tri W x x) (tri z x z) z y)) (tie_cong (tie_refl (tri W x x)) (tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z z) (tie_refl y))) (tie_back tie_refl tie_meet (tie_N12_z (tri W x x) (tri z z z) y y))) (tie_cong (tie_back tie_refl tie_meet (tie_N12_z (tri W x x) z z z)) (tie_refl y) (tie_refl y))) (tie_cong (tie_cong (tie_N12_x W x z z) (tie_refl z) (tie_refl z)) (tie_refl y) (tie_refl y))) (tie_cong (tie_N12_z W (tri x x z) z z) (tie_refl y) (tie_refl y))) (tie_cong (tie_cong (tie_refl W) (tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z x) (tie_refl z)) (tie_refl y) (tie_refl y))) (tie_cong
    (tie_back tie_refl tie_meet (tie_N12_z W (tri x z z) y z)) (tie_refl y) (tie_refl y))) (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_z W x z z)) (tie_refl y) (tie_refl z)) (tie_refl y) (tie_refl y)))
    (tie_cong (tie_cong (tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z W) (tie_refl y) (tie_refl z)) (tie_refl y) (tie_refl y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z in
/-- `zzzyyz` ~ `xxzzzz` after the head `W`, by cube clauses behind and nestings: a step of `mq_pbB_X` -/
theorem mq_pbB_X_2 (W : Word) :
    R (tri (tri (tri W z z) z y) y z)
      (tri (tri (tri W x x) z z) z z) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z W)) (tie_refl y) (tie_refl z)) (tie_cong (tie_N12_z W x z z) (tie_refl y) (tie_refl z))) (tie_N12_z W (tri x z z) y z)) (tie_cong (tie_refl W) (tie_back tie_refl tie_meet (tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z x)) (tie_refl z))) (tie_back tie_refl tie_meet (tie_N12_z W (tri x x z) z z)))
    (tie_cong (tie_back tie_refl tie_meet (tie_N12_x W x z z)) (tie_refl z) (tie_refl z))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_F_yxxx tie_pbB_x in
/-- `yyxyyxxx` ~ `yyxxxxzz` after the head `W`, by cube clauses behind and nestings: a step of `mq_pbB_Y` -/
theorem mq_pbB_Y_1 (W : Word) :
    R (tri (tri W (tri y y x) (tri y y x)) x x)
      (tri (tri (tri (tri W y y) x x) x x) z z) :=
  tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y W (tri y y x) y x)) (tie_refl x) (tie_refl x)) (tie_cong (tie_cong (tie_back tie_refl tie_meet (tie_N12_y W y x y)) (tie_refl y) (tie_refl x)) (tie_refl x) (tie_refl x))) (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x (tri (tri W y y) x y))) (tie_cong (tie_N12_y (tri W y y) x x x) (tie_refl x) (tie_refl z))) (tie_N12_x (tri W y y) (tri x y x) x z)) (tie_cong (tie_refl (tri W y y)) (tie_B_yxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_F_yxxx tie_pbB_x x) (tie_refl z))) (tie_back tie_refl tie_meet (tie_N12_x (tri W y y) (tri x x x) z z)))
    (tie_cong (tie_back tie_refl tie_meet (tie_N12_x (tri W y y) x x x)) (tie_refl z) (tie_refl z))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_z tie_F_zyyy tie_pbB_y in
/-- `zzyzzyyy` ~ `yyyxxyxx` after the head `W`, by cube clauses in front, nestings and the pull-back behind once:
`mq_pbB_X_1` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem mq_pbB_Z_1 (W : Word) :
    R (tri (tri W (tri z z y) (tri z z y)) y y)
      (tri (tri (tri (tri W y y) y x) x y) x x) :=
  mq_pbB_X_1 (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_F_zyyy tie_pbB_y in
/-- `yyyxxy` ~ `zzyyyy` after the head `W`, by cube clauses in front, nestings and the pull-back behind once:
`mq_pbB_X_2` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem mq_pbB_Z_2 (W : Word) :
    R (tri (tri (tri W y y) y x) x y)
      (tri (tri (tri W z z) y y) y y) :=
  mq_pbB_X_2 (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y W

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z in
/-- the pull-back along a doubled `X` in front -/
theorem mq_pbF_X {u v : Word}
    (h1 : R (tri (tri x x z) (tri x x z) u) (tri (tri x x z) (tri x x z) v)) :
    R u
      v :=
  tie_pbF_z (tie_pbF_z (tie_pbF_y (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (mq_pbF_X_2 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz u)) (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (mq_pbF_X_1 tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_z u)) (tie_trans tie_refl tie_meet (h1) (mq_pbF_X_1 tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_z v))))) (mq_pbF_X_2 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_F_yzzz v)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_F_xzzz tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the pull-back along a doubled `X` behind -/
theorem mq_pbB_X {u v : Word}
    (h1 : R (tri u (tri x x z) (tri x x z)) (tri v (tri x x z) (tri x x z))) :
    R u
      v :=
  tie_pbB_x (tie_pbB_z (tie_pbB_z (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (mq_pbB_X_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z u)) (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (mq_pbB_X_1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_F_xzzz tie_pbB_z u)) (tie_trans tie_refl tie_meet (tie_cong (h1) (tie_refl z) (tie_refl z)) (mq_pbB_X_1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_F_xzzz tie_pbB_z v)))) (mq_pbB_X_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z v)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbF_y tie_pbF_z in
/-- the pull-back along a doubled `Y` in front: `mq_pbF_X` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem mq_pbF_Y {u v : Word}
    (h1 : R (tri (tri y y x) (tri y y x) u) (tri (tri y y x) (tri y y x) v)) :
    R u
      v :=
  mq_pbF_X (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_F_zxxx tie_pbF_y tie_pbF_z tie_pbF_x (h1)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_F_yxxx tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the pull-back along a doubled `Y` behind -/
theorem mq_pbB_Y {u v : Word}
    (h1 : R (tri u (tri y y x) (tri y y x)) (tri v (tri y y x) (tri y y x))) :
    R u
      v :=
  tie_pbB_y (tie_pbB_x (tie_pbB_x (tie_pbB_z (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (mq_pbB_Y_1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_F_yxxx tie_pbB_x u)) (tie_trans tie_refl tie_meet (tie_cong (h1) (tie_refl x) (tie_refl x)) (mq_pbB_Y_1 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_y tie_F_yxxx tie_pbB_x v))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbF_z in
/-- the pull-back along a doubled `Z` in front: `mq_pbF_X` read at the relabelling
`cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application -/
theorem mq_pbF_Z {u v : Word}
    (h1 : R (tri (tri z z y) (tri z z y) u) (tri (tri z z y) (tri z z y) v)) :
    R u
      v :=
  mq_pbF_X (x := z) (y := x) (z := y) tie_refl tie_meet tie_cong tie_N12_y tie_N23_z tie_N23_y tie_F_xyyy tie_pbF_z tie_pbF_x tie_pbF_y (h1)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_z tie_F_zyyy tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the pull-back along a doubled `Z` behind: `mq_pbB_Y` read at the relabelling
`cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application -/
theorem mq_pbB_Z {u v : Word}
    (h1 : R (tri u (tri z z y) (tri z z y)) (tri v (tri z z y) (tri z z y))) :
    R u
      v :=
  mq_pbB_Y (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_z tie_F_zyyy tie_pbB_y tie_pbB_z tie_pbB_x (h1)

end

end Tristar3

#print axioms Tristar3.mq_F1
#print axioms Tristar3.mq_F2
#print axioms Tristar3.mq_B1
#print axioms Tristar3.mq_B2
#print axioms Tristar3.mq_N12_X
#print axioms Tristar3.mq_N23_X
#print axioms Tristar3.mq_N12_Y
#print axioms Tristar3.mq_N23_Y
#print axioms Tristar3.mq_N12_Z
#print axioms Tristar3.mq_N23_Z
#print axioms Tristar3.mq_N12_XYZ
#print axioms Tristar3.mq_N23_XYZ
#print axioms Tristar3.mq_pbF_X_1
#print axioms Tristar3.mq_pbF_X_2
#print axioms Tristar3.mq_pbF_Y_1
#print axioms Tristar3.mq_pbF_Y_2
#print axioms Tristar3.mq_pbF_Z_1
#print axioms Tristar3.mq_pbF_Z_2
#print axioms Tristar3.mq_pbB_X_1
#print axioms Tristar3.mq_pbB_X_2
#print axioms Tristar3.mq_pbB_Y_1
#print axioms Tristar3.mq_pbB_Z_1
#print axioms Tristar3.mq_pbB_Z_2
#print axioms Tristar3.mq_pbF_X
#print axioms Tristar3.mq_pbB_X
#print axioms Tristar3.mq_pbF_Y
#print axioms Tristar3.mq_pbB_Y
#print axioms Tristar3.mq_pbF_Z
#print axioms Tristar3.mq_pbB_Z
