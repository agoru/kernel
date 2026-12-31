module

prelude
public import NativeListings

/-!
# The cube law from thirteen of its rules

`E13` takes thirteen of the twenty-one rules of the cube law, each written as the law writes it, and derives the other
eight, at the same frame and the same relation.

| part | rules taken | rules derived here |
|---|---|---|
| the nesting | `tie_N12_x`, `tie_N12_y`, `tie_N12_z`, `tie_N23_x`, `tie_N23_y`, `tie_N23_z` | |
| the clauses | `tie_F_zxxx`, `tie_F_xyyy`, `tie_F_xzzz` | `tie_F_yxxx`, `tie_F_zyyy`, `tie_F_yzzz` |
| the pull in front | `tie_pbF_x` | `tie_pbF_y`, `tie_pbF_z` |
| the pull behind | `tie_pbB_y` | `tie_pbB_x`, `tie_pbB_z` |
| the relation | `tie_meet`, `tie_cong` | `tie_refl` |
-/

public section

namespace Tristar3.Floor

variable {Word : Type} {tri : Word → Word → Word → Word}

/-! ## The relation's own steps

The symmetry and the transitivity of a relation that holds reflexivity and the meet. -/

section
variable {R : Word → Word → Prop}
  (tie_refl : ∀ (w : Word), R w w)
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)

include tie_refl tie_meet in
/-- the meet at reflexivity -/
theorem tie_back {a b : Word} (h : R a b) : R b a := tie_meet h (tie_refl a)

include tie_refl tie_meet in
/-- the meet at the symmetry -/
theorem tie_trans {a b c : Word} (h : R a b) (k : R b c) : R a c :=
  tie_meet (tie_back tie_refl tie_meet h) k

end

/-! ## E13

Assumed: thirteen rules of the law, each as the law writes it: the meet and the congruence; the nesting at the three
letters, both halves; the cube clauses `z.xxx.w ~ xxx.y.w`, `x.yyy.w ~ yyy.z.w` and `x.zzz.w ~ zzz.y.w` in front of
every word. The pull-back in front along `xx`, and behind along `yy`. Derived, as the law writes them, the eight
others: reflexivity, the clauses `y.xxx`, `z.yyy`, `y.zzz`, and the pull-backs in front along `yy`, `zz` and behind
along `xx`, `zz`.
-/

namespace E13

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
  (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)

include tie_meet tie_N23_x tie_pbF_x in
/-- reflexivity: the nesting `[x [x x x] w] ~ [x x [x x w]]` met with itself, then the pull-back in front along `xx` twice -/
theorem tie_refl (w : Word) :
    R w w :=
  (tie_pbF_x (tie_pbF_x (tie_meet (tie_N23_x x x x w) (tie_N23_x x x x w))))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbB_y in
/-- `yxxx.w ~ xxxz.w` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (Listings.Thirteen.tie_F_yxxx (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y w)

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbB_y in
/-- `zyyy.w ~ yyyx.w` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  (Listings.Thirteen.tie_F_zyyy (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y w)

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbB_y in
/-- `yzzz.w ~ zzzx.w` -/
theorem tie_F_yzzz (w : Word) :
    R (tri y z (tri z z w)) (tri z z (tri z x w)) :=
  (Listings.Thirteen.tie_F_yzzz (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y w)

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbB_y in
/-- the pull in front along `yy` -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (Listings.Thirteen.tie_pbF_y (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y h1)

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbB_y in
/-- the pull in front along `zz` -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (Listings.Thirteen.tie_pbF_z (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y h1)

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbB_y in
/-- the pull behind along `xx` -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (Listings.Thirteen.tie_pbB_x (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y h1)

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
  tie_pbF_x tie_pbB_y in
/-- the pull behind along `zz` -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (Listings.Thirteen.tie_pbB_z (R := R) tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y h1)

end

end E13

end Tristar3.Floor

