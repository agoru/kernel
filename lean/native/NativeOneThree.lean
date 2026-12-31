module

prelude
public import NativeListings

/-!
# The cube law from fifteen of its rules, and from twelve

A frame is a side (in front, or read backwards) and the three letters in an order `a b c`. The triplet at a frame: the
nesting at `a`, the pull with the meet along `aa`, the cube clause `c.aaa ~ aaa.b`, each read on the frame's side.

| section | rules | what |
|---|---|---|
| `Seven` | 15 | the congruence and seven of the nine parts at a letter, each read both ways: the clause and the pull at `x` left out |
| `Row3_x`, `Row3_z` | 12 | the congruence and the triplets at three frames, one pull in front left out |
| `Nine` | 12 | the congruence, the pulls in front along `xx` and behind along `yy`, and the nesting and the clause in front at `x y z`, `y x z`, `z x y` |

A few chains, in `FromSeven`, `FromRow3_x` and `FromRow3_z`, give the rules that a listing lacks for the listing of thirteen or of
twelve of `NativeListings`; the other rules are read off that one.
-/

public section

namespace Tristar3.OneThree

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

/-! ## The chains

Reflexivity, the meet and the pulls without it are theorems of each listing below, and premises here. -/

namespace FromSeven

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
  (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
  (tie_cB_y : ∀ (w : Word), R (tri (tri w y y) y x) (tri (tri w z y) y y))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_cB_z : ∀ (w : Word), R (tri (tri w z z) z y) (tri (tri w x z) z z))
  (tie_pbF_y : ∀ {u v : Word}, R (tri y y u) (tri y y v) → R u v)

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pbF_y in
/-- `zyyy.w ~ yyyx.w`: the clause behind the word `yy`, then the pull in front along `yy` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w))
      (tri y y (tri y x w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z y y y (tri y y w))) (tie_back tie_refl tie_meet (tie_N23_y y (tri y z y) y w))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_cB_y y)) (tie_trans tie_refl tie_meet (tie_N12_y y y y x) (tie_N23_y y y y x)))) (tie_N23_y y y (tri y y x)
    w)))) (tie_N23_y y y x w))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_x tie_N23_z tie_cB_z tie_pbF_y in
/-- `xzzz.w ~ zzzy.w`: the clause behind the word `yy`, then the pull in front along `yy` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w))
      (tri z z (tri z y w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x y y z (tri z z w))) (tie_back tie_refl tie_meet (tie_N23_z y (tri y x z) z w))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_cB_z y)) (tie_trans tie_refl tie_meet (tie_N12_z y z z y) (tie_N23_z y z z y)))) (tie_N23_z y y (tri z z y)
    w)))) (tie_N23_z z z y w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y
  tie_F_yzzz tie_pbF_y in
/-- `yxxx.w ~ xxxz.w` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w))
      (tri x x (tri x z w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_y (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y (tri y x
    (tri x x w)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y (tri y y y) x (tri x x w)))
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_cB_y y) (tie_N12_y y z y y))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y (tri y (tri z y y) y) x
    w)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y (tri z y y) x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_cB_y z)) (tie_back tie_refl tie_meet (tie_N12_y y (tri z z y) y
    x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y (tri z z y) y) x w))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_N23_z y z y y))
    (tie_back tie_refl tie_meet (tie_N12_z y y (tri z y y) y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_y (tri y y z) (tri z y y) x w) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_cB_y z)) (tie_N23_y (tri y y z) (tri z z y) y w))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_z y y (tri z z y) (tri y y w)) (Nesting.at2 tie_refl tie_cong (tie_F_yzzz y))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z y z (tri z x y) (tri y y w))) (tie_N23_x (tri y z z) z y (tri y y
    w)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y z z
    (tri x y (tri y y w))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_F_xyyy w)) (tie_back
    tie_refl tie_meet (tie_N23_y y (tri z z z) y (tri y z w))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_N12_z z z y y)) (tie_back tie_refl tie_meet (tie_N23_y y (tri z (tri
    z z y) y) z w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_y z (tri z z y) y z) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_cB_y z))) (tie_back tie_refl tie_meet (tie_N12_y z (tri z y y) x z))))) (tie_back tie_refl tie_meet
    (tie_N12_x y (tri z (tri z y y) y) z w))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y z z y y)) (tie_back tie_refl tie_meet (tie_cB_y z)))) (tie_back tie_refl
    tie_meet (tie_N12_y y (tri z y y) x x)))) (tie_trans tie_refl tie_meet (tie_N12_x (tri y (tri z y y) y) x z w)
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y z y y))
    (tie_back tie_refl tie_meet (tie_cB_y y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x
    (tri y y y) y (tri x x z) w) (tie_N23_x (tri y y y) y (tri x x z) w)) (tie_trans tie_refl tie_meet (tie_N12_y y y
    y (tri x (tri x x z) w)) (tie_N23_y y y y (tri x (tri x x z) w))))))))) (tie_N23_x x x z w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y
  tie_cB_z tie_pbF_y in
/-- `zxxx.w ~ xxxy.w` -/
theorem tie_F_zxxx (w : Word) :
    R (tri z x (tri x x w))
      (tri x x (tri x y w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_y (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_z y y x (tri x x w)))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y z x) (tri x x w))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy x)) (tie_back tie_refl tie_meet (tie_N23_y x y y x))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x y y x)) (tie_trans tie_refl tie_meet (tie_cB_y x)
    (tie_N12_y x z y y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y (tri x (tri z y y)
    y) x w)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y x (tri z y y) x x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_cB_y z)) (tie_back tie_refl tie_meet (tie_N12_y x (tri z z
    y) y x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y
    (tri x (tri z z y) y) x w)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_N23_z x z y y)) (tie_back tie_refl tie_meet (tie_N12_z y x (tri z y
    y) y)))) (tie_N12_y (tri y x z) (tri z y y) x w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_cB_y z)) (tie_trans tie_refl tie_meet (tie_N23_y (tri y x z) (tri z z y) y w) (tie_back tie_refl tie_meet
    (tie_N12_z (tri y x z) z y (tri y y w))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri (tri y x z) z z) y y w)) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cB_z y))
    (tie_N12_z y z z y))) (tie_N12_y y (tri z z z) (tri y y y) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z y (tri y y y)) (tie_back
    tie_refl tie_meet (tie_N23_y z (tri z z y) y y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_cB_y z))) (tie_back tie_refl tie_meet (tie_N12_y z (tri z y y) x y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y (tri z (tri z y y) y) y w)) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y z z y y)) (tie_back tie_refl tie_meet (tie_cB_y z)))) (tie_back tie_refl
    tie_meet (tie_N12_y y (tri z y y) x x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x
    (tri y (tri z y y) y) x y w) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y y z y y)) (tie_back tie_refl tie_meet (tie_cB_y y)))) (tie_N12_x
    (tri y y y) y (tri x x y) w))) (tie_trans tie_refl tie_meet (tie_N23_x (tri y y y) y (tri x x y) w) (tie_trans
    tie_refl tie_meet (tie_N12_y y y y (tri x (tri x x y) w)) (tie_N23_y y y y (tri x (tri x x y) w)))))))))
    (tie_N23_x x x y w))

end
end FromSeven

namespace FromRow3_x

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
  (tie_cB_y : ∀ (w : Word), R (tri (tri w y y) y x) (tri (tri w z y) y y))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pbF_x in
/-- `zyyy.w ~ yyyx.w`: the clause behind the word `xx`, then the pull in front along `xx` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w))
      (tri y y (tri y x w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z x x y (tri y y w))) (tie_back tie_refl tie_meet (tie_N23_y x (tri x z y) y w))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_cB_y x)) (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x)))) (tie_N23_y x x (tri y y x)
    w)))) (tie_N23_y y y x w))

end
end FromRow3_x

namespace FromRow3_z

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
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_cB_y : ∀ (w : Word), R (tri (tri w y y) y x) (tri (tri w z y) y y))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pbF_z : ∀ {u v : Word}, R (tri z z u) (tri z z v) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pbF_z in
/-- `zyyy.w ~ yyyx.w`: the clause behind the word `zz`, then the pull in front along `zz` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w))
      (tri y y (tri y x w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z z z y (tri y y w))) (tie_back tie_refl tie_meet (tie_N23_y z (tri z z y) y w))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_cB_y z)) (tie_trans tie_refl tie_meet (tie_N12_y z y y x) (tie_N23_y z y y x)))) (tie_N23_y z z (tri y y x)
    w)))) (tie_N23_y y y x w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y
  tie_F_yzzz tie_pbB_y in
/-- `z.xxxxxx ~ zzzzzzz` -/
theorem zx6_z7 :
    R (tri z (tri x x x) (tri x x x))
      (tri (tri z z z) z (tri z z z)) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x x (tri x x x))) (tie_back tie_refl tie_meet
    (tie_N23_x (tri z x x) x x x)))) (tie_trans tie_refl tie_meet (tie_N12_x (tri z x x) (tri x x x) y y) (tie_N23_x
    (tri z x x) (tri x x x) y y))) (tie_trans tie_refl tie_meet (tie_N23_x (tri z x x) x x (tri x y y)) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx y))) (tie_pbB_y
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x
    (tri z x (tri x x y))) (tie_back tie_refl tie_meet (tie_N23_z z (tri x x x) x (tri x x y)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z z (tri x x x) x (tri x x y))) (tie_back tie_refl tie_meet
    (tie_N23_x (tri z (tri x x x) z) x x y))))) (tie_N12_y (tri z (tri x x x) z) (tri x x x) y y)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x x y y) (tie_trans tie_refl
    tie_meet (tie_N23_x x x y y) (tie_back tie_refl tie_meet (tie_F_zxxx y))))) (tie_N23_x (tri z (tri x x x) z) z
    (tri x x y) y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_x x x y y) (tie_back tie_refl tie_meet (tie_F_zxxx y)))) (tie_back tie_refl
    tie_meet (tie_N23_z (tri z (tri x x x) z) z x (tri x x y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z (tri z (tri x x x) z) z x (tri x x y))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_z (tri z (tri x x x) z) z y y))
    (tie_trans tie_refl tie_meet (tie_N12_y (tri z (tri x x x) z) (tri z z y) y y) (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N12_x z x x z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_z (tri z x x) x (tri (tri z z y) y y) y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_cB_y z)) (tie_N12_y z y y x))) (tie_back tie_refl tie_meet (tie_N23_z x z (tri y y y) x)))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y z z y y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z z y y))
    (tie_back tie_refl tie_meet (tie_cB_y z))))) (tie_back tie_refl tie_meet (tie_N12_y x (tri z y y) x x))))))
    (tie_trans tie_refl tie_meet (tie_N23_x (tri z x x) (tri x (tri z y y) y) x y) (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x z y y)) (tie_back tie_refl tie_meet
    (tie_cB_y x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y (tri z x x) (tri x y y) x (tri x x y))) (Nesting.at1 tie_refl tie_cong
    (tie_N12_x z x (tri x y y) y))) (tie_trans tie_refl tie_meet (tie_N12_y z (tri x x (tri x y y)) x (tri x x y))
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_back tie_refl tie_meet
    (tie_N23_x z x x y)))) (tie_N12_y z (tri x x x) y x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_x x x y y) (tie_trans tie_refl tie_meet (tie_N23_x x x y y) (tie_back
    tie_refl tie_meet (tie_F_zxxx y))))) (tie_N23_x z z (tri x x y) x)))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z (tri x (tri x x y) x) (tri x x y))) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x y x) (tie_back tie_refl tie_meet (tie_F_zxxx x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri z z z) z (tri x x x) (tri x x y)))
    (tie_N23_x (tri (tri z z z) z x) x x (tri x x y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x (tri z z z) z x (tri x x (tri x x y))) (tie_trans tie_refl tie_meet
    (tie_N12_z z z (tri z x x) (tri x x (tri x x y))) (tie_back tie_refl tie_meet (tie_N23_x z (tri z z (tri z x x)) x
    (tri x x y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_back tie_refl tie_meet (tie_N23_z y z z x)))) (tie_N12_x
    y (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_z z z x x) (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_back tie_refl tie_meet (tie_F_yzzz
    x))))) (tie_N23_z y y (tri z z x) x)))) (tie_back tie_refl tie_meet (tie_N12_y z y (tri z (tri z z x) x) (tri x x
    y)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z x x)
    (tie_back tie_refl tie_meet (tie_F_yzzz x)))) (tie_back tie_refl tie_meet (tie_N12_z (tri z y y) y (tri z z x)
    (tri x x y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z
    (tri (tri z y y) y z) z x (tri x x y)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_zxxx y)
    (tie_back tie_refl tie_meet (tie_N23_x x x y y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x (tri (tri z y y) y z) z (tri x x y) y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_F_zxxx y) (tie_back tie_refl tie_meet (tie_N23_x x x y y)))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_z (tri z y y) y (tri x (tri x x y) y) y) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z (tri x x y) y))
    (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x y x (tri x y y) y)) (tie_N23_y (tri y x x) x y y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x (tri z y y) (tri y x x) (tri y y y) y)) (tie_back tie_refl tie_meet (tie_N12_y (tri (tri z y
    y) (tri y x x) x) y y y)))))))))) (tie_N12_x (tri z y y) (tri y x x) x (tri x x y)))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x (tri z y y) (tri y x x) x (tri x x
    y)) (tie_back tie_refl tie_meet (tie_N12_x (tri z y y) y x (tri x x (tri x x y))))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_cB_y z) (tie_N12_y z z y y))) (tie_trans tie_refl
    tie_meet (tie_N12_y z (tri z y y) x (tri x x (tri x x y))) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_cB_y z) (tie_N12_y z z y y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x z (tri z (tri z y y) y) x (tri x x y))) (tie_back tie_refl tie_meet (tie_N23_x z (tri
    (tri z (tri z y y) y) x x) x y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_y z (tri z y y) x x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_cB_y z) (tie_trans tie_refl tie_meet (tie_N12_y z z y y) (tie_N23_y z z y y))))
    (tie_N23_z z z (tri y y y) x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y z y y x)) (tie_trans tie_refl tie_meet (tie_cB_y z) (tie_N12_y z z
    y y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z (tri z y y) y)) (tie_back tie_refl
    tie_meet (tie_N12_z z z (tri z y y) y)))))) (tie_trans tie_refl tie_meet (tie_N12_y (tri z z z) (tri z y y) x x)
    (Nesting.at2 tie_refl tie_cong (tie_cB_y z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y
    (tri z z z) (tri z z y) y x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z (tri z z y) y) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z z y)) (tie_back tie_refl tie_meet (tie_N12_z z z z
    y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z (tri z z z) y y)) (Nesting.at1
    tie_refl tie_cong (tie_N23_z z z z z))))) (tie_cB_y (tri z z (tri z z z))))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y z (tri (tri z z (tri z z z)) z y) y y)) (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z (tri z z (tri z z z)) y y)) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z (tri z z z) z))
    (tie_N23_z (tri z z z) z z z)))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y
  tie_F_yzzz tie_pbF_z tie_pbB_y in
/-- `xxxxxx.w ~ zzzzzz.w`: `zz` in front, `zx6_z7` read inside the word, then the pull in front along `zz` -/
theorem x6_z6 (w : Word) :
    R (tri (tri x x x) x (tri x x w))
      (tri (tri z z z) z (tri z z w)) :=
  (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x x x x
    (tri x x w))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x x) (tri x x w)))
    (tie_back tie_refl tie_meet (tie_N23_x z (tri z x (tri x x x)) x w)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x x x))) (tie_N12_x z (tri x x x) x x))
    (tie_trans tie_refl tie_meet (tie_N23_x z (tri x x x) x x) (zx6_z7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pbB_y)))) (tie_N23_z z (tri z z z) (tri
    z z z) w)) (tie_trans tie_refl tie_meet (tie_N23_z z z z (tri z (tri z z z) w)) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z (tri z z z) w)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z (tri z z z) w)) (tie_N23_z (tri z z z) z z w))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y
  tie_F_yzzz tie_pbF_z tie_pbB_y in
/-- the pull in front along `xx`: `xx.u ~ xx.v` behind `xxxx`, `x6_z6` at `u` and at `v`, then the pull in front along
`zz` three times -/
theorem tie_pbF_x {u v : Word} (h1 : R (tri x x u) (tri x x v)) :
    R u v :=
  (tie_pbF_z (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z z (tri z z u))) (tie_back
    tie_refl tie_meet (tie_N12_z z z z (tri z z u)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (x6_z6
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y
    tie_F_yzzz tie_pbF_z tie_pbB_y u)) (Nesting.at3 tie_refl tie_cong h1))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (x6_z6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_cB_y tie_F_yzzz tie_pbF_z tie_pbB_y v) (tie_back tie_refl tie_meet (tie_N23_z (tri z z z) z z v)))
    (tie_trans tie_refl tie_meet (tie_N12_z z z (tri z z z) v) (tie_N23_z z z (tri z z z) v))))) (tie_N23_z z z z
    v))))

end
end FromRow3_z

/-! ## Seven

Assumed: the congruence and seven of the nine parts at a letter, each read both ways (in front, and read backwards
behind): the nesting at the three letters (`tie_N12_*`, `tie_N23_*`), the clause at `y` and at `z` (in front,
`tie_F_xyyy` and `tie_F_yzzz`; read backwards behind every word, `tie_cB_y`, `tie_cB_z`), and the pull-back with the
meet at `y` and at `z`, in front and behind. The clause and the pull-back at `x` are left out. Derived, as the law
writes them, the law's twelve rules that are not assumed: reflexivity, the meet, the four other clauses in front, each
by a chain with the pull along `yy` (`FromSeven`), and the six pull-backs, those at `x` from the listing of thirteen at the
letters `z y x`. So they carry the twenty-one.
-/

namespace Seven

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
  (tie_cB_y : ∀ (w : Word), R (tri (tri w y y) y x) (tri (tri w z y) y y))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_cB_z : ∀ (w : Word), R (tri (tri w z z) z y) (tri (tri w x z) z z))
  (tie_pmF_y : ∀ {s u v : Word}, R s (tri y y u) → R s (tri y y v) → R u v)
  (tie_pmB_y : ∀ {s u v : Word}, R s (tri u y y) → R s (tri v y y) → R u v)
  (tie_pmF_z : ∀ {s u v : Word}, R s (tri z z u) → R s (tri z z v) → R u v)
  (tie_pmB_z : ∀ {s u v : Word}, R s (tri u z z) → R s (tri v z z) → R u v)

include tie_N23_y tie_pmF_y in
/-- reflexivity: the nesting `[y [y y y] w] ~ [y y [y y w]]` at `y` read twice at the pull-back with the meet along `yy` gives `[y y w] ~ [y y w]`, and that read twice gives `w ~ w` -/
theorem tie_refl (w : Word) :
    R w w :=
  (tie_pmF_y (tie_pmF_y (tie_N23_y y y y w) (tie_N23_y y y y w)) (tie_pmF_y (tie_N23_y y y y w) (tie_N23_y y y y w)))

include tie_cong tie_N23_y tie_pmF_y in
/-- the meet: both ties put behind `yy` by the congruence, then the pull-back with the meet along `yy` -/
theorem tie_meet {s a c : Word} (h1 : R s a) (h2 : R s c) :
    R a c :=
  (tie_pmF_y (tie_cong (tie_refl (R := R) tie_N23_y tie_pmF_y y) (tie_refl (R := R) tie_N23_y tie_pmF_y y) h1) (tie_cong (tie_refl (R := R) tie_N23_y tie_pmF_y y) (tie_refl (R := R) tie_N23_y tie_pmF_y y) h2))

include tie_N23_y tie_pmF_y in
/-- the pull-back in front along `yy`: the pull-back with the meet at the word `[y y u]` itself -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (tie_pmF_y (tie_refl (R := R) tie_N23_y tie_pmF_y (tri y y u)) h1)

include tie_N23_y tie_pmF_y tie_pmF_z in
/-- the pull-back in front along `zz`: the pull-back with the meet at the word `[z z u]` itself -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (tie_pmF_z (tie_refl (R := R) tie_N23_y tie_pmF_y (tri z z u)) h1)

include tie_N23_y tie_pmF_y tie_pmB_y in
/-- the pull-back behind along `yy`: the pull-back with the meet behind at `[u y y]` itself -/
theorem tie_pbB_y {u v : Word} (h1 : R (tri u y y) (tri v y y)) :
    R u v :=
  (tie_pmB_y (tie_refl (R := R) tie_N23_y tie_pmF_y (tri u y y)) h1)

include tie_N23_y tie_pmF_y tie_pmB_z in
/-- the pull-back behind along `zz`: the pull-back with the meet behind at `[u z z]` itself -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (tie_pmB_z (tie_refl (R := R) tie_N23_y tie_pmF_y (tri u z z)) h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz tie_pmF_y
  in
/-- `yxxx.w ~ xxxz.w` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (FromSeven.tie_F_yxxx (R := R) (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y
    tie_pmF_y) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_F_yzzz
    (tie_pbF_y (R := R) tie_N23_y tie_pmF_y) w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y in
/-- `zxxx.w ~ xxxy.w` -/
theorem tie_F_zxxx (w : Word) :
    R (tri z x (tri x x w)) (tri x x (tri x y w)) :=
  (FromSeven.tie_F_zxxx (R := R) (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y
    tie_pmF_y) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z
    (tie_pbF_y (R := R) tie_N23_y tie_pmF_y) w)

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_y in
/-- `zyyy.w ~ yyyx.w`: the clause behind the word `yy`, then the pull in front along `yy` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  (FromSeven.tie_F_zyyy (R := R) (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y
    tie_pmF_y) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y (tie_pbF_y (R := R) tie_N23_y tie_pmF_y) w)

include tie_cong tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_z tie_pmF_y in
/-- `xzzz.w ~ zzzy.w`: the clause behind the word `yy`, then the pull in front along `yy` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  (FromSeven.tie_F_xzzz (R := R) (tie_refl (R := R) tie_N23_y tie_pmF_y) (tie_meet (R := R) tie_cong tie_N23_y
    tie_pmF_y) tie_cong tie_N12_z tie_N23_x tie_N23_z tie_cB_z (tie_pbF_y (R := R) tie_N23_y tie_pmF_y) w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y
  tie_pmB_y tie_pmF_z in
/-- the pull in front along `xx`: a listing of thirteen, at the letters `z y x` -/
theorem tie_pbF_x {u v : Word} (h1 : R (tri x x u) (tri x x v)) :
    R u v :=
  (Listings.FromThirteen.tie_pbF_z (x := z) (y := y) (z := x) (R := R) (tie_refl (R := R) tie_N23_y tie_pmF_y)
    (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y
    tie_N23_x (tie_F_xzzz (R := R) tie_cong tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_z tie_pmF_y) (tie_F_zyyy (R
    := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_y) (tie_F_zxxx (R := R) tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y) (tie_pbF_z (R := R) tie_N23_y
    tie_pmF_y tie_pmF_z) (tie_pbB_y (R := R) tie_N23_y tie_pmF_y tie_pmB_y) h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y
  tie_pmB_y tie_pmF_z in
/-- the pull behind along `xx`: a listing of thirteen, at the letters `z y x` -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (Listings.FromThirteen.tie_pbB_z (x := z) (y := y) (z := x) (R := R) (tie_refl (R := R) tie_N23_y tie_pmF_y)
    (tie_meet (R := R) tie_cong tie_N23_y tie_pmF_y) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y
    tie_N23_x (tie_F_xzzz (R := R) tie_cong tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_cB_z tie_pmF_y) (tie_F_zyyy (R
    := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_y) (tie_F_zxxx (R := R) tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_cB_y tie_cB_z tie_pmF_y) (tie_pbF_z (R := R) tie_N23_y
    tie_pmF_y tie_pmF_z) (tie_pbB_y (R := R) tie_N23_y tie_pmF_y tie_pmB_y) h1)

end

end Seven

/-! ## Row3_x

Assumed: the congruence and the triplet at three frames in a row, each instance written out, with the nesting at a
letter as the law's two lines: frame 0 (in front, `x y z`), the nesting at `x`, the clause `z.xxx.w ~ xxx.y.w`; frame
1 (behind, `y z x`), the nesting at `y`, the pull-back with the meet behind along `yy`, the clause `w.yyy.x ~
w.z.yyy`; frame 2 (in front, `z x y`), the nesting at `z`, the clause `y.zzz.w ~ zzz.x.w`; and of the two pull-backs
with the meet in front, the one along `xx` alone. Twelve. The one along `zz` is left out. Derived, as the law writes
them, the law's twelve rules that are not assumed, the pull-back along it among them: the twelve carry the twenty-one.
-/

namespace Row3_x

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_cB_y : ∀ (w : Word), R (tri (tri w y y) y x) (tri (tri w z y) y y))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pmF_x : ∀ {s u v : Word}, R s (tri x x u) → R s (tri x x v) → R u v)
  (tie_pmB_y : ∀ {s u v : Word}, R s (tri u y y) → R s (tri v y y) → R u v)

include tie_N23_x tie_pmF_x in
/-- reflexivity: the nesting `[x [x x x] w] ~ [x x [x x w]]` at `x` read twice at the pull-back with the meet along `xx` gives `[x x w] ~ [x x w]`, and that read twice gives `w ~ w` -/
theorem tie_refl (w : Word) :
    R w w :=
  (tie_pmF_x (tie_pmF_x (tie_N23_x x x x w) (tie_N23_x x x x w)) (tie_pmF_x (tie_N23_x x x x w) (tie_N23_x x x x w)))

include tie_cong tie_N23_x tie_pmF_x in
/-- the meet: both ties put behind `xx` by the congruence, then the pull-back with the meet along `xx` -/
theorem tie_meet {s a c : Word} (h1 : R s a) (h2 : R s c) :
    R a c :=
  (tie_pmF_x (tie_cong (tie_refl (R := R) tie_N23_x tie_pmF_x x) (tie_refl (R := R) tie_N23_x tie_pmF_x x) h1) (tie_cong (tie_refl (R := R) tie_N23_x tie_pmF_x x) (tie_refl (R := R) tie_N23_x tie_pmF_x x) h2))

include tie_N23_x tie_pmF_x in
/-- the pull-back in front along `xx`: the pull-back with the meet at the word `[x x u]` itself -/
theorem tie_pbF_x {u v : Word} (h1 : R (tri x x u) (tri x x v)) :
    R u v :=
  (tie_pmF_x (tie_refl (R := R) tie_N23_x tie_pmF_x (tri x x u)) h1)

include tie_N23_x tie_pmF_x tie_pmB_y in
/-- the pull-back behind along `yy`: the pull-back with the meet behind at `[u y y]` itself -/
theorem tie_pbB_y {u v : Word} (h1 : R (tri u y y) (tri v y y)) :
    R u v :=
  (tie_pmB_y (tie_refl (R := R) tie_N23_x tie_pmF_x (tri u y y)) h1)

include tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y tie_pmF_x in
/-- `zyyy.w ~ yyyx.w`: the clause behind the word `xx`, then the pull in front along `xx` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  (FromRow3_x.tie_F_zyyy (R := R) (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x
    tie_pmF_x) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y (tie_pbF_x (R := R) tie_N23_x tie_pmF_x) w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x
  tie_pmB_y in
/-- `yxxx.w ~ xxxz.w`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (Listings.Twelve.tie_F_yxxx (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y
    tie_pmF_x) tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x
  tie_pmB_y in
/-- `xyyy.w ~ yyyz.w`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` -/
theorem tie_F_xyyy (w : Word) :
    R (tri x y (tri y y w)) (tri y y (tri y z w)) :=
  (Listings.Twelve.tie_F_xyyy (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y
    tie_pmF_x) tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x
  tie_pmB_y in
/-- `xzzz.w ~ zzzy.w`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  (Listings.Twelve.tie_F_xzzz (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y
    tie_pmF_x) tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x
  tie_pmB_y in
/-- the pull in front along `yy`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (Listings.Twelve.tie_pbF_y (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y
    tie_pmF_x) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x
  tie_pmB_y in
/-- the pull in front along `zz`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (Listings.Twelve.tie_pbF_z (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y
    tie_pmF_x) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x
  tie_pmB_y in
/-- the pull behind along `xx`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (Listings.Twelve.tie_pbB_x (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y
    tie_pmF_x) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmF_x
  tie_pmB_y in
/-- the pull behind along `zz`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (Listings.Twelve.tie_pbB_z (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_cB_y
    tie_pmF_x) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

end

end Row3_x

/-! ## Row3_z

Assumed: the congruence and the triplet at three frames in a row, each instance written out, with the nesting at a
letter as the law's two lines: frame 0 (in front, `x y z`), the nesting at `x`, the clause `z.xxx.w ~ xxx.y.w`; frame
1 (behind, `y z x`), the nesting at `y`, the pull-back with the meet behind along `yy`, the clause `w.yyy.x ~
w.z.yyy`; frame 2 (in front, `z x y`), the nesting at `z`, the clause `y.zzz.w ~ zzz.x.w`; and of the two pull-backs
with the meet in front, the one along `zz` alone. Twelve. The one along `xx` is left out. Derived, as the law writes
them, the law's twelve rules that are not assumed, the pull-back along it among them: the twelve carry the twenty-one.
-/

namespace Row3_z

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_cB_y : ∀ (w : Word), R (tri (tri w y y) y x) (tri (tri w z y) y y))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pmB_y : ∀ {s u v : Word}, R s (tri u y y) → R s (tri v y y) → R u v)
  (tie_pmF_z : ∀ {s u v : Word}, R s (tri z z u) → R s (tri z z v) → R u v)

include tie_N23_z tie_pmF_z in
/-- reflexivity: the nesting `[z [z z z] w] ~ [z z [z z w]]` at `z` read twice at the pull-back with the meet along `zz` gives `[z z w] ~ [z z w]`, and that read twice gives `w ~ w` -/
theorem tie_refl (w : Word) :
    R w w :=
  (tie_pmF_z (tie_pmF_z (tie_N23_z z z z w) (tie_N23_z z z z w)) (tie_pmF_z (tie_N23_z z z z w) (tie_N23_z z z z w)))

include tie_cong tie_N23_z tie_pmF_z in
/-- the meet: both ties put behind `zz` by the congruence, then the pull-back with the meet along `zz` -/
theorem tie_meet {s a c : Word} (h1 : R s a) (h2 : R s c) :
    R a c :=
  (tie_pmF_z (tie_cong (tie_refl (R := R) tie_N23_z tie_pmF_z z) (tie_refl (R := R) tie_N23_z tie_pmF_z z) h1) (tie_cong (tie_refl (R := R) tie_N23_z tie_pmF_z z) (tie_refl (R := R) tie_N23_z tie_pmF_z z) h2))

include tie_N23_z tie_pmF_z in
/-- the pull-back in front along `zz`: the pull-back with the meet at the word `[z z u]` itself -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (tie_pmF_z (tie_refl (R := R) tie_N23_z tie_pmF_z (tri z z u)) h1)

include tie_N23_z tie_pmB_y tie_pmF_z in
/-- the pull-back behind along `yy`: the pull-back with the meet behind at `[u y y]` itself -/
theorem tie_pbB_y {u v : Word} (h1 : R (tri u y y) (tri v y y)) :
    R u v :=
  (tie_pmB_y (tie_refl (R := R) tie_N23_z tie_pmF_z (tri u y y)) h1)

include tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z in
/-- `zyyy.w ~ yyyx.w`: the clause behind the word `zz`, then the pull in front along `zz` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  (FromRow3_z.tie_F_zyyy (R := R) (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z
    tie_pmF_z) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y (tie_pbF_z (R := R) tie_N23_z tie_pmF_z) w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y
  tie_pmF_z in
/-- the pull in front along `xx`: `xx.u ~ xx.v` behind `xxxx`, `x6_z6` at `u` and at `v`, then the pull in front along
`zz` three times -/
theorem tie_pbF_x {u v : Word} (h1 : R (tri x x u) (tri x x v)) :
    R u v :=
  (FromRow3_z.tie_pbF_x (R := R) (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet (R := R) tie_cong tie_N23_z
    tie_pmF_z) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz
    (tie_pbF_z (R := R) tie_N23_z tie_pmF_z) (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z) h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y
  tie_pmF_z in
/-- `yxxx.w ~ xxxz.w`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` and the pull in front along `xx` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (Listings.FromTwelve.tie_F_yxxx (x := x) (y := y) (z := z) (R := R) (tie_refl (R := R) tie_N23_z tie_pmF_z)
    (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z) tie_F_yzzz
    (tie_pbF_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y
    tie_F_yzzz tie_pmB_y tie_pmF_z) (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z) w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y
  tie_pmF_z in
/-- `xyyy.w ~ yyyz.w`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` and the pull in front along `xx` -/
theorem tie_F_xyyy (w : Word) :
    R (tri x y (tri y y w)) (tri y y (tri y z w)) :=
  (Listings.FromTwelve.tie_F_xyyy (x := x) (y := y) (z := z) (R := R) (tie_refl (R := R) tie_N23_z tie_pmF_z)
    (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z) tie_F_yzzz
    (tie_pbF_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y
    tie_F_yzzz tie_pmB_y tie_pmF_z) (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z) w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y
  tie_pmF_z in
/-- `xzzz.w ~ zzzy.w`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` and the pull in front along `xx` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  (Listings.FromTwelve.tie_F_xzzz (x := x) (y := y) (z := z) (R := R) (tie_refl (R := R) tie_N23_z tie_pmF_z)
    (tie_meet (R := R) tie_cong tie_N23_z tie_pmF_z) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z) tie_F_yzzz
    (tie_pbF_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y
    tie_F_yzzz tie_pmB_y tie_pmF_z) (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z) w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y
  tie_pmF_z in
/-- the pull in front along `yy`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` and the pull in front along
`xx` -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (Listings.FromTwelve.tie_pbF_y (x := x) (y := y) (z := z) (R := R) (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet
    (R := R) tie_cong tie_N23_z tie_pmF_z) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z) tie_F_yzzz (tie_pbF_x
    (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz
    tie_pmB_y tie_pmF_z) (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z) h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y
  tie_pmF_z in
/-- the pull behind along `xx`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` and the pull in front along
`xx` -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (Listings.FromTwelve.tie_pbB_x (x := x) (y := y) (z := z) (R := R) (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet
    (R := R) tie_cong tie_N23_z tie_pmF_z) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z) tie_F_yzzz (tie_pbF_x
    (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz
    tie_pmB_y tie_pmF_z) (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z) h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz tie_pmB_y
  tie_pmF_z in
/-- the pull behind along `zz`: the listing of twelve, with the clause `zyyy.w ~ yyyx.w` and the pull in front along
`xx` -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (Listings.FromTwelve.tie_pbB_z (x := x) (y := y) (z := z) (R := R) (tie_refl (R := R) tie_N23_z tie_pmF_z) (tie_meet
    (R := R) tie_cong tie_N23_z tie_pmF_z) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx (tie_F_zyyy (R := R) tie_cong tie_N12_y tie_N23_y tie_N23_z tie_cB_y tie_pmF_z) tie_F_yzzz (tie_pbF_x
    (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_cB_y tie_F_yzzz
    tie_pmB_y tie_pmF_z) (tie_pbB_y (R := R) tie_N23_z tie_pmB_y tie_pmF_z) h1)

end

end Row3_z

/-! ## Nine

Assumed: the congruence and the pull-back with the meet in front along `xx` and behind along `yy`; and the triplet at
three frames, the nesting at the frame's letter (the law's two lines) and the cube clause `c.aaa.w ~ aaa.b.w` at the
frame `a b c`, in front of every word, at `x y z` (`z.xxx ~ xxx.y`), `y x z` (`z.yyy ~ yyy.x`) and `z x y` (`y.zzz ~
zzz.x`). Twelve, every one written in front. Derived: the clause behind of `Row3_x`'s frame 1, `w.yyy.x ~ w.z.yyy`
(`cB_y`: a doubled `y` behind both sides, the nesting at the letters, the front clause at `y`, the pull-back behind
along `yy`), then, through `Row3_x`, as the law writes them, the law's eleven rules that are not assumed: the twelve
carry the twenty-one. The clause read backwards is the clause with the frame's two other letters exchanged, so the
second frame, `y z x` read backwards in `Row3_x`, is written here in front as `y x z`.
-/

namespace Nine

section
variable {x y z : Word} {R : Word → Word → Prop}
  (tie_cong : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (tri u c v) (tri u' c' v'))
  (tie_N12_x : ∀ (a b d e : Word), R (tri (tri a b x) d e) (tri a (tri b x d) e))
  (tie_N12_y : ∀ (a b d e : Word), R (tri (tri a b y) d e) (tri a (tri b y d) e))
  (tie_N12_z : ∀ (a b d e : Word), R (tri (tri a b z) d e) (tri a (tri b z d) e))
  (tie_N23_x : ∀ (a b d e : Word), R (tri a (tri b x d) e) (tri a b (tri x d e)))
  (tie_N23_y : ∀ (a b d e : Word), R (tri a (tri b y d) e) (tri a b (tri y d e)))
  (tie_N23_z : ∀ (a b d e : Word), R (tri a (tri b z d) e) (tri a b (tri z d e)))
  (tie_F_zxxx : ∀ (w : Word), R (tri z x (tri x x w)) (tri x x (tri x y w)))
  (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pmF_x : ∀ {s u v : Word}, R s (tri x x u) → R s (tri x x v) → R u v)
  (tie_pmB_y : ∀ {s u v : Word}, R s (tri u y y) → R s (tri v y y) → R u v)

include tie_N23_x tie_pmF_x in
/-- reflexivity, as in `Row3_x` -/
theorem tie_refl (w : Word) :
    R w w :=
  (Row3_x.tie_refl (R := R) tie_N23_x tie_pmF_x w)

include tie_cong tie_N23_x tie_pmF_x in
/-- the meet, as in `Row3_x` -/
theorem tie_meet {s a c : Word} (h1 : R s a) (h2 : R s c) :
    R a c :=
  (Row3_x.tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x h1 h2)

include tie_N23_x tie_pmF_x tie_pmB_y in
/-- the pull-back behind along `yy`, as in `Row3_x` -/
theorem tie_pbB_y {u v : Word} (h1 : R (tri u y y) (tri v y y)) :
    R u v :=
  (Row3_x.tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y in
/-- the clause of `Row3_x`'s frame 1, behind every word, `w.yyy.x ~ w.z.yyy`: `yy` put behind both sides of `w.z.yyy ~ w.yyy.x`, the nestings at `y` and `x`, the front clause at `y` in the middle, then the pull-back behind along `yy` -/
theorem cB_y (w : Word) :
    R (tri (tri w y y) y x) (tri (tri w z y) y y) :=
  (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_y (tri w z y) y y y) (tie_N12_y w z (tri y y y) y)) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_cong ((tie_refl (R := R) tie_N23_x tie_pmF_x) w) (tie_F_zyyy y) ((tie_refl (R := R) tie_N23_x tie_pmF_x) y)) (tie_back (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_trans (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x tie_pmF_x) (tie_N12_x (tri w y y) y y y) (tie_N12_y w y (tri y x y) y)))))))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (Row3_x.tie_F_yxxx (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_F_xyyy (w : Word) :
    R (tri x y (tri y y w)) (tri y y (tri y z w)) :=
  (Row3_x.tie_F_xyyy (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  (Row3_x.tie_F_xzzz (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_N23_x tie_pmF_x in
/-- `Row3_x`'s theorem -/
theorem tie_pbF_x {u v : Word} (h1 : R (tri x x u) (tri x x v)) :
    R u v :=
  (Row3_x.tie_pbF_x (R := R) tie_N23_x tie_pmF_x h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (Row3_x.tie_pbF_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (Row3_x.tie_pbF_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (Row3_x.tie_pbB_x (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `Row3_x`'s theorem, its clause behind at `y` given by `cB_y` -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (Row3_x.tie_pbB_z (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx (cB_y (R := R) tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zyyy tie_pmF_x tie_pmB_y) tie_F_yzzz tie_pmF_x tie_pmB_y h1)

end

end Nine

/-! ## `Step6`: six steps from three frames in a row

A frame is a side and three words `(a; b, c)`; `R` holds the triplet at it when it holds the nesting at `a` (the law's
two lines) and the clause in front of every word, `c.aaa ~ aaa.b` in front and `b.aaa ~ aaa.c` behind. One step takes
`(a; b, c)` on one side to `(b; c, a)` on the other; from `(x; y, z)` in front its frames are 0 to 5, and 6 is 0.
Block `k` has the congruence, a pull-back with the meet in front and one behind, and the triplet at the frames `k`,
`k+1`, `k+2`; block 0 is `Nine`'s twelve. Derived: block `k` gives the clause of frame `k+3` (`next_k`), whose
nestings are those of frame `k`, and the pull-backs of block `k+1` that it does not hold (`centreF_k`, `centreB_k`).
So three frames in a row give the fourth, with the congruence and the two pull-backs of the next block, and six steps
return to block 0. Each theorem is one of `Nine`'s at the letters renamed. The variables name each block's rules among
the law's nestings and clauses and the pull-backs with the meet at every letter; a theorem includes its block's.
-/

namespace Step6

section
variable {x y z : Word} {R : Word → Word → Prop}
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
  (tie_pmF_x : ∀ {s u v : Word}, R s (tri x x u) → R s (tri x x v) → R u v)
  (tie_pmF_y : ∀ {s u v : Word}, R s (tri y y u) → R s (tri y y v) → R u v)
  (tie_pmF_z : ∀ {s u v : Word}, R s (tri z z u) → R s (tri z z v) → R u v)
  (tie_pmB_x : ∀ {s u v : Word}, R s (tri u x x) → R s (tri v x x) → R u v)
  (tie_pmB_y : ∀ {s u v : Word}, R s (tri u y y) → R s (tri v y y) → R u v)
  (tie_pmB_z : ∀ {s u v : Word}, R s (tri u z z) → R s (tri v z z) → R u v)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- frames 0, 1, 2: the clause of frame 3, `y.xxx ~ xxx.z`, `Nine`'s own -/
theorem next_0 (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  (Nine.tie_F_yxxx (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- frames 0, 1, 2: the pull-back with the meet behind along `zz` of block 1's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_0 {s u v : Word} (h1 : R s (tri u z z)) (h2 : R s (tri v z z)) :
    R u v :=
  (Nine.tie_pbB_z (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y (Nine.tie_meet (x := x) (R := R) tie_cong tie_N23_x tie_pmF_x h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_z in
/-- frames 1, 2, 3: the clause of frame 4, `x.yyy ~ yyy.z`, `Nine`'s at the naming `x` as `x`, `y` as `z`, `z` as `y` -/
theorem next_1 (w : Word) :
    R (tri x y (tri y y w)) (tri y y (tri y z w)) :=
  (Nine.tie_F_xzzz (x := x) (y := z) (z := y) (R := R) tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_zyyy tie_pmF_x tie_pmB_z w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_z in
/-- frames 1, 2, 3: the pull-back with the meet in front along `zz` of block 2's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreF_1 {s u v : Word} (h1 : R s (tri z z u)) (h2 : R s (tri z z v)) :
    R u v :=
  (Nine.tie_pbF_y (x := x) (y := z) (z := y) (R := R) tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_zyyy tie_pmF_x tie_pmB_z (Nine.tie_meet (x := x) (R := R) tie_cong tie_N23_x tie_pmF_x h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_z in
/-- frames 1, 2, 3: the pull-back with the meet behind along `xx` of block 2's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_1 {s u v : Word} (h1 : R s (tri u x x)) (h2 : R s (tri v x x)) :
    R u v :=
  (Nine.tie_pbB_x (x := x) (y := z) (z := y) (R := R) tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_zyyy tie_pmF_x tie_pmB_z (Nine.tie_meet (x := x) (R := R) tie_cong tie_N23_x tie_pmF_x h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pmF_z tie_pmB_x in
/-- frames 2, 3, 4: the clause of frame 5, `x.zzz ~ zzz.y`, `Nine`'s at the naming `x` as `z`, `y` as `x`, `z` as `y` -/
theorem next_2 (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  (Nine.tie_F_yxxx (x := z) (y := x) (z := y) (R := R) tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_yzzz tie_F_yxxx tie_F_xyyy tie_pmF_z tie_pmB_x w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pmF_z tie_pmB_x in
/-- frames 2, 3, 4: the pull-back with the meet behind along `yy` of block 3's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_2 {s u v : Word} (h1 : R s (tri u y y)) (h2 : R s (tri v y y)) :
    R u v :=
  (Nine.tie_pbB_z (x := z) (y := x) (z := y) (R := R) tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x tie_N23_y tie_F_yzzz tie_F_yxxx tie_F_xyyy tie_pmF_z tie_pmB_x (Nine.tie_meet (x := z) (R := R) tie_cong tie_N23_z tie_pmF_z h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pmF_z tie_pmB_y in
/-- frames 3, 4, 5: the clause of frame 0, `z.xxx ~ xxx.y`, `Nine`'s at the naming `x` as `z`, `y` as `y`, `z` as `x` -/
theorem next_3 (w : Word) :
    R (tri z x (tri x x w)) (tri x x (tri x y w)) :=
  (Nine.tie_F_xzzz (x := z) (y := y) (z := x) (R := R) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_yxxx tie_pmF_z tie_pmB_y w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pmF_z tie_pmB_y in
/-- frames 3, 4, 5: the pull-back with the meet in front along `yy` of block 4's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreF_3 {s u v : Word} (h1 : R s (tri y y u)) (h2 : R s (tri y y v)) :
    R u v :=
  (Nine.tie_pbF_y (x := z) (y := y) (z := x) (R := R) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_yxxx tie_pmF_z tie_pmB_y (Nine.tie_meet (x := z) (R := R) tie_cong tie_N23_z tie_pmF_z h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pmF_z tie_pmB_y in
/-- frames 3, 4, 5: the pull-back with the meet behind along `zz` of block 4's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_3 {s u v : Word} (h1 : R s (tri u z z)) (h2 : R s (tri v z z)) :
    R u v :=
  (Nine.tie_pbB_x (x := z) (y := y) (z := x) (R := R) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_yxxx tie_pmF_z tie_pmB_y (Nine.tie_meet (x := z) (R := R) tie_cong tie_N23_z tie_pmF_z h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pmF_y tie_pmB_z in
/-- frames 4, 5, 0: the clause of frame 1, `z.yyy ~ yyy.x`, `Nine`'s at the naming `x` as `y`, `y` as `z`, `z` as `x` -/
theorem next_4 (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  (Nine.tie_F_yxxx (x := y) (y := z) (z := x) (R := R) tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_xyyy tie_F_xzzz tie_F_zxxx tie_pmF_y tie_pmB_z w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pmF_y tie_pmB_z in
/-- frames 4, 5, 0: the pull-back with the meet behind along `xx` of block 5's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_4 {s u v : Word} (h1 : R s (tri u x x)) (h2 : R s (tri v x x)) :
    R u v :=
  (Nine.tie_pbB_z (x := y) (y := z) (z := x) (R := R) tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z tie_N23_x tie_F_xyyy tie_F_xzzz tie_F_zxxx tie_pmF_y tie_pmB_z (Nine.tie_meet (x := y) (R := R) tie_cong tie_N23_y tie_pmF_y h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pmF_y tie_pmB_x in
/-- frames 5, 0, 1: the clause of frame 2, `y.zzz ~ zzz.x`, `Nine`'s at the naming `x` as `y`, `y` as `x`, `z` as `z` -/
theorem next_5 (w : Word) :
    R (tri y z (tri z z w)) (tri z z (tri z x w)) :=
  (Nine.tie_F_xzzz (x := y) (y := x) (z := z) (R := R) tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_xzzz tie_pmF_y tie_pmB_x w)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pmF_y tie_pmB_x in
/-- frames 5, 0, 1: the pull-back with the meet in front along `xx` of block 0's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreF_5 {s u v : Word} (h1 : R s (tri x x u)) (h2 : R s (tri x x v)) :
    R u v :=
  (Nine.tie_pbF_y (x := y) (y := x) (z := z) (R := R) tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_xzzz tie_pmF_y tie_pmB_x (Nine.tie_meet (x := y) (R := R) tie_cong tie_N23_y tie_pmF_y h1 h2))

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pmF_y tie_pmB_x in
/-- frames 5, 0, 1: the pull-back with the meet behind along `yy` of block 0's centre, `Nine`'s pull-back and meet at the same naming -/
theorem centreB_5 {s u v : Word} (h1 : R s (tri u y y)) (h2 : R s (tri v y y)) :
    R u v :=
  (Nine.tie_pbB_x (x := y) (y := x) (z := z) (R := R) tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_xzzz tie_pmF_y tie_pmB_x (Nine.tie_meet (x := y) (R := R) tie_cong tie_N23_y tie_pmF_y h1 h2))

end

end Step6

/-! ## Instances

Assumed: the law's twenty-one. Derived: each instance of the triplet at three frames in a row that is no rule of the
law. The pull-back with the meet in front and behind at each letter (`pmF_c`, `pmB_c`), and the cube clause of each
frame read backwards, behind every word (`cB_a`); the nestings and the clauses in front at the frames are the law's
own rules; the nesting read backwards (`n12r_c`), the nesting at the frames read backwards, by the symmetry.
-/

namespace Instances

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

include tie_meet tie_pbF_x in
/-- the pull-back with the meet in front along `xx` -/
theorem pmF_x {s u v : Word} (h1 : R s (tri x x u)) (h2 : R s (tri x x v)) :
    R u v :=
  (tie_pbF_x (tie_meet h1 h2))

include tie_meet tie_pbB_x in
/-- the pull-back with the meet behind along `xx` -/
theorem pmB_x {s u v : Word} (h1 : R s (tri u x x)) (h2 : R s (tri v x x)) :
    R u v :=
  (tie_pbB_x (tie_meet h1 h2))

include tie_meet tie_pbF_y in
/-- the pull-back with the meet in front along `yy` -/
theorem pmF_y {s u v : Word} (h1 : R s (tri y y u)) (h2 : R s (tri y y v)) :
    R u v :=
  (tie_pbF_y (tie_meet h1 h2))

include tie_meet tie_pbB_y in
/-- the pull-back with the meet behind along `yy` -/
theorem pmB_y {s u v : Word} (h1 : R s (tri u y y)) (h2 : R s (tri v y y)) :
    R u v :=
  (tie_pbB_y (tie_meet h1 h2))

include tie_meet tie_pbF_z in
/-- the pull-back with the meet in front along `zz` -/
theorem pmF_z {s u v : Word} (h1 : R s (tri z z u)) (h2 : R s (tri z z v)) :
    R u v :=
  (tie_pbF_z (tie_meet h1 h2))

include tie_meet tie_pbB_z in
/-- the pull-back with the meet behind along `zz` -/
theorem pmB_z {s u v : Word} (h1 : R s (tri u z z)) (h2 : R s (tri v z z)) :
    R u v :=
  (tie_pbB_z (tie_meet h1 h2))

include tie_refl tie_meet tie_N12_x in
/-- the nesting at `x` read backwards, as the map's frames read backwards write it -/
theorem n12r_x (a b d e : Word) :
    R (tri a (tri b x d) e) (tri (tri a b x) d e) :=
  (tie_back tie_refl tie_meet (tie_N12_x a b d e))

include tie_refl tie_meet tie_N12_y in
/-- the nesting at `y` read backwards, as the map's frames read backwards write it -/
theorem n12r_y (a b d e : Word) :
    R (tri a (tri b y d) e) (tri (tri a b y) d e) :=
  (tie_back tie_refl tie_meet (tie_N12_y a b d e))

include tie_refl tie_meet tie_N12_z in
/-- the nesting at `z` read backwards, as the map's frames read backwards write it -/
theorem n12r_z (a b d e : Word) :
    R (tri a (tri b z d) e) (tri (tri a b z) d e) :=
  (tie_back tie_refl tie_meet (tie_N12_z a b d e))

include tie_refl tie_meet tie_F_yxxx in
/-- `xxxz.y ~ yxxx.y` -/
theorem k_cB_x :
    R (tri x x (tri x z y))
      (tri y x (tri x x y)) :=
  (tie_back tie_refl tie_meet (tie_F_yxxx y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_y in
/-- the clause at the turn's frame at `x` read backwards, behind every word: `xxxz.y ~ yxxx.y` in front of `y`, then the pull-back behind along `yy` -/
theorem cB_x (w : Word) :
    R (tri (tri w x x) x z) (tri (tri w y x) x x) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_x w x x z)
    (tie_N23_x w x x z)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x w x x z)
    (tie_N23_x w x x z))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri w x x) x y y)
    (tie_N23_z (tri w x x) x y y))
    (tie_trans tie_refl tie_meet (tie_N12_x w x x (tri z y y))
    (tie_N23_x w x x (tri z y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x w x (tri x z y) y)
    (tie_cong (tie_refl w) (tie_refl x) (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl w) (k_cB_x (R := R) tie_refl tie_meet tie_F_yxxx) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x w y (tri x x y) y)
    (tie_cong (tie_refl w) (tie_refl y) (tie_N23_x x x y y)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_x w y x x)
    (tie_N23_x w y x x)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x w y x x)
    (tie_N23_x w y x x))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri w y x) x y y)
    (tie_N23_x (tri w y x) x y y))
    (tie_trans tie_refl tie_meet (tie_N12_x w y x (tri x y y))
    (tie_N23_x w y x (tri x y y))))))))))

include tie_refl tie_meet tie_F_zyyy in
/-- `yyyx.y ~ zyyy.y` -/
theorem k_cB_y :
    R (tri y y (tri y x y))
      (tri z y (tri y y y)) :=
  (tie_back tie_refl tie_meet (tie_F_zyyy y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_y in
/-- the clause at the turn's frame at `y` read backwards, behind every word: `yyyx.y ~ zyyy.y` in front of `y`, then the pull-back behind along `yy` -/
theorem cB_y (w : Word) :
    R (tri (tri w y y) y x) (tri (tri w z y) y y) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_y w y y x)
    (tie_N23_y w y y x)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y w y y x)
    (tie_N23_y w y y x))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri w y y) y y y)
    (tie_N23_x (tri w y y) y y y))
    (tie_trans tie_refl tie_meet (tie_N12_y w y y (tri x y y))
    (tie_N23_y w y y (tri x y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y w y (tri y x y) y)
    (tie_cong (tie_refl w) (tie_refl y) (tie_N23_x y y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl w) (k_cB_y (R := R) tie_refl tie_meet tie_F_zyyy) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y w z (tri y y y) y)
    (tie_cong (tie_refl w) (tie_refl z) (tie_N23_y y y y y)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_y w z y y)
    (tie_N23_y w z y y)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y w z y y)
    (tie_N23_y w z y y))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri w z y) y y y)
    (tie_N23_y (tri w z y) y y y))
    (tie_trans tie_refl tie_meet (tie_N12_y w z y (tri y y y))
    (tie_N23_y w z y (tri y y y))))))))))

include tie_refl tie_meet tie_F_xzzz in
/-- `zzzy.y ~ xzzz.y` -/
theorem k_cB_z :
    R (tri z z (tri z y y))
      (tri x z (tri z z y)) :=
  (tie_back tie_refl tie_meet (tie_F_xzzz y))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_y in
/-- the clause at the turn's frame at `z` read backwards, behind every word: `zzzy.y ~ xzzz.y` in front of `y`, then the pull-back behind along `yy` -/
theorem cB_z (w : Word) :
    R (tri (tri w z z) z y) (tri (tri w x z) z z) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_z w z z y)
    (tie_N23_z w z z y)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z w z z y)
    (tie_N23_z w z z y))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y (tri w z z) z y y)
    (tie_N23_y (tri w z z) z y y))
    (tie_trans tie_refl tie_meet (tie_N12_z w z z (tri y y y))
    (tie_N23_z w z z (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z w z (tri z y y) y)
    (tie_cong (tie_refl w) (tie_refl z) (tie_N23_y z z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl w) (k_cB_z (R := R) tie_refl tie_meet tie_F_xzzz) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z w x (tri z z y) y)
    (tie_cong (tie_refl w) (tie_refl x) (tie_N23_z z z y y)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_trans tie_refl tie_meet (tie_N12_z w x z z)
    (tie_N23_z w x z z)) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z w x z z)
    (tie_N23_z w x z z))) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri w x z) z y y)
    (tie_N23_z (tri w x z) z y y))
    (tie_trans tie_refl tie_meet (tie_N12_z w x z (tri z y y))
    (tie_N23_z w x z (tri z y y))))))))))

end

end Instances

end Tristar3.OneThree

