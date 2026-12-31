module

prelude
public import NativeNesting

/-!
# Two listings of the cube law

The cube law has twenty-one rules at three letters (`ternary/Prelude3`): the Euclidean rule, reflexivity and
compatibility, the nestings at the letters, the six cube clauses in front of every word, and the cancellations in front
and behind along each doubled letter. Two shorter listings give the same law, each rule read at one relation `R` and at
three words `x`, `y`, `z`.

* `Thirteen`: the Euclidean rule, compatibility, the six nestings, the clauses `z.xxx ~ xxx.y`, `x.yyy ~ yyy.z` and
  `x.zzz ~ zzz.y`, the cancellation in front along `xx` and the one behind along `yy`. The other eight rules are its theorems.
* `Twelve`: the base (compatibility, the cancellation in front along `xx` and the one behind along `yy`, each with the
  Euclidean rule in it) and three typings, `(x; y, z)`, `(y; x, z)`, `(z; x, y)`, each with the two nestings at its first letter
  and the clause `c.aaa ~ aaa.b` at `(a; b, c)`. The other rules of the law are its theorems; the two cancellations of the base are
  theorems of the law (`Law`).

`Typings`: let a typing be a side and three letters, and let one step turn the letters, `(a; b, c)` to `(b; c, a)`, and change
the side. Six steps return to the first typing.

| typing | letters | clause |
|---|---|---|
| 1 | `(x; y, z)` in front | `z.xxx ~ xxx.y` |
| 2 | `(y; z, x)` read backwards | `z.yyy ~ yyy.x` |
| 3 | `(z; x, y)` in front | `y.zzz ~ zzz.x` |
| 4 | `(x; y, z)` read backwards | `y.xxx ~ xxx.z` |
| 5 | `(y; z, x)` in front | `x.yyy ~ yyy.z` |
| 6 | `(z; x, y)` read backwards | `x.zzz ~ zzz.y` |

Three typings in a row, with the base that stands to them as the base of `Twelve` to its three, give the clause of the next
typing and the cancellations of the next base; each theorem is one of `Twelve` at the letters renamed.

`FromThirteen` and `FromTwelve` hold the derivations. A name such as `t_xxxxyyy_xxxyyyz` gives the two strings of a closed
congruence, `k_*` is one read at a bracketing, `sqF_*` and `sqB_*` are the congruence of two sixth powers in front of a word and
behind it. Each step of a proof is one rule at one place of a word.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

public section

namespace Tristar3
namespace Listings

variable {Word : Type} {tri : Word → Word → Word → Word}

/-! ## The derivations from the thirteen rules -/

namespace FromThirteen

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
  (tie_F_xyyy : ∀ (w : Word), R (tri x y (tri y y w)) (tri y y (tri y z w)))
  (tie_F_xzzz : ∀ (w : Word), R (tri x z (tri z z w)) (tri z z (tri z y w)))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_F_xyyy tie_pbB_y in
/-- `xxxxyyy ~ xxxyyyz` -/
theorem t_xxxxyyy_xxxyyyz  :
    R (tri x x (tri x x (tri y y y)))
      (tri x x (tri x y (tri y y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x x x (tri y y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x x (tri y y
    y))) (tie_back tie_refl tie_meet (tie_N23_y (tri x x x) x y y))))) (tie_trans tie_refl tie_meet (tie_N12_y (tri x
    x x) (tri x y y) y y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y x y y y) (tie_trans
    tie_refl tie_meet (tie_N23_y x y y y) (tie_F_xyyy y)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y (tri x x x) y (tri y z y) y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_x x
    x y y)) (tie_back tie_refl tie_meet (tie_N12_z (tri x (tri x x y) y) y y y)))))) (tie_N12_y x (tri x x y) y z))
    (tie_trans tie_refl tie_meet (tie_N23_y x (tri x x y) y z) (tie_N23_x x x y (tri y y z))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_zxxx tie_F_xzzz tie_pbB_y in
/-- `xxxyzzz ~ zxxzzzy` -/
theorem t_xxxyzzz_zxxzzzy  :
    R (tri x x (tri x y (tri z z z)))
      (tri z x (tri x z (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x y (tri z z z))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z x (tri x x y) z z)) (tie_back tie_refl tie_meet (tie_N12_z x (tri x x y) z z))))) (tie_trans
    tie_refl tie_meet (tie_N12_z (tri x (tri x x y) z) z y y) (tie_N12_z x (tri x x y) (tri z z y) y))) (tie_trans
    tie_refl tie_meet (tie_N23_z x (tri x x y) (tri z z y) y) (tie_trans tie_refl tie_meet (tie_N23_x x x y (tri z
    (tri z z y) y)) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N12_z z z y y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_zxxx (tri (tri z z z) y y))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_z z z y y)) (tie_back
    tie_refl tie_meet (tie_N23_z x x (tri z z y) y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_F_xzzz y)) (tie_N23_z x z (tri z y y) y)))) (tie_back tie_refl tie_meet (tie_N23_x z x z (tri z (tri z y y)
    y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z (tri x x z) (tri z y y) y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z (tri x x z) (tri z y y) y)) (tie_back
    tie_refl tie_meet (tie_N12_y (tri z (tri x x z) z) z y y))))))) (tie_N12_z z (tri x x z) z y)) (tie_trans tie_refl
    tie_meet (tie_N23_z z (tri x x z) z y) (tie_N23_x z x z (tri z z y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y in
/-- `xxxxxxy ~ zzzxzzz` -/
theorem t_xxxxxxy_zzzxzzz  :
    R (tri (tri x x x) x (tri x x y))
      (tri (tri z z z) x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x (tri x x x) x x y))) (tie_N12_y (tri x x x) (tri x x x) y y)) (tie_trans tie_refl tie_meet (tie_N12_x x
    x (tri (tri x x x) y y) y) (tie_N23_x x x (tri (tri x x x) y y) y))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N23_y x (tri x x x) y y) (tie_trans tie_refl tie_meet (tie_N23_x x x x (tri y y y)) (t_xxxxyyy_xxxyyyz
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_F_xyyy tie_pbB_y))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_F_xyyy z) (tie_back tie_refl tie_meet (tie_N23_y y y z z)))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri
    y y z) z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_xyyy z)) (tie_N23_y x y (tri y z z)
    z))))) (tie_back tie_refl tie_meet (tie_F_zxxx (tri y (tri y z z) z)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x z x x (tri y (tri y z z) z))) (tie_back tie_refl tie_meet (tie_N12_x z x x (tri y
    (tri y z z) z)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_N23_z y y z z)) (tie_back tie_refl tie_meet (tie_N23_y (tri z x x) x y (tri z
    z z)))) (tie_trans tie_refl tie_meet (tie_N12_x z x (tri x y y) (tri z z z)) (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_F_zxxx y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N23_x z z (tri x x y) (tri z z z)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N23_x x x y (tri z z z)) (t_xxxyzzz_zxxzzzy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z
    tie_N23_x tie_N23_z tie_F_zxxx tie_F_xzzz tie_pbB_y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_F_xzzz y)) (tie_back tie_refl tie_meet (tie_N23_z z x z (tri z y y))))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z z z (tri x z z) (tri z y y))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z z (tri z z (tri x z z)) y y)) (tie_back tie_refl tie_meet (tie_N12_z z (tri z z (tri
    x z z)) y y)))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z (tri x z z) z))
    (tie_N23_z (tri z z z) x z z)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy tie_pbB_y in
/-- `xxxyyyy ~ zxxyyyz` -/
theorem t_xxxyyyy_zxxyyyz  :
    R (tri x x (tri x y (tri y y y)))
      (tri z x (tri x y (tri y y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y x (tri x x y) y y)) (tie_back tie_refl tie_meet (tie_N12_y x (tri x x y) y y))))) (tie_trans
    tie_refl tie_meet (tie_N12_y (tri x (tri x x y) y) y y y) (tie_N12_y x (tri x x y) (tri y y y) y))) (tie_trans
    tie_refl tie_meet (tie_N23_y x (tri x x y) (tri y y y) y) (tie_trans tie_refl tie_meet (tie_N23_x x x y (tri y
    (tri y y y) y)) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N12_y y y y y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_zxxx (tri (tri y y y) y y))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_y y y y y)) (tie_back
    tie_refl tie_meet (tie_N23_y x x (tri y y y) y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_F_xyyy y)) (tie_N23_y x y (tri y z y) y)))) (tie_back tie_refl tie_meet (tie_N23_x z x y (tri y (tri y z y)
    y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z (tri x x y) (tri y z y) y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z (tri x x y) (tri y z y) y)) (tie_back
    tie_refl tie_meet (tie_N12_z (tri z (tri x x y) y) y y y))))))) (tie_N12_y z (tri x x y) y z)) (tie_trans tie_refl
    tie_meet (tie_N23_y z (tri x x y) y z) (tie_N23_x z x y (tri y y z))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xyyyyyy ~ xzzzzzz` -/
theorem t_xyyyyyy_xzzzzzz  :
    R (tri x y (tri y y (tri y y y)))
      (tri x z (tri z z (tri z z z))) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_F_zxxx (tri y y (tri y y y)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_y x x y (tri y y y)))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri y y
    y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_F_zxxx y))) (tie_N23_x z z (tri x x y) (tri y y y))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x y (tri y y y))
    (tie_trans tie_refl tie_meet (t_xxxyyyy_zxxyyyz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y
    tie_F_zxxx tie_F_xyyy tie_pbB_y) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_xyyy z)
    (tie_back tie_refl tie_meet (tie_N23_y y y z z)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y z x (tri y y z) z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_xyyy z))
    (tie_N23_y z y (tri y z z) z))))) (tie_back tie_refl tie_meet (tie_F_xzzz (tri y (tri y z z) z)))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z
    x z z (tri y (tri y z z) z))) (tie_back tie_refl tie_meet (tie_N12_z x z z (tri y (tri y z z) z)))) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_z y y z z)) (tie_back tie_refl tie_meet (tie_N23_y (tri
    x z z) z y (tri z z z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z (tri z y y)
    (tri z z z)) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz y)))) (tie_trans tie_refl
    tie_meet (tie_N23_z x x (tri z z y) (tri z z z)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_z z z y (tri z z z)) (tie_back tie_refl tie_meet (tie_F_xzzz (tri z z z))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxx ~ xyyyyyy` -/
theorem t_xxxxxxx_xyyyyyy  :
    R (tri x x (tri x x (tri x x x)))
      (tri x y (tri y y (tri y y y))) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x x x) x x)) (tie_back tie_refl
    tie_meet (tie_N12_x x (tri x x x) x x))))) (tie_trans tie_refl tie_meet (tie_N12_x (tri x (tri x x x) x) x y y)
    (tie_N12_x x (tri x x x) (tri x x y) y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (t_xxxxxxy_zzzxzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y)) (tie_trans tie_refl tie_meet (tie_N23_x x (tri z z z) (tri z z z) y)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z z y) (tie_F_xzzz y)))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x z z (tri z z (tri z y
    y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri x z z) z z (tri z y y))) (tie_N12_z
    x z (tri z z z) (tri z y y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x (tri z z (tri
    z z z)) y y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri z z (tri z z z)) y y))
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z z z) z) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_z z z z z)) (tie_back tie_refl tie_meet (t_xyyyyyy_xzzzzzz
    tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
    tie_pbF_x tie_pbB_y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y in
/-- `xxxyxxx ~ zzzzzzz` -/
theorem t_xxxyxxx_zzzzzzz  :
    R (tri x x (tri x y (tri x x x)))
      (tri z z (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y (tri x x x))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x x y) x x)) (tie_back tie_refl tie_meet (tie_N12_x x (tri
    x x y) x x))))) (tie_N12_x (tri x (tri x x y) x) x y y)) (tie_trans tie_refl tie_meet (tie_N12_x x (tri x x y)
    (tri x x y) y) (tie_N23_x x (tri x x y) (tri x x y) y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N23_x x x y (tri x (tri x x y) y)) (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N12_x x x y y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx
    (tri (tri x x x) y y))) (tie_back tie_refl tie_meet (tie_N23_x z x x (tri (tri x x x) y y)))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_N12_x x x y y)) (tie_back tie_refl tie_meet (tie_N23_x z (tri x x x) (tri x x y) y))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (t_xxxxxxy_zzzxzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y)) (tie_N23_x z (tri z z z) (tri
    z z z) y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_z x z z y) (tie_F_xzzz y))) (tie_back tie_refl tie_meet (tie_N12_z z z z (tri z z (tri
    z y y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri z z z) z z (tri z y y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri z z z) (tri z z z) y y)) (tie_back
    tie_refl tie_meet (tie_N12_z (tri z z z) (tri z z z) y y)))))))) (tie_N12_z z z (tri z z z) z)) (tie_trans
    tie_refl tie_meet (tie_N23_z z z (tri z z z) z) (Nesting.at3 tie_refl tie_cong (tie_N23_z z z z z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxz ~ xxxyxxx` -/
theorem t_xxxxxxz_xxxyxxx  :
    R (tri x x (tri x x (tri x x z)))
      (tri x x (tri x y (tri x x x))) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x z))) (tie_back
    tie_refl tie_meet (tie_N23_x x x (tri x x x) z)))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x (tri x x
    x)) z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (t_xxxxxxx_xyyyyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) (t_xyyyyyy_xzzzzzz tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))) (tie_trans
    tie_refl tie_meet (tie_N23_z x x (tri z z (tri z z z)) z) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_z z z (tri z z z) z) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_z z z
    z z)) (tie_back tie_refl tie_meet (t_xxxyxxx_zzzzzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z
    tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxz ~ xyxxx` -/
theorem t_xxxxz_xyxxx  :
    R (tri x x (tri x x z))
      (tri x y (tri x x x)) :=
  (tie_pbF_x (t_xxxxxxz_xxxyxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xyxxx ~ xxxxz` -/
theorem k_F_yxxx  :
    R (tri x y (tri x x x))
      (tri x x (tri x x z)) :=
  (tie_back tie_refl tie_meet (t_xxxxz_xyxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yxxx.w ~ xxxz.w` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w))
      (tri x x (tri x z w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x x w))) (tie_back tie_refl tie_meet (tie_N23_y x x
    (tri x x x) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (k_F_yxxx tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))
    (tie_N23_x x x (tri x x z) w)))) (tie_N23_x x x z w))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z tie_F_xzzz tie_pbB_y in
/-- `zyzxzzz ~ zyzzzzy` -/
theorem t_zyzxzzz_zyzzzzy  :
    R (tri (tri z y z) x (tri z z z))
      (tri (tri z y z) z (tri z z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z (tri z y z) x z z)))
    (tie_trans tie_refl tie_meet (tie_N12_z (tri z y z) (tri x z z) y y) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N12_z x z z y) (tie_trans tie_refl tie_meet (tie_N23_z x z z y) (tie_F_xzzz y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri z y z) z (tri z y y) y)) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_z z y z z)) (tie_back tie_refl tie_meet (tie_N12_y (tri
    z (tri y z z) z) z y y)))))) (tie_N12_z z (tri y z z) z y)) (tie_trans tie_refl tie_meet (tie_N23_z z (tri y z z)
    z y) (tie_back tie_refl tie_meet (tie_N12_z z y z (tri z z y)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_y in
/-- `zyyxzzz ~ zyyzzzy` -/
theorem t_zyyxzzz_zyyzzzy  :
    R (tri z y (tri y x (tri z z z)))
      (tri z y (tri y z (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y z y x (tri z z z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z y x (tri z z
    z))) (tie_back tie_refl tie_meet (tie_N23_z (tri z y y) x z z))))) (tie_trans tie_refl tie_meet (tie_N12_z (tri z
    y y) (tri x z z) y y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z x z z y) (tie_trans
    tie_refl tie_meet (tie_N23_z x z z y) (tie_F_xzzz y)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z (tri z y y) z (tri z y y) y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_y z
    y z z)) (tie_back tie_refl tie_meet (tie_N12_y (tri z (tri y y z) z) z y y)))))) (tie_N12_z z (tri y y z) z y))
    (tie_trans tie_refl tie_meet (tie_N23_z z (tri y y z) z y) (tie_N23_y z y z (tri z z y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxy ~ yyyyyyy` -/
theorem t_xxxxxxy_yyyyyyy  :
    R (tri x x (tri x x (tri x x y)))
      (tri y y (tri y y (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x y))) (tie_back tie_refl
    tie_meet (tie_N12_x x x x (tri x x y)))) (tie_trans tie_refl tie_meet (t_xxxxxxy_zzzxzzz tie_refl tie_meet
    tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y)
    (tie_N12_z z z x (tri z z z))))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z x) (tri z z z)))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_xzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z x z (tri z y x) (tri z z z))) (tie_N23_y (tri x z z) z x (tri z z z))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x z z (tri y x (tri z z z))) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_z y x z z)))) (tie_trans tie_refl tie_meet (tie_N23_z x z z (tri y (tri x z
    z) z)) (tie_trans tie_refl tie_meet (tie_F_xzzz (tri y (tri x z z) z)) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_z y x z z)) (t_zyyxzzz_zyyzzzy tie_refl tie_meet
    tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_y))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z (tri z
    z y)))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z z z (tri z z y))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z (tri z y z) (tri z z y))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xzzz z))) (tie_back tie_refl tie_meet
    (tie_N12_z x x (tri z z z) (tri z z y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_z (tri x x z) z z (tri z z y))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z (tri (tri x x z) z z) z z y)) (tie_N12_z (tri x x z) z (tri z z z) y))) (tie_trans tie_refl
    tie_meet (tie_N12_z x x (tri z z (tri z z z)) y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (t_xyyyyyy_xzzzzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))) (tie_N23_y x x (tri y y (tri y y y)) y)))))))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y y y) y) (Nesting.at3 tie_refl tie_cong (tie_N23_y y y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xyyyxyy ~ xzyyyyy` -/
theorem t_xyyyxyy_xzyyyyy  :
    R (tri x y (tri y y (tri x y y)))
      (tri x z (tri y y (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y x y y (tri x y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y x y y (tri x y y))) (tie_back tie_refl tie_meet (tie_N23_x (tri x y y) y y y))))) (tie_N12_y
    (tri x y y) (tri y x y) y y)) (tie_trans tie_refl tie_meet (tie_N23_y (tri x y y) (tri y x y) y y) (tie_trans
    tie_refl tie_meet (tie_N23_x (tri x y y) y y (tri y y y)) (Nesting.at3 tie_refl tie_cong (tie_F_xyyy y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri x y y) y y
    (tri y z y))) (tie_trans tie_refl tie_meet (tie_N12_y x y (tri y y y) (tri y z y)) (tie_back tie_refl tie_meet
    (tie_N23_y x (tri y y (tri y y y)) z y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x
    (tri y y (tri y y y)) z y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y y y) y) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_N23_y y y y y)) (t_xyyyyyy_xzzzzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z x z z (tri z z z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x (tri z z z) z z)) (tie_back tie_refl tie_meet (tie_N12_z x (tri z z z) z z)))))) (tie_N12_z (tri x
    (tri z z z) z) z z y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_z x (tri z z z) (tri z z z) y) (tie_N23_z x (tri z z z) (tri z z z) y)) (tie_trans tie_refl tie_meet
    (tie_N23_z x z z (tri z (tri z z z) y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_z z z z y)))) (tie_F_xzzz (tri (tri z z z) z y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_z z z z
    y)) (tie_back tie_refl tie_meet (tie_N23_z z y (tri z z z) y))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z z y (tri z z z) y)) (tie_N23_z (tri z y z) z z y))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (t_zyzxzzz_zyzzzzy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z
    tie_N23_z tie_F_xzzz tie_pbB_y)) (tie_back tie_refl tie_meet (tie_N23_z (tri z y z) x z z))) (tie_trans tie_refl
    tie_meet (tie_N12_z z y (tri x z z) z) (tie_N23_z z y (tri x z z) z))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_F_xzzz (tri z (tri x z z) z))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z (tri x z z)
    z)) (tie_back tie_refl tie_meet (tie_N12_z z z (tri x z z) z))) (tie_trans tie_refl tie_meet (tie_N23_z (tri z z
    z) x z z) (tie_back tie_refl tie_meet (t_xxxxxxy_zzzxzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z
    tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x x x x (tri x x y)) (tie_N23_x x x x (tri x x y))) (tie_trans tie_refl
    tie_meet (t_xxxxxxy_yyyyyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) (tie_back tie_refl tie_meet (tie_N23_y y y y (tri y y
    y))))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z (tri y y y) (tri y y y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri z y (tri y y y)) y y)) (tie_back
    tie_refl tie_meet (tie_N12_y x (tri z y (tri y y y)) y y)))))))) (tie_trans tie_refl tie_meet (tie_N23_y x z (tri
    y y y) y) (Nesting.at3 tie_refl tie_cong (tie_N23_y y y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xyyyx ~ xzyyy` -/
theorem t_xyyyx_xzyyy  :
    R (tri x y (tri y y x))
      (tri x z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y y x))) (tie_N12_x x
    (tri y y y) y y)) (tie_trans tie_refl tie_meet (tie_N23_x x (tri y y y) y y) (tie_N23_y x y y (tri x y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (t_xyyyxyy_xzyyyyy tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) (tie_back
    tie_refl tie_meet (tie_N23_y x z y (tri y y y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x (tri z y y) y y)) (tie_back tie_refl tie_meet (tie_N12_y x (tri z y y) y y)))))) (tie_N23_y x z y y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xzyyy ~ xyyyx` -/
theorem k_F_zyyy  :
    R (tri x z (tri y y y))
      (tri x y (tri y y x)) :=
  (tie_back tie_refl tie_meet (t_xyyyx_xzyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `zyyy.w ~ yyyx.w` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w))
      (tri y y (tri y x w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y y w))) (tie_back tie_refl tie_meet (tie_N23_z x x
    (tri y y y) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (k_F_zyyy tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))
    (tie_N23_y x x (tri y y x) w)))) (tie_N23_y y y x w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxzz ~ xxyxxxz` -/
theorem t_xxxxxzz_xxyxxxz  :
    R (tri x x (tri x x (tri x z z)))
      (tri x x (tri y x (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x z z))))
    (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x x) (tri x z z)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x (tri x x (tri x x x)) z z)) (tie_back tie_refl tie_meet (tie_N12_x x (tri x x (tri
    x x x)) z z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x) x) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x x x x x)) (t_xxxxxxx_xyyyyyy tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x
    tie_pbB_y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (t_xyyyyyy_xzzzzzz tie_refl tie_meet
    tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)
    (tie_back tie_refl tie_meet (tie_N23_z x z z (tri z z z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z x z z (tri z z z))) (tie_back tie_refl tie_meet (tie_N23_z (tri x z z) z z z)))))) (tie_N12_z
    (tri x z z) (tri z z z) z z)) (tie_trans tie_refl tie_meet (tie_N12_z x z (tri (tri z z z) z z) z) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_z z z z z) (tie_N23_z z z z z))) (tie_back tie_refl tie_meet
    (t_xxxyxxx_zzzzzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y)))) (tie_N23_x x x (tri x y (tri x x x)) z)))))) (tie_trans tie_refl
    tie_meet (tie_N23_y x x (tri x x x) z) (Nesting.at3 tie_refl tie_cong (tie_N23_x y x x z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxzz ~ yxxxz` -/
theorem t_xxxzz_yxxxz  :
    R (tri x x (tri x z z))
      (tri y x (tri x x z)) :=
  (tie_pbF_x (t_xxxxxzz_xxyxxxz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxzz ~ xxyyxxx` -/
theorem t_xxxxxzz_xxyyxxx  :
    R (tri x x (tri x x (tri x z z)))
      (tri x x (tri y y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x x) (tri x z z))) (tie_back
    tie_refl tie_meet (tie_N23_x x (tri x x (tri x x x)) z z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x x (tri x x (tri x x x)) z z)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x) x) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x x x x x)) (t_xxxxxxx_xyyyyyy tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x
    tie_pbB_y))) (tie_trans tie_refl tie_meet (t_xyyyyyy_xzzzzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z
    tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z z z))) (tie_back tie_refl tie_meet
    (tie_N23_z x z (tri z z z) z)))))) (tie_N12_z x (tri z z (tri z z z)) z z)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_z x (tri z z (tri z z z)) z z) (tie_trans tie_refl tie_meet (tie_N23_z x z
    (tri z z z) (tri z z z)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z z (tri z z z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (t_xxxyxxx_zzzzzzz tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y)) (tie_back tie_refl
    tie_meet (tie_N23_x x x y (tri x x x)))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x
    z (tri x x y) (tri x x x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y)) (tie_N23_x
    x x (tri x y y) (tri x x x))))))) (tie_N23_y x x y (tri x x x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxzz ~ yyxxx` -/
theorem t_xxxzz_yyxxx  :
    R (tri x x (tri x z z))
      (tri y y (tri x x x)) :=
  (tie_pbF_x (t_xxxxxzz_xxyyxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_F_xyyy tie_pbB_y in
/-- `yyyxyyy ~ yyyyyyz` -/
theorem t_yyyxyyy_yyyyyyz  :
    R (tri y y (tri y x (tri y y y)))
      (tri y y (tri y y (tri y y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y x (tri y y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y x (tri y y
    y))) (tie_back tie_refl tie_meet (tie_N23_y (tri y y y) x y y))))) (tie_trans tie_refl tie_meet (tie_N12_y (tri y
    y y) (tri x y y) y y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y x y y y) (tie_trans
    tie_refl tie_meet (tie_N23_y x y y y) (tie_F_xyyy y)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y (tri y y y) y (tri y z y) y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_y y
    y y y)) (tie_back tie_refl tie_meet (tie_N12_z (tri y (tri y y y) y) y y y)))))) (tie_N12_y y (tri y y y) y z))
    (tie_trans tie_refl tie_meet (tie_N23_y y (tri y y y) y z) (tie_N23_y y y y (tri y y z))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yyyxyyy ~ zzzzzzz` -/
theorem t_yyyxyyy_zzzzzzz  :
    R (tri y y (tri y x (tri y y y)))
      (tri z z (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (t_yyyxyyy_yyyyyyz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z
    tie_N23_y tie_F_xyyy tie_pbB_y) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_y y y y z))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y y y) z))))) (tie_back tie_refl
    tie_meet (tie_N23_y x x (tri y y (tri y y y)) z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (t_xyyyyyy_xzzzzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) (tie_N23_z x x (tri z z (tri z z z)) z)))) (tie_trans tie_refl
    tie_meet (tie_N23_z z z (tri z z z) z) (Nesting.at3 tie_refl tie_cong (tie_N23_z z z z z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yyyxxyy ~ zyyyxyy` -/
theorem t_yyyxxyy_zyyyxyy  :
    R (tri y y (tri y x (tri x y y)))
      (tri z y (tri y y (tri x y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x y y))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y x (tri x y y))) (tie_back tie_refl tie_meet (tie_N23_x (tri y
    y y) x y y))))) (tie_N12_y (tri y y y) (tri x x y) y y)) (tie_trans tie_refl tie_meet (tie_N23_y (tri y y y) (tri
    x x y) y y) (tie_N23_x (tri y y y) x y (tri y y y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_F_xyyy y)) (tie_back tie_refl tie_meet (tie_N23_y (tri y y y) x y (tri y z
    y)))) (tie_trans tie_refl tie_meet (tie_N12_y y y (tri x y y) (tri y z y)) (tie_back tie_refl tie_meet (tie_N23_y
    y (tri y y (tri x y y)) z y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri y y (tri x y y)) z y)) (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x y y) y) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_y y x y y)) (t_yyyxyyy_zzzzzzz tie_refl tie_meet tie_cong
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z z (tri z z z))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z z (tri z z z))) (tie_back tie_refl tie_meet (tie_N23_z (tri z
    z z) z z z))))))) (tie_trans tie_refl tie_meet (tie_N12_z (tri z z z) (tri z z z) z y) (tie_N12_z z z (tri (tri z
    z z) z z) y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z z z) (tie_N23_z z z z
    z))) (tie_back tie_refl tie_meet (t_yyyxyyy_zzzzzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)))) (tie_back tie_refl tie_meet
    (tie_N12_y z y (tri y x (tri y y y)) y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri
    z y y) y (tri y y y) y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_y z y y x))
    (tie_back tie_refl tie_meet (tie_N12_y (tri z (tri y y y) x) y y y)))))))) (tie_N12_x z (tri y y y) y y))
    (tie_trans tie_refl tie_meet (tie_N23_x z (tri y y y) y y) (tie_N23_y z y y (tri x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yyyxx ~ zyyyx` -/
theorem t_yyyxx_zyyyx  :
    R (tri y y (tri y x x))
      (tri z y (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y x x))) (tie_N12_x y
    (tri y y x) y y)) (tie_trans tie_refl tie_meet (tie_N23_x y (tri y y x) y y) (tie_N23_y y y x (tri x y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (t_yyyxxyy_zyyyxyy tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) (tie_back
    tie_refl tie_meet (tie_N23_y z y y (tri x y y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x z (tri y y y) y y)) (tie_back tie_refl tie_meet (tie_N12_x z (tri y y y) y y)))))) (tie_N23_y z y y x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxzx ~ xxyxxxx` -/
theorem t_xxxxxzx_xxyxxxx  :
    R (tri x x (tri x x (tri x z x)))
      (tri x x (tri y x (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x z x))))
    (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x x) (tri x z x)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x (tri x x (tri x x x)) z x)) (tie_back tie_refl tie_meet (tie_N12_x x (tri x x (tri
    x x x)) z x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x x) x) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x x x x x)) (t_xxxxxxx_xyyyyyy tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x
    tie_pbB_y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (t_xyyyyyy_xzzzzzz tie_refl tie_meet
    tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)
    (tie_back tie_refl tie_meet (tie_N23_z x z z (tri z z z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z x z z (tri z z z))) (tie_back tie_refl tie_meet (tie_N23_z (tri x z z) z z z)))))) (tie_N12_z
    (tri x z z) (tri z z z) z x)) (tie_trans tie_refl tie_meet (tie_N12_z x z (tri (tri z z z) z z) x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_z z z z z) (tie_N23_z z z z z))) (tie_back tie_refl tie_meet
    (t_xxxyxxx_zzzzzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y)))) (tie_N23_x x x (tri x y (tri x x x)) x)))))) (tie_trans tie_refl
    tie_meet (tie_N23_y x x (tri x x x) x) (Nesting.at3 tie_refl tie_cong (tie_N23_x y x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxzx ~ yxxxx` -/
theorem t_xxxzx_yxxxx  :
    R (tri x x (tri x z x))
      (tri y x (tri x x x)) :=
  (tie_pbF_x (t_xxxxxzx_xxyxxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xyzzz ~ xzzzx` -/
theorem t_xyzzz_xzzzx  :
    R (tri x y (tri z z z))
      (tri x z (tri z z x)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z z z))) (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x x z z)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x z x (tri x z z) z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (t_xxxzz_yxxxz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) (tie_N23_x z y (tri x x z) z)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z z)
    (t_xxxzz_yyxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))) (tie_back tie_refl tie_meet (tie_N23_y z y y (tri x x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z (tri y y y) x x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x z (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_y z y y x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (t_yyyxx_zyyyx
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
    tie_F_xzzz tie_pbF_x tie_pbB_y)) (tie_back tie_refl tie_meet (tie_N23_y y y x x))))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y (tri y y x) x x) (tie_N23_x y (tri
    y y x) x x)) (tie_trans tie_refl tie_meet (tie_N23_y y y x (tri x x x)) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (t_xxxzx_yxxxx tie_refl tie_meet
    tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x
    tie_pbB_y)) (tie_back tie_refl tie_meet (tie_N23_x x x z x)))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x
    z) x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (t_xxxzz_yxxxz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z z)) (tie_back tie_refl tie_meet (tie_N12_x x x z z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y (tri x x x) z x)) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x x z) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (t_xxxzz_yxxxz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)) (tie_back tie_refl tie_meet (tie_N23_x x x z z))))))) (tie_trans
    tie_refl tie_meet (tie_N12_z x (tri x x z) z x) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_z x x z z) (tie_N23_z x x z z))) (tie_N23_x x x (tri z z z) x)))))))
    (tie_N23_z x z z x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xyzzz ~ xzzzx` -/
theorem k_F_yzzz  :
    R (tri x y (tri z z z))
      (tri x z (tri z z x)) :=
  (t_xyzzz_xzzzx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yzzz.w ~ zzzx.w` -/
theorem tie_F_yzzz (w : Word) :
    R (tri y z (tri z z w))
      (tri z z (tri z x w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z z w))) (tie_back tie_refl tie_meet (tie_N23_y x x
    (tri z z z) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (k_F_yzzz tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))
    (tie_N23_z x x (tri z z x) w)))) (tie_N23_z z z x w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxx ~ xyyyyyy` -/
theorem k_sqF_x_y  :
    R (tri x x (tri x x (tri x x x)))
      (tri x y (tri y y (tri y y y))) :=
  (t_xxxxxxx_xyyyyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxx.w ~ yyyyyy.w` -/
theorem sqF_x_y (w : Word) :
    R (tri x x (tri x x (tri x x w)))
      (tri y y (tri y y (tri y y w))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x x x x w))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x x) w)))) (tie_back tie_refl tie_meet
    (tie_N23_x x x (tri x x (tri x x x)) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (k_sqF_x_y
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
    tie_F_xzzz tie_pbF_x tie_pbB_y)) (tie_N23_y x x (tri y y (tri y y y)) w)))) (tie_trans tie_refl tie_meet
    (tie_N23_y y y (tri y y y) w) (Nesting.at3 tie_refl tie_cong (tie_N23_y y y y w))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the cancellation in front along `yy` -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (sqF_x_y tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y u)
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong h1)) (tie_back tie_refl
    tie_meet (sqF_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y v)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxx ~ xzzzzzz` -/
theorem k_sqF_x_z  :
    R (tri x x (tri x x (tri x x x)))
      (tri x z (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (t_xxxxxxx_xyyyyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y) (t_xyyyyyy_xzzzzzz tie_refl tie_meet
    tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxx.w ~ zzzzzz.w` -/
theorem sqF_x_z (w : Word) :
    R (tri x x (tri x x (tri x x w)))
      (tri z z (tri z z (tri z z w))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x x x x w))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x x) w)))) (tie_back tie_refl tie_meet
    (tie_N23_x x x (tri x x (tri x x x)) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (k_sqF_x_z
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy
    tie_F_xzzz tie_pbF_x tie_pbB_y)) (tie_N23_z x x (tri z z (tri z z z)) w)))) (tie_trans tie_refl tie_meet
    (tie_N23_z z z (tri z z z) w) (Nesting.at3 tie_refl tie_cong (tie_N23_z z z z w))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the cancellation in front along `zz` -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (sqF_x_z tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y u)
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong h1)) (tie_back tie_refl
    tie_meet (sqF_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y v)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yyyyyyy ~ xxxxxxy` -/
theorem k_sqB_y_x  :
    R (tri y y (tri y y (tri y y y)))
      (tri x x (tri x x (tri x x y))) :=
  (tie_back tie_refl tie_meet (t_xxxxxxy_yyyyyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `.wyyyyyy ~ .wxxxxxx` -/
theorem sqB_y_x (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w x x) x x) x x) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_y (tri (tri w y y) y y) y y y) (tie_N12_y (tri w y y) y (tri y y y) y)) (tie_trans
    tie_refl tie_meet (tie_N12_y w y (tri y y (tri y y y)) y) (Nesting.at2 tie_refl tie_cong (k_sqB_y_x tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
    tie_pbF_x tie_pbB_y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x w x (tri x x (tri x x y)) y)) (tie_back tie_refl tie_meet (tie_N12_x (tri w x x) x (tri x x y) y)))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_x w x x x)) (tie_back tie_refl tie_meet
    (tie_N12_x (tri w (tri x x x) x) x y y)))))) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x
    w x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the cancellation behind along `xx` -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (sqB_y_x tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y u)
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong h1)) (tie_back tie_refl
    tie_meet (sqB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y v)))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z tie_F_xzzz tie_pbB_y in
/-- `zzzxzzz ~ zzzzzzy` -/
theorem t_zzzxzzz_zzzzzzy  :
    R (tri z z (tri z x (tri z z z)))
      (tri z z (tri z z (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z z z x (tri z z z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z x (tri z z
    z))) (tie_back tie_refl tie_meet (tie_N23_z (tri z z z) x z z))))) (tie_trans tie_refl tie_meet (tie_N12_z (tri z
    z z) (tri x z z) y y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z x z z y) (tie_trans
    tie_refl tie_meet (tie_N23_z x z z y) (tie_F_xzzz y)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z (tri z z z) z (tri z y y) y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_z z
    z z z)) (tie_back tie_refl tie_meet (tie_N12_y (tri z (tri z z z) z) z y y)))))) (tie_N12_z z (tri z z z) z y))
    (tie_trans tie_refl tie_meet (tie_N23_z z (tri z z z) z y) (tie_N23_z z z z (tri z z y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yyyyyyy ~ zzzzzzy` -/
theorem k_sqB_y_z  :
    R (tri y y (tri y y (tri y y y)))
      (tri z z (tri z z (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (t_xxxxxxy_yyyyyyy tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
    tie_pbF_x tie_pbB_y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x y)))
    (tie_back tie_refl tie_meet (tie_N12_x x x x (tri x x y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (t_xxxxxxy_zzzxzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbB_y) (tie_N12_z z z x (tri z z z))) (tie_trans tie_refl tie_meet (tie_N23_z
    z z x (tri z z z)) (t_zzzxzzz_zzzzzzy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_z tie_F_xzzz
    tie_pbB_y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `.wyyyyyy ~ .wzzzzzz` -/
theorem sqB_y_z (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w z z) z z) z z) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_y (tri (tri w y y) y y) y y y) (tie_N12_y (tri w y y) y (tri y y y) y)) (tie_trans
    tie_refl tie_meet (tie_N12_y w y (tri y y (tri y y y)) y) (Nesting.at2 tie_refl tie_cong (k_sqB_y_z tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz
    tie_pbF_x tie_pbB_y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z w z (tri z z (tri z z y)) y)) (tie_back tie_refl tie_meet (tie_N12_z (tri w z z) z (tri z z y) y)))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_z w z z z)) (tie_back tie_refl tie_meet
    (tie_N12_z (tri w (tri z z z) z) z y y)))))) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_z
    w z z z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the cancellation behind along `zz` -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (sqB_y_z tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y u)
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong h1)) (tie_back tie_refl
    tie_meet (sqB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y v)))))))

end
end FromThirteen

/-! ## The thirteen rules give the other eight -/

namespace Thirteen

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
/-- reflexivity: the nesting `[x [x x x] w] ~ [x x [x x w]]` met with itself, and two cancellations along `xx` -/
theorem tie_refl (w : Word) : R w w :=
  tie_pbF_x (tie_pbF_x (tie_meet (tie_N23_x x x x w) (tie_N23_x x x x w)))

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yxxx.w ~ xxxz.w` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w))
      (tri x x (tri x z w)) :=
  FromThirteen.tie_F_yxxx (R := R) (tie_refl tie_meet tie_N23_x tie_pbF_x) tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y w

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `zyyy.w ~ yyyx.w` -/
theorem tie_F_zyyy (w : Word) :
    R (tri z y (tri y y w))
      (tri y y (tri y x w)) :=
  FromThirteen.tie_F_zyyy (R := R) (tie_refl tie_meet tie_N23_x tie_pbF_x) tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y w

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- `yzzz.w ~ zzzx.w` -/
theorem tie_F_yzzz (w : Word) :
    R (tri y z (tri z z w))
      (tri z z (tri z x w)) :=
  FromThirteen.tie_F_yzzz (R := R) (tie_refl tie_meet tie_N23_x tie_pbF_x) tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y w

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the cancellation in front along `yy` -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  FromThirteen.tie_pbF_y (R := R) (tie_refl tie_meet tie_N23_x tie_pbF_x) tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y h1

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the cancellation in front along `zz` -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  FromThirteen.tie_pbF_z (R := R) (tie_refl tie_meet tie_N23_x tie_pbF_x) tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y h1

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the cancellation behind along `xx` -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  FromThirteen.tie_pbB_x (R := R) (tie_refl tie_meet tie_N23_x tie_pbF_x) tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y h1

include tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y in
/-- the cancellation behind along `zz` -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  FromThirteen.tie_pbB_z (R := R) (tie_refl tie_meet tie_N23_x tie_pbF_x) tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_y h1

end
end Thirteen

/-! ## The derivations from the twelve rules

The Euclidean rule and the cancellations without it are theorems of the twelve (`Twelve`), and premises here. -/

namespace FromTwelve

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
  (tie_F_zyyy : ∀ (w : Word), R (tri z y (tri y y w)) (tri y y (tri y x w)))
  (tie_F_yzzz : ∀ (w : Word), R (tri y z (tri z z w)) (tri z z (tri z x w)))
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y in
/-- `.wyyyx ~ .wzyyy` -/
theorem cB_y (w : Word) :
    R (tri (tri w y y) y x)
      (tri (tri w z y) y y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_y w (tri z y y) y y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y z y
    y y) (tie_trans tie_refl tie_meet (tie_N23_y z y y y) (tie_F_zyyy y))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_y w y (tri y x y) y)) (tie_back tie_refl tie_meet (tie_N12_x (tri w y y) y y y))))))
    (tie_back tie_refl tie_meet (tie_N12_y w z y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y in
/-- `xxxxzyy ~ xyxxxyy` -/
theorem t_xxxxzyy_xyxxxyy  :
    R (tri x x (tri x x (tri z y y)))
      (tri x y (tri x x (tri x y y))) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x x x x (tri z y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x x x x (tri z y y))) (tie_back tie_refl tie_meet (tie_N23_z (tri x x x) x y y))))) (tie_N12_y
    (tri x x x) (tri x z y) y y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (cB_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y x))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri x x x) (tri x y y) x y)) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x x (tri x y y) y) (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_F_zxxx y)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x
    (tri z x (tri x x y)) x y) (tie_trans tie_refl tie_meet (tie_N23_y x (tri z x (tri x x y)) x y) (tie_N23_x x z
    (tri x x y) (tri y x y)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x y (tri y x y)) (tie_back
    tie_refl tie_meet (tie_F_zxxx (tri y x y)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_y x x x y))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y x) y)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_F_zxxx x))) (tie_back tie_refl tie_meet (tie_N12_x z z (tri x x x) y))) (tie_trans tie_refl tie_meet
    (tie_N23_x (tri z z x) x x y) (tie_N12_x z z x (tri x x y)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z x z (tri z x x) (tri x x y))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_F_yzzz x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z x y (tri z z x) (tri x x y))) (tie_trans tie_refl tie_meet (tie_N23_z (tri
    x y z) z x (tri x x y)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_zxxx y) (tie_back
    tie_refl tie_meet (tie_N23_x x x y y)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x
    (tri x y z) z (tri x x y) y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y))
    (tie_N23_x (tri x y z) x (tri x y y) y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x
    y x (tri x (tri x y y) y)) (tie_trans tie_refl tie_meet (tie_N23_z x y x (tri x (tri x y y) y)) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_y x x y y)) (tie_trans
    tie_refl tie_meet (tie_F_zxxx (tri y y y)) (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y y))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x y (tri x x y) (tri y y y))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri y x (tri x x y)) y y)) (tie_back tie_refl tie_meet
    (tie_N12_y x (tri y x (tri x x y)) y y)))))))) (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x y) y)
    (Nesting.at3 tie_refl tie_cong (tie_N23_x x x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y in
/-- `xxxxz ~ xyxxx` -/
theorem t_xxxxz_xyxxx  :
    R (tri x x (tri x x z))
      (tri x y (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x z))) (tie_N12_z x
    (tri x x x) y y)) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x x x) y y) (tie_N23_x x x x (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (t_xxxxzyy_xyxxxyy tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y) (tie_back tie_refl
    tie_meet (tie_N23_x x y x (tri x y y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x
    (tri y x x) y y)) (tie_back tie_refl tie_meet (tie_N12_x x (tri y x x) y y)))))) (tie_N23_x x y x x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y in
/-- `xyxxx ~ xxxxz` -/
theorem k_F_yxxx  :
    R (tri x y (tri x x x))
      (tri x x (tri x x z)) :=
  (tie_back tie_refl tie_meet (t_xxxxz_xyxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `yxxx.w ~ xxxz.w` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w))
      (tri x x (tri x z w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x x w))) (tie_back tie_refl tie_meet (tie_N23_y x x
    (tri x x x) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (k_F_yxxx tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y))
    (tie_N23_x x x (tri x x z) w)))) (tie_N23_x x x z w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_pbB_y in
/-- `xxxyyyy ~ zyyyzzz` -/
theorem t_xxxyyyy_zyyyzzz  :
    R (tri x x (tri x y (tri y y y)))
      (tri z y (tri y y (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y y))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri x x y) y y)) (tie_back tie_refl tie_meet (tie_N12_y x (tri
    x x y) y y))))) (tie_N12_y (tri x (tri x x y) y) y y y)) (tie_trans tie_refl tie_meet (tie_N12_y x (tri x x y)
    (tri y y y) y) (tie_trans tie_refl tie_meet (tie_N23_y x (tri x x y) (tri y y y) y) (tie_N23_x x x y (tri y (tri y
    y y) y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_y y y y y)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_F_zxxx (tri (tri y y y) y y))) (tie_back tie_refl tie_meet (tie_N23_x z x x (tri (tri y y
    y) y y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x x (tri (tri y y y) y y)))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y y y)
    (tie_N23_y y y y y))) (tie_back tie_refl tie_meet (tie_N23_y (tri z x x) x y (tri y y y))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x (tri x y y) (tri y y y))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx y)))
    (tie_N23_x z z (tri x x y) (tri y y y)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x y (tri y y y))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y y)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_y x x y y))) (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_F_zxxx y))) (tie_back tie_refl tie_meet (tie_N12_x z z (tri x x y) y))) (tie_trans tie_refl tie_meet
    (tie_N23_x (tri z z x) x y y) (tie_N12_x z z x (tri x y y)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z z z (tri z x x) (tri x y y))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_F_yzzz x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) (tri x y
    y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N23_z z z x (tri x y y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri x
    y y))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z y y))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x y) y)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz y))) (tie_N23_z y y (tri z z y) y))))) (tie_back
    tie_refl tie_meet (tie_N23_y z y y (tri z (tri z z y) y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z z (tri y y y) (tri z z y) y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z z (tri y y y) (tri z z y) y)) (tie_back tie_refl tie_meet (tie_N12_z (tri z (tri y y y) z) z y
    y)))))))) (tie_N12_z z (tri y y y) z z)) (tie_trans tie_refl tie_meet (tie_N23_z z (tri y y y) z z) (tie_N23_y z y
    y (tri z z z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_x tie_pbB_y in
/-- `yyyxxxz ~ zyyyxxz` -/
theorem t_yyyxxxz_zyyyxxz  :
    R (tri y y (tri y x (tri x x z)))
      (tri z y (tri y y (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y x x y (tri y x (tri x x z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x (tri x y y) x (tri x x z))) (Nesting.at2 tie_refl tie_cong (cB_y tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y x)))) (tie_trans tie_refl tie_meet (tie_N23_y x (tri x z y) y (tri x x
    z)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x z)))
    (tie_N23_z x x y (tri y (tri y x x) z)))))) (Nesting.at3 tie_refl tie_cong (tie_N23_x y y x z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y in
/-- `xxxzzyy ~ yxxxzyy` -/
theorem t_xxxzzyy_yxxxzyy  :
    R (tri x x (tri x z (tri z y y)))
      (tri y x (tri x x (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z y y))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x z (tri z y y))) (tie_back tie_refl tie_meet (tie_N23_z (tri x
    x x) z y y))))) (tie_trans tie_refl tie_meet (tie_N12_y (tri x x x) (tri z z y) y y) (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (cB_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy
    tie_pbB_y z))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y
    (tri x x x) (tri z y y) x y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x x x (tri z y y) y) (tie_N23_x x x (tri z y y) y)) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x z y y)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (cB_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y
    tie_F_zyyy tie_pbB_y x)) (tie_N12_y x y y x)))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri y y y) x))))))
    (tie_trans tie_refl tie_meet (tie_N12_x x (tri x x (tri y y y)) x y) (tie_N23_x x (tri x x (tri y y y)) x y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x (tri y y y)
    (tri x x y))) (tie_trans tie_refl tie_meet (tie_N23_y (tri x x x) y y (tri x x y)) (tie_N12_x x x y (tri y y (tri
    x x y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x y y x y))) (tie_N23_x x x y (tri y (tri y x x) y))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri y (tri y x x) y))) (tie_back tie_refl tie_meet (tie_N23_x z x x (tri
    y (tri y x x) y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x z x x (tri y (tri y x x) y))) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_N23_x y y x y)) (tie_back tie_refl tie_meet (tie_N23_y (tri z x x) x y (tri x x y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x (tri x y y) (tri x x y)) (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx y)))) (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x
    x y) (tri x x y)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x y (tri x x y))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x y)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri x x (tri x x y)))) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x x x x y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x z z (tri x x x) y)) (Nesting.at2 tie_refl tie_cong (tie_F_zxxx x)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) y) (Nesting.at3 tie_refl tie_cong (tie_N23_y x x x y)))
    (tie_trans tie_refl tie_meet (tie_F_zxxx (tri y x y)) (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y x
    y)))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z (tri x x y) (tri y x y)))
    (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x y x (tri x y y) (tri y x y))) (tie_back tie_refl tie_meet (tie_N23_y (tri y
    x x) (tri x y y) x y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (cB_y tie_refl tie_meet
    tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y x)) (tie_back tie_refl tie_meet (tie_N12_y (tri y x x)
    (tri x z y) y y)))))))) (tie_N12_x y x (tri x z y) y)) (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (Nesting.at3 tie_refl tie_cong (tie_N23_z x x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y in
/-- `xxxzz ~ yxxxz` -/
theorem t_xxxzz_yxxxz  :
    R (tri x x (tri x z z))
      (tri y x (tri x x z)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z z))) (tie_N12_z x
    (tri x x z) y y)) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x x z) y y) (tie_N23_x x x z (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (t_xxxzzyy_yxxxzyy tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y) (tie_back tie_refl tie_meet
    (tie_N23_x y x x (tri z y y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y (tri x x x)
    y y)) (tie_back tie_refl tie_meet (tie_N12_z y (tri x x x) y y)))))) (tie_N23_x y x x z))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xyyyyyy ~ xzzzzzz` -/
theorem t_xyyyyyy_xzzzzzz  :
    R (tri x y (tri y y (tri y y y)))
      (tri x z (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri y y y))))
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y y))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) (tri y y y))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx y))) (tie_N23_x z z (tri x x y) (tri y y
    y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_x x x y (tri y y y)) (t_xxxyyyy_zyyyzzz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_pbB_y))) (tie_back tie_refl tie_meet (tie_N23_z
    z z y (tri y y (tri z z z))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z (tri z z y) y
    (tri z z z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (cB_y
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y z))) (tie_back tie_refl tie_meet
    (tie_N12_y z (tri z y y) x (tri z z z))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y z z y y)) (tie_back tie_refl tie_meet (cB_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y
    tie_F_zyyy tie_pbB_y z)))) (tie_N12_x (tri z y y) y x (tri z z z))) (tie_trans tie_refl tie_meet (tie_N12_y z y
    (tri y x x) (tri z z z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z (tri y y (tri y x
    x)) z z)) (tie_back tie_refl tie_meet (tie_N12_z z (tri y y (tri y x x)) z z))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) z) (Nesting.at3 tie_refl tie_cong (tie_N23_x y y
    x z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (t_yyyxxxz_zyyyxxz tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_x tie_pbB_y)) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (t_xxxzz_yxxxz tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y)) (tie_back tie_refl
    tie_meet (tie_N23_x x x z z)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x y y (tri x x z) z)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (t_xxxzz_yxxxz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x x z z)) (tie_back tie_refl tie_meet (tie_N12_x x x z z)))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_z y (tri x x x) z z)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_x y x x z) (tie_back tie_refl tie_meet (t_xxxzz_yxxxz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y)))))))) (tie_trans tie_refl
    tie_meet (tie_N12_z (tri x x (tri x z z)) z z z) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x x x z z))))) (tie_trans tie_refl tie_meet (tie_N12_z x (tri x x z) (tri z z z) z) (tie_trans tie_refl
    tie_meet (tie_N23_z x (tri x x z) (tri z z z) z) (tie_N23_x x x z (tri z (tri z z z) z)))))))) (Nesting.at3
    tie_refl tie_cong (tie_N23_z z z z z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_y in
/-- `xxxxxyy ~ xxzzxxx` -/
theorem t_xxxxxyy_xxzzxxx  :
    R (tri x x (tri x x (tri x y y)))
      (tri x x (tri z z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y y))) (tie_back tie_refl tie_meet
    (tie_N23_x x x (tri x x y) y)))) (tie_N12_y x (tri x x (tri x x y)) y y)) (tie_trans tie_refl tie_meet (tie_N23_y
    x (tri x x (tri x x y)) y y) (tie_N23_x x x (tri x x y) (tri y y y)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N23_x x x y (tri y y y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y y)))
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y y))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y y) y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx y))) (tie_N23_x z z (tri x x y) y))))) (tie_back tie_refl
    tie_meet (tie_N23_z x x z (tri x (tri x x y) y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x x (tri x z z) (tri x x y) y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x
    (tri x z z) (tri x x y) y)) (tie_back tie_refl tie_meet (tie_N12_x (tri x (tri x z z) x) x y y))))))) (tie_N12_x x
    (tri x z z) x x)) (tie_trans tie_refl tie_meet (tie_N23_x x (tri x z z) x x) (tie_N23_z x x z (tri x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y in
/-- `xxxzzyy ~ yyxxxyy` -/
theorem t_xxxzzyy_yyxxxyy  :
    R (tri x x (tri x z (tri z y y)))
      (tri y y (tri x x (tri x y y))) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z y y))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x z (tri z y y))) (tie_back tie_refl tie_meet (tie_N23_z (tri x
    x x) z y y))))) (tie_N12_y (tri x x x) (tri z z y) y y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet (cB_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy
    tie_pbB_y z))) (tie_back tie_refl tie_meet (tie_N12_y (tri x x x) (tri z y y) x y)))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x x x (tri z y y) y) (tie_N23_x x x (tri z y y) y)) (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x z y y)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (cB_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y
    tie_F_zyyy tie_pbB_y x)) (tie_N12_y x y y x)))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri y y y) x)))))
    (tie_N12_x x (tri x x (tri y y y)) x y)) (tie_trans tie_refl tie_meet (tie_N23_x x (tri x x (tri y y y)) x y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x (tri y y y) (tri x x y))) (tie_N23_y (tri
    x x x) y y (tri x x y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x x x y (tri y y (tri x x y))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y
    x y)))) (tie_trans tie_refl tie_meet (tie_N23_x x x y (tri y (tri y x x) y)) (tie_back tie_refl tie_meet
    (tie_F_zxxx (tri y (tri y x x) y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x z x x (tri y (tri y x x) y))) (tie_back tie_refl tie_meet (tie_N12_x z x x (tri y (tri y x x)
    y)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x y y x y)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri z x x) x y (tri x x y))) (tie_N12_x z x (tri x y y) (tri x x
    y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx y))) (tie_N23_x z z (tri
    x x y) (tri x x y))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_x x x y (tri x x y)) (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x y))))) (tie_back tie_refl tie_meet
    (tie_F_yzzz (tri x x (tri x x y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x (tri x x y)))) (tie_back tie_refl tie_meet
    (tie_N23_z y z (tri z x x) (tri x x y)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_F_yzzz x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y y (tri z
    z x) (tri x x y))) (tie_N23_z (tri y y z) z x (tri x x y)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_zxxx y)
    (tie_back tie_refl tie_meet (tie_N23_x x x y y)))) (tie_back tie_refl tie_meet (tie_N23_x (tri y y z) z (tri x x
    y) y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y)) (tie_trans tie_refl tie_meet
    (tie_N23_x (tri y y z) x (tri x y y) y) (tie_N12_z y y x (tri x (tri x y y) y))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_z y y x (tri x (tri x y y) y)) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_y x x y y)) (tie_trans tie_refl tie_meet (tie_F_zxxx
    (tri y y y)) (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y y))))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x y y (tri x x y) (tri y y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y y (tri y x (tri x x y)) y y)) (tie_back tie_refl tie_meet (tie_N12_y y (tri y x (tri x x y)) y
    y))))))))) (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) y) (Nesting.at3 tie_refl tie_cong (tie_N23_x x
    x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y in
/-- `xxxzz ~ yyxxx` -/
theorem t_xxxzz_yyxxx  :
    R (tri x x (tri x z z))
      (tri y y (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z z))) (tie_N12_z x
    (tri x x z) y y)) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x x z) y y) (tie_N23_x x x z (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (t_xxxzzyy_yyxxxyy tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y) (tie_back tie_refl
    tie_meet (tie_N23_x y y x (tri x y y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y
    (tri y x x) y y)) (tie_back tie_refl tie_meet (tie_N12_x y (tri y x x) y y)))))) (tie_N23_x y y x x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_x tie_pbB_y in
/-- `yyyxxxx ~ zyyyxxx` -/
theorem t_yyyxxxx_zyyyxxx  :
    R (tri y y (tri y x (tri x x x)))
      (tri z y (tri y y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y x x y (tri y x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x (tri x y y) x (tri x x x))) (Nesting.at2 tie_refl tie_cong (cB_y tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y x)))) (tie_trans tie_refl tie_meet (tie_N23_y x (tri x z y) y (tri x x
    x)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x x)))
    (tie_N23_z x x y (tri y (tri y x x) x)))))) (Nesting.at3 tie_refl tie_cong (tie_N23_x y y x x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxy ~ zzzzzzy` -/
theorem t_xxxxxxy_zzzzzzy  :
    R (tri x x (tri x x (tri x x y)))
      (tri z z (tri z z (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x
    y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x x (tri x x y))) (tie_back tie_refl
    tie_meet (tie_N23_x (tri x x x) x x y))))) (tie_N12_y (tri x x x) (tri x x x) y y)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x x y y) (tie_trans tie_refl tie_meet
    (tie_N23_x x x y y) (tie_back tie_refl tie_meet (tie_F_zxxx y))))) (tie_N23_x (tri x x x) z (tri x x y) y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_x x x y y) (tie_back tie_refl tie_meet (tie_F_zxxx y)))) (tie_N12_x x x z (tri z x (tri x x
    y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x (tri x x z) x (tri x x y))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri x x z) x (tri x x y))) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_trans tie_refl tie_meet (t_xxxzz_yxxxz tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    tie_pbB_y) (tie_back tie_refl tie_meet (tie_N23_x y x x z))))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y (tri x x x) x (tri x x y)) (tie_N23_z y (tri x x x) x
    (tri x x y))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_F_zxxx y)) (tie_N23_x y x x (tri x
    x (tri x y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (t_xxxxxyy_xxzzxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx tie_pbB_y) (tie_back tie_refl tie_meet (tie_N23_z x x z (tri x x x))))) (tie_back tie_refl
    tie_meet (tie_N23_x y x (tri x z z) (tri x x x)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (t_xxxzz_yyxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_F_zyyy tie_F_yzzz tie_pbB_y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y (tri y y
    (tri x x x)) x x)) (tie_back tie_refl tie_meet (tie_N12_x y (tri y y (tri x x x)) x x))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x x x) x)
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x y x x x)) (t_yyyxxxx_zyyyxxx tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbF_x tie_pbB_y))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y (tri x x x))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x z (tri y y y) x x)) (tie_back tie_refl tie_meet (tie_N12_x z (tri y y y) x
    x)))))) (tie_N12_x (tri z (tri y y y) x) x x x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z y y x)) (cB_y tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y z))) (tie_N23_x (tri (tri z z y) y y) x x x))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_y z z y y)) (tie_N12_y z
    (tri z y y) x (tri x x x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (cB_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y z) (tie_N12_y z z y
    y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z (tri z (tri z y y) y) x x))
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y z (tri z y y)
    x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (cB_y tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y z) (tie_trans tie_refl tie_meet (tie_N12_y z z y y) (tie_N23_y z z y
    y))))) (tie_trans tie_refl tie_meet (tie_N23_z z z (tri y y y) x) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z y y x)) (cB_y tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y z)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z z (tri (tri z z y) y y) x)) (tie_N23_y (tri
    z z z) (tri z z y) y x)) (tie_trans tie_refl tie_meet (tie_N23_z (tri z z z) z y (tri y y x)) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z y y x)) (cB_y tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y z)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_z z z z (tri (tri z z y) y y)) (Nesting.at3 tie_refl tie_cong (tie_N12_y z z y y))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z z (tri z z z) (tri z y y) y)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z z (tri z z z) (tri z y y) y)) (tie_back tie_refl tie_meet (tie_N12_y (tri z
    (tri z z z) z) z y y))))))))) (tie_N12_z z (tri z z z) z y)) (tie_trans tie_refl tie_meet (tie_N23_z z (tri z z z)
    z y) (tie_N23_z z z z (tri z z y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxx ~ xyyyyyy` -/
theorem t_xxxxxxx_xyyyyyy  :
    R (tri x x (tri x x (tri x x x)))
      (tri x y (tri y y (tri y y y))) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x x (tri x x x))) (tie_back tie_refl
    tie_meet (tie_N23_x (tri x x x) x x x))))) (tie_N12_x (tri x x x) (tri x x x) y y)) (tie_trans tie_refl tie_meet
    (tie_N12_x x x (tri (tri x x x) x y) y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x x x y) (tie_N23_x x x x y))) (t_xxxxxxy_zzzzzzy
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy
    tie_F_yzzz tie_pbF_x tie_pbB_y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z x z (tri z z (tri z z y)) y)) (tie_back tie_refl tie_meet (tie_N12_z (tri x z z) z (tri z z y)
    y))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_z x z z z)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z (tri x (tri z z z) z) z y y)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x (tri z z z) z z) (tie_N23_z x (tri z z z) z z))
    (tie_trans tie_refl tie_meet (tie_N23_z x z z (tri z z z)) (tie_back tie_refl tie_meet (t_xyyyyyy_xzzzzzz tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    tie_pbF_x tie_pbB_y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxyyyyy ~ xyyyzyy` -/
theorem t_xxyyyyy_xyyyzyy  :
    R (tri x x (tri y y (tri y y y)))
      (tri x y (tri y y (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y x x y (tri y y y))) (tie_back tie_refl tie_meet (tie_N23_y (tri x x y) y y y))))) (tie_trans
    tie_refl tie_meet (tie_N12_y (tri x x y) (tri y y y) y y) (tie_N12_y x x (tri (tri y y y) y y) y))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N12_y y y y y) (tie_N23_y y y y y))) (t_xyyyyyy_xzzzzzz tie_refl tie_meet
    tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x
    tie_pbB_y))) (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z (tri z z z)) y) (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z z z) y) (Nesting.at3 tie_refl
    tie_cong (tie_N23_z z z z y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (t_xxxxxxy_zzzzzzy
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy
    tie_F_yzzz tie_pbF_x tie_pbB_y)) (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x y))))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x x) (tri x x
    y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x x (tri x x x)) x y)) (tie_back
    tie_refl tie_meet (tie_N12_x x (tri x x (tri x x x)) x y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x
    (tri x x x) x) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x x x x x)) (t_xxxxxxx_xyyyyyy
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy
    tie_F_yzzz tie_pbF_x tie_pbB_y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y y (tri y
    y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x y y (tri y y y))) (tie_back tie_refl
    tie_meet (tie_N23_y (tri x y y) y y y)))))) (tie_N12_y (tri x y y) (tri y y y) x y)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (cB_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y
    y)) (tie_back tie_refl tie_meet (tie_N12_y (tri x y y) (tri y z y) y y))))))) (tie_N12_y x y (tri y z y) y))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z y) y) (Nesting.at3 tie_refl tie_cong (tie_N23_z y y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxyyy ~ xyyyz` -/
theorem t_xxyyy_xyyyz  :
    R (tri x x (tri y y y))
      (tri x y (tri y y z)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y y))) (tie_N12_y x
    (tri x y y) y y)) (tie_trans tie_refl tie_meet (tie_N23_y x (tri x y y) y y) (tie_N23_y x x y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (t_xxyyyyy_xyyyzyy tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y) (tie_back
    tie_refl tie_meet (tie_N23_y x y y (tri z y y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_z x (tri y y y) y y)) (tie_back tie_refl tie_meet (tie_N12_z x (tri y y y) y y)))))) (tie_N23_y x y y z))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxyyy ~ xyyyz` -/
theorem k_F_xyyy  :
    R (tri x x (tri y y y))
      (tri x y (tri y y z)) :=
  (t_xxyyy_xyyyz tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xyyy.w ~ yyyz.w` -/
theorem tie_F_xyyy (w : Word) :
    R (tri x y (tri y y w))
      (tri y y (tri y z w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x y y w))) (tie_back tie_refl tie_meet (tie_N23_x x x
    (tri y y y) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (k_F_xyyy tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y))
    (tie_N23_y x x (tri y y z) w)))) (tie_N23_y y y z w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_y in
/-- `yyyxxxy ~ yyyzxxx` -/
theorem t_yyyxxxy_yyyzxxx  :
    R (tri y y (tri y x (tri x x y)))
      (tri y y (tri y z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y x (tri x x y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y x (tri x x
    y))) (tie_back tie_refl tie_meet (tie_N23_x (tri y y y) x x y))))) (tie_trans tie_refl tie_meet (tie_N12_y (tri y
    y y) (tri x x x) y y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x x y y) (tie_trans
    tie_refl tie_meet (tie_N23_x x x y y) (tie_back tie_refl tie_meet (tie_F_zxxx y))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri y y y) z (tri x x y) y)) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_N12_y y y z x)) (tie_back tie_refl tie_meet (tie_N12_x (tri y (tri y y z) x) x
    y y)))))) (tie_N12_x y (tri y y z) x x)) (tie_trans tie_refl tie_meet (tie_N23_x y (tri y y z) x x) (tie_N23_y y y
    z (tri x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_yzzz tie_pbB_y in
/-- `xxxyyyx ~ yxxxyyy` -/
theorem t_xxxyyyx_yxxxyyy  :
    R (tri (tri x x x) y (tri y y x))
      (tri (tri y x x) x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_x x x y (tri y y x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri x x y) y
    x)) (tie_back tie_refl tie_meet (tie_N12_y x (tri x x y) y x))))) (tie_N12_x (tri x (tri x x y) y) y y y))
    (tie_trans tie_refl tie_meet (tie_N12_y x (tri x x y) (tri y x y) y) (tie_trans tie_refl tie_meet (tie_N23_y x
    (tri x x y) (tri y x y) y) (tie_N23_x x x y (tri y (tri y x y) y))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N12_x y y y y)))) (tie_back tie_refl tie_meet (tie_F_zxxx (tri (tri y y x) y y)))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x x (tri (tri y y x) y y))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x z x x (tri (tri y y x) y y))) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N12_x y y y y) (tie_N23_x y y y y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri z x x) x y (tri x y y)))
    (tie_N12_x z x (tri x y y) (tri x y y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_F_zxxx y))) (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri x y y))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x y (tri x y y)) (tie_back tie_refl
    tie_meet (tie_F_zxxx (tri x y y)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_F_yzzz (tri x x (tri x y y)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_x x x y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z (tri x x y)
    y)) (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N23_x z x (tri x y y) y) (Nesting.at3 tie_refl tie_cong (tie_N23_y x x y y))) (tie_trans tie_refl tie_meet
    (tie_F_zxxx (tri y y y)) (tie_back tie_refl tie_meet (tie_N23_x x x y (tri y y y))))))) (tie_back tie_refl
    tie_meet (tie_N23_x y z (tri x x y) (tri y y y))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_F_zxxx y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y (tri x x (tri x y y)) y y))
    (tie_back tie_refl tie_meet (tie_N12_y y (tri x x (tri x y y)) y y)))))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x y x (tri x y y) y)) (tie_N23_y (tri y x x) x y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y in
/-- `xxxzy ~ yxxxy` -/
theorem t_xxxzy_yxxxy  :
    R (tri x x (tri x z y))
      (tri y x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z y))) (tie_trans
    tie_refl tie_meet (tie_N12_y x (tri x x z) y y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N12_z x x y y) (tie_N23_z x x y y))))) (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z y y) y) (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y x z y y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (cB_y tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y x)) (tie_N12_y x y y x)))) (tie_back tie_refl tie_meet
    (tie_N23_x x x (tri y y y) x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x x x (tri y y y) x)) (tie_trans tie_refl tie_meet (tie_N23_y (tri x x x) y y x)
    (t_xxxyyyx_yxxxyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_yzzz
    tie_pbB_y))) (tie_trans tie_refl tie_meet (tie_N12_x y x x (tri y y y)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y y (tri x x x) y y)) (tie_back tie_refl tie_meet (tie_N12_y y (tri x x x) y y)))))))
    (tie_N23_x y x x y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y in
/-- `xxxzzzy ~ yyxxxzy` -/
theorem t_xxxzzzy_yyxxxzy  :
    R (tri x x (tri x z (tri z z y)))
      (tri y y (tri x x (tri x z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z
    y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x (tri x x z) z y)) (tie_back tie_refl
    tie_meet (tie_N12_z x (tri x x z) z y))))) (tie_N12_y (tri x (tri x x z) z) z y y)) (tie_trans tie_refl tie_meet
    (tie_N12_z x (tri x x z) (tri z y y) y) (tie_trans tie_refl tie_meet (tie_N23_z x (tri x x z) (tri z y y) y)
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z z y y))
    (tie_back tie_refl tie_meet (cB_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y
    z))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x x z
    (tri (tri z y y) y x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_y z y y x)) (tie_back
    tie_refl tie_meet (tie_N23_z (tri x x x) z (tri y y y) x)))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y y)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y z z y y)) (tie_back tie_refl tie_meet (cB_y tie_refl tie_meet
    tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y z))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y (tri x x x) (tri z y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x x x (tri z y y) y) (tie_N23_x x x (tri z y y) y)) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x z y
    y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (cB_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N23_y tie_F_zyyy tie_pbB_y x)) (tie_N12_y x y y x)))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri y y y)
    x))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x
    (tri x x (tri y y y)) x x) (tie_N23_x x (tri x x (tri y y y)) x x)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x x x (tri y y y) (tri x x x))) (tie_trans tie_refl tie_meet (tie_N23_y (tri x x x) y y
    (tri x x x)) (tie_N12_x x x y (tri y y (tri x x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y y x x))) (tie_trans tie_refl tie_meet
    (tie_N23_x x x y (tri y (tri y x x) x)) (tie_back tie_refl tie_meet (tie_F_zxxx (tri y (tri y x x) x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x x (tri y (tri y x x) x))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x z x x (tri y (tri y x x) x))) (Nesting.at3 tie_refl
    tie_cong (tie_N23_x y y x x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri z x x) x y (tri x x x)))
    (tie_N12_x z x (tri x y y) (tri x x x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_F_zxxx y))) (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) (tri x x x))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x y (tri x x x)) (tie_back tie_refl
    tie_meet (tie_F_zxxx (tri x x x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_F_yzzz (tri x x (tri x x x)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x z z x (tri x x x)))) (tie_back tie_refl tie_meet (tie_N23_z y z (tri z x x)
    (tri x x x))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_F_yzzz x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z y y (tri z z x) (tri x x x)))
    (tie_N23_z (tri y y z) z x (tri x x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_zxxx x) (tie_back tie_refl
    tie_meet (tie_N23_x x x y x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y y z) z
    (tri x x y) x)) (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y)))) (tie_trans tie_refl tie_meet (tie_N23_x (tri y y
    z) x (tri x y y) x) (tie_trans tie_refl tie_meet (tie_N12_z y y x (tri x (tri x y y) x)) (tie_N23_z y y x (tri x
    (tri x y y) x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_y x x y x)) (tie_trans tie_refl tie_meet
    (tie_F_zxxx (tri y y x)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x y y x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x y y x)) (cB_y tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_y tie_F_zyyy tie_pbB_y x))))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x y y x (tri (tri x z y) y y))) (Nesting.at3 tie_refl tie_cong (tie_N12_y x z
    y y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y (tri y x x) (tri z y y) y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x y (tri y x x) (tri z y y) y)) (tie_back
    tie_refl tie_meet (tie_N12_y (tri y (tri y x x) x) z y y))))))))) (tie_N12_x y (tri y x x) z y)) (tie_trans
    tie_refl tie_meet (tie_N23_x y (tri y x x) z y) (tie_N23_x y y x (tri x z y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxxxzzz ~ xxxzzzy` -/
theorem t_xxxxzzz_xxxzzzy  :
    R (tri x x (tri x x (tri z z z)))
      (tri x x (tri x z (tri z z y))) :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri z z z))) (tie_back tie_refl
    tie_meet (tie_N23_z x (tri x x x) z z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x
    (tri x x x) z z)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x x z) (tie_trans
    tie_refl tie_meet (t_xxxxz_xyxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y) (tie_back tie_refl tie_meet (tie_N23_x x y x x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x (tri y x x) z z) (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N12_x y x x z) (tie_N23_x y x x z)))) (tie_trans tie_refl tie_meet
    (tie_N23_x x y (tri x x z) z) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x x x z z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri (tri x x x) z z))) (Nesting.at3 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x x x z
    z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x z) z)) (Nesting.at2 tie_refl
    tie_cong (t_xxxxz_xyxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y
    x x (tri x x x) z)) (tie_trans tie_refl tie_meet (tie_N23_x (tri x x y) x x z) (tie_N12_y x x x (tri x x z))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z x (tri x y x) (tri x x z))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx x))) (tie_back tie_refl
    tie_meet (tie_N12_x z z (tri x x x) (tri x x z)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N23_x (tri z z x) x x (tri x x z)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (t_xxxxz_xyxxx
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy
    tie_F_yzzz tie_pbB_y)) (tie_back tie_refl tie_meet (tie_N23_x (tri z z x) x y (tri x x x))))) (tie_trans tie_refl
    tie_meet (tie_N12_x z z (tri x x y) (tri x x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_F_zxxx y)) (tie_back tie_refl tie_meet (tie_N12_x z x (tri x y y) (tri x x x))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y (tri z x x) x y (tri x x x))
    (tie_trans tie_refl tie_meet (tie_N12_x z x x (tri y y (tri x x x))) (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x y y x x))))) (tie_trans tie_refl tie_meet (tie_N23_x z x x (tri y (tri y x x) x))
    (tie_trans tie_refl tie_meet (tie_F_zxxx (tri y (tri y x x) x)) (tie_back tie_refl tie_meet (tie_N23_x x x y (tri
    y (tri y x x) x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x x x y (tri y (tri y x x) x))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_x y
    y x x)) (tie_back tie_refl tie_meet (tie_N23_y (tri x x x) y y (tri x x x))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x x x (tri y y y) (tri x x x)) (Nesting.at2 tie_refl tie_cong (t_xxyyy_xyyyz
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy
    tie_F_yzzz tie_pbF_x tie_pbB_y))) (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y z) (tri x x x))
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y z (tri x x
    x)) (tie_back tie_refl tie_meet (t_yyyxxxy_yyyzxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x
    tie_N23_y tie_F_zxxx tie_pbB_y))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (t_xxxzy_yxxxy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbB_y))) (tie_back tie_refl tie_meet (t_xxxzzzy_yyxxxzy tie_refl tie_meet
    tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    tie_pbB_y)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxzzz ~ xzzzy` -/
theorem t_xxzzz_xzzzy  :
    R (tri x x (tri z z z))
      (tri x z (tri z z y)) :=
  (tie_pbF_x (t_xxxxzzz_xxxzzzy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxzzz ~ xzzzy` -/
theorem k_F_xzzz  :
    R (tri x x (tri z z z))
      (tri x z (tri z z y)) :=
  (t_xxzzz_xzzzy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xzzz.w ~ zzzy.w` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w))
      (tri z z (tri z y w)) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z x z z w))) (tie_back tie_refl tie_meet (tie_N23_x x x
    (tri z z z) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (k_F_xzzz tie_refl tie_meet tie_cong
    tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y))
    (tie_N23_z x x (tri z z y) w)))) (tie_N23_z z z y w))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxx ~ xyyyyyy` -/
theorem k_sqF_x_y  :
    R (tri x x (tri x x (tri x x x)))
      (tri x y (tri y y (tri y y y))) :=
  (t_xxxxxxx_xyyyyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx
    tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxx.w ~ yyyyyy.w` -/
theorem sqF_x_y (w : Word) :
    R (tri x x (tri x x (tri x x w)))
      (tri y y (tri y y (tri y y w))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x x x x w))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x x) w)))) (tie_back tie_refl tie_meet
    (tie_N23_x x x (tri x x (tri x x x)) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (k_sqF_x_y
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy
    tie_F_yzzz tie_pbF_x tie_pbB_y)) (tie_N23_y x x (tri y y (tri y y y)) w)))) (tie_trans tie_refl tie_meet
    (tie_N23_y y y (tri y y y) w) (Nesting.at3 tie_refl tie_cong (tie_N23_y y y y w))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- the cancellation in front along `yy` -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (sqF_x_y tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y u)
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong h1)) (tie_back tie_refl
    tie_meet (sqF_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y v)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxx ~ xzzzzzz` -/
theorem k_sqF_x_z  :
    R (tri x x (tri x x (tri x x x)))
      (tri x z (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (t_xxxxxxx_xyyyyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y) (t_xyyyyyy_xzzzzzz tie_refl tie_meet
    tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x
    tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxx.w ~ zzzzzz.w` -/
theorem sqF_x_z (w : Word) :
    R (tri x x (tri x x (tri x x w)))
      (tri z z (tri z z (tri z z w))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x x x x w))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x x) w)))) (tie_back tie_refl tie_meet
    (tie_N23_x x x (tri x x (tri x x x)) w))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (k_sqF_x_z
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy
    tie_F_yzzz tie_pbF_x tie_pbB_y)) (tie_N23_z x x (tri z z (tri z z z)) w)))) (tie_trans tie_refl tie_meet
    (tie_N23_z z z (tri z z z) w) (Nesting.at3 tie_refl tie_cong (tie_N23_z z z z w))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- the cancellation in front along `zz` -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (sqF_x_z tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y u)
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong h1)) (tie_back tie_refl
    tie_meet (sqF_x_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y v)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `xxxxxxy ~ yyyyyyy` -/
theorem t_xxxxxxy_yyyyyyy  :
    R (tri x x (tri x x (tri x x y)))
      (tri y y (tri y y (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (t_xxxxxxy_zzzzzzy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y
    tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z z z z y))) (tie_back tie_refl
    tie_meet (tie_N23_z z z (tri z z z) y))))) (tie_back tie_refl tie_meet (tie_N23_z x x (tri z z (tri z z z)) y)))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (t_xyyyyyy_xzzzzzz
    tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy
    tie_F_yzzz tie_pbF_x tie_pbB_y))) (tie_N23_y x x (tri y y (tri y y y)) y)))) (tie_trans tie_refl tie_meet
    (tie_N23_y y y (tri y y y) y) (Nesting.at3 tie_refl tie_cong (tie_N23_y y y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `yyyyyyy ~ xxxxxxy` -/
theorem k_sqB_y_x  :
    R (tri y y (tri y y (tri y y y)))
      (tri x x (tri x x (tri x x y))) :=
  (tie_back tie_refl tie_meet (t_xxxxxxy_yyyyyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `.wyyyyyy ~ .wxxxxxx` -/
theorem sqB_y_x (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w x x) x x) x x) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_y (tri (tri w y y) y y) y y y) (tie_N12_y (tri w y y) y (tri y y y) y)) (tie_trans
    tie_refl tie_meet (tie_N12_y w y (tri y y (tri y y y)) y) (Nesting.at2 tie_refl tie_cong (k_sqB_y_x tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    tie_pbF_x tie_pbB_y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x w x (tri x x (tri x x y)) y)) (tie_back tie_refl tie_meet (tie_N12_x (tri w x x) x (tri x x y) y)))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_x w x x x)) (tie_back tie_refl tie_meet
    (tie_N12_x (tri w (tri x x x) x) x y y)))))) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_x
    w x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- the cancellation behind along `xx` -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (sqB_y_x tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y u)
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong h1)) (tie_back tie_refl
    tie_meet (sqB_y_x tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y v)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `yyyyyyy ~ zzzzzzy` -/
theorem k_sqB_y_z  :
    R (tri y y (tri y y (tri y y y)))
      (tri z z (tri z z (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (t_xxxxxxy_yyyyyyy tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y))
    (t_xxxxxxy_zzzzzzy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- `.wyyyyyy ~ .wzzzzzz` -/
theorem sqB_y_z (w : Word) :
    R (tri (tri (tri w y y) y y) y y)
      (tri (tri (tri w z z) z z) z z) :=
  (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_y (tri (tri w y y) y y) y y y) (tie_N12_y (tri w y y) y (tri y y y) y)) (tie_trans
    tie_refl tie_meet (tie_N12_y w y (tri y y (tri y y y)) y) (Nesting.at2 tie_refl tie_cong (k_sqB_y_z tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    tie_pbF_x tie_pbB_y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z w z (tri z z (tri z z y)) y)) (tie_back tie_refl tie_meet (tie_N12_z (tri w z z) z (tri z z y) y)))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_z w z z z)) (tie_back tie_refl tie_meet
    (tie_N12_z (tri w (tri z z z) z) z y y)))))) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_z
    w z z z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y in
/-- the cancellation behind along `zz` -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (sqB_y_z tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y u)
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong h1)) (tie_back tie_refl
    tie_meet (sqB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbB_y v)))))))

end
end FromTwelve

/-! ## The twelve rules, at three typings, give the others -/

namespace Twelve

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
/-- reflexivity: the nesting `[x [x x x] w] ~ [x x [x x w]]` read twice at the cancellation with the meet gives
`[x x w] ~ [x x w]`, and that read twice gives `w ~ w` -/
theorem tie_refl (w : Word) : R w w :=
  tie_pmF_x (tie_pmF_x (tie_N23_x x x x w) (tie_N23_x x x x w)) (tie_pmF_x (tie_N23_x x x x w) (tie_N23_x x x x w))

include tie_cong tie_N23_x tie_pmF_x in
/-- the Euclidean rule: both ties put behind `xx`, then the cancellation with the meet along `xx` -/
theorem tie_meet {s a c : Word} (h1 : R s a) (h2 : R s c) : R a c :=
  tie_pmF_x (Nesting.at3 (tie_refl tie_N23_x tie_pmF_x) tie_cong h1) (Nesting.at3 (tie_refl tie_N23_x tie_pmF_x) tie_cong h2)

include tie_N23_x tie_pmF_x in
/-- the cancellation in front along `xx`: that with the meet, at `[x x u]` itself -/
theorem tie_pbF_x {u v : Word} (h1 : R (tri x x u) (tri x x v)) : R u v :=
  tie_pmF_x (tie_refl tie_N23_x tie_pmF_x (tri x x u)) h1

include tie_N23_x tie_pmF_x tie_pmB_y in
/-- the cancellation behind along `yy`: that with the meet, at `[u y y]` itself -/
theorem tie_pbB_y {u v : Word} (h1 : R (tri u y y) (tri v y y)) : R u v :=
  tie_pmB_y (tie_refl tie_N23_x tie_pmF_x (tri u y y)) h1

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `yxxx.w ~ xxxz.w` -/
theorem tie_F_yxxx (w : Word) :
    R (tri y x (tri x x w))
      (tri x x (tri x z w)) :=
  FromTwelve.tie_F_yxxx (R := R) (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x
    tie_pmF_x) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    (tie_pbF_x (R := R) tie_N23_x tie_pmF_x) (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y) w

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xyyy.w ~ yyyz.w` -/
theorem tie_F_xyyy (w : Word) :
    R (tri x y (tri y y w))
      (tri y y (tri y z w)) :=
  FromTwelve.tie_F_xyyy (R := R) (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x
    tie_pmF_x) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    (tie_pbF_x (R := R) tie_N23_x tie_pmF_x) (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y) w

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- `xzzz.w ~ zzzy.w` -/
theorem tie_F_xzzz (w : Word) :
    R (tri x z (tri z z w))
      (tri z z (tri z y w)) :=
  FromTwelve.tie_F_xzzz (R := R) (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x
    tie_pmF_x) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    (tie_pbF_x (R := R) tie_N23_x tie_pmF_x) (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y) w

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the cancellation in front along `yy` -/
theorem tie_pbF_y {u v : Word} (h1 : R (tri y y u) (tri y y v)) :
    R u v :=
  FromTwelve.tie_pbF_y (R := R) (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x
    tie_pmF_x) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    (tie_pbF_x (R := R) tie_N23_x tie_pmF_x) (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y) h1

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the cancellation in front along `zz` -/
theorem tie_pbF_z {u v : Word} (h1 : R (tri z z u) (tri z z v)) :
    R u v :=
  FromTwelve.tie_pbF_z (R := R) (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x
    tie_pmF_x) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    (tie_pbF_x (R := R) tie_N23_x tie_pmF_x) (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y) h1

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the cancellation behind along `xx` -/
theorem tie_pbB_x {u v : Word} (h1 : R (tri u x x) (tri v x x)) :
    R u v :=
  FromTwelve.tie_pbB_x (R := R) (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x
    tie_pmF_x) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    (tie_pbF_x (R := R) tie_N23_x tie_pmF_x) (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y) h1

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- the cancellation behind along `zz` -/
theorem tie_pbB_z {u v : Word} (h1 : R (tri u z z) (tri v z z)) :
    R u v :=
  FromTwelve.tie_pbB_z (R := R) (tie_refl (R := R) tie_N23_x tie_pmF_x) (tie_meet (R := R) tie_cong tie_N23_x
    tie_pmF_x) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz
    (tie_pbF_x (R := R) tie_N23_x tie_pmF_x) (tie_pbB_y (R := R) tie_N23_x tie_pmF_x tie_pmB_y) h1

end
end Twelve

/-! ## The rules of the twelve that the law does not write -/

namespace Law

section
variable {x y : Word} {R : Word → Word → Prop}
  (tie_meet : ∀ {s a c : Word}, R s a → R s c → R a c)
  (tie_pbF_x : ∀ {u v : Word}, R (tri x x u) (tri x x v) → R u v)
  (tie_pbB_y : ∀ {u v : Word}, R (tri u y y) (tri v y y) → R u v)

include tie_meet tie_pbF_x in
/-- the cancellation in front along `xx`, with the Euclidean rule in it -/
theorem tie_pmF_x {s u v : Word} (h1 : R s (tri x x u)) (h2 : R s (tri x x v)) : R u v := tie_pbF_x (tie_meet h1 h2)

include tie_meet tie_pbB_y in
/-- the cancellation behind along `yy`, with the Euclidean rule in it -/
theorem tie_pmB_y {s u v : Word} (h1 : R s (tri u y y)) (h2 : R s (tri v y y)) : R u v := tie_pbB_y (tie_meet h1 h2)

end
end Law

/-! ## Three typings in a row give the next -/

namespace Typings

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
/-- typings 1, 2, 3 with their base: the clause of typing 4 -/
theorem next_1 (w : Word) :
    R (tri y x (tri x x w)) (tri x x (tri x z w)) :=
  Twelve.tie_F_yxxx (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y w

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y in
/-- typings 1, 2, 3 with their base: the cancellation behind along `zz` of the next base -/
theorem baseB_1 {s u v : Word} (h1 : R s (tri u z z)) (h2 : R s (tri v z z)) :
    R u v :=
  Twelve.tie_pbB_z (x := x) (y := y) (z := z) (R := R) tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_y (Twelve.tie_meet (x := x) (R := R) tie_cong
    tie_N23_x tie_pmF_x h1 h2)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_z in
/-- typings 2, 3, 4 with their base: the clause of typing 5 -/
theorem next_2 (w : Word) :
    R (tri x y (tri y y w)) (tri y y (tri y z w)) :=
  Twelve.tie_F_xzzz (x := x) (y := z) (z := y) (R := R) tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z
    tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_zyyy tie_pmF_x tie_pmB_z w

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_z in
/-- typings 2, 3, 4 with their base: the cancellation in front along `zz` of the next base -/
theorem baseF_2 {s u v : Word} (h1 : R s (tri z z u)) (h2 : R s (tri z z v)) :
    R u v :=
  Twelve.tie_pbF_y (x := x) (y := z) (z := y) (R := R) tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z
    tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_zyyy tie_pmF_x tie_pmB_z (Twelve.tie_meet (x := x) (R := R) tie_cong
    tie_N23_x tie_pmF_x h1 h2)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pmF_x tie_pmB_z in
/-- typings 2, 3, 4 with their base: the cancellation behind along `xx` of the next base -/
theorem baseB_2 {s u v : Word} (h1 : R s (tri u x x)) (h2 : R s (tri v x x)) :
    R u v :=
  Twelve.tie_pbB_x (x := x) (y := z) (z := y) (R := R) tie_cong tie_N12_x tie_N12_z tie_N12_y tie_N23_x tie_N23_z
    tie_N23_y tie_F_yxxx tie_F_yzzz tie_F_zyyy tie_pmF_x tie_pmB_z (Twelve.tie_meet (x := x) (R := R) tie_cong
    tie_N23_x tie_pmF_x h1 h2)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pmF_z tie_pmB_x in
/-- typings 3, 4, 5 with their base: the clause of typing 6 -/
theorem next_3 (w : Word) :
    R (tri x z (tri z z w)) (tri z z (tri z y w)) :=
  Twelve.tie_F_yxxx (x := z) (y := x) (z := y) (R := R) tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x
    tie_N23_y tie_F_yzzz tie_F_yxxx tie_F_xyyy tie_pmF_z tie_pmB_x w

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pmF_z tie_pmB_x in
/-- typings 3, 4, 5 with their base: the cancellation behind along `yy` of the next base -/
theorem baseB_3 {s u v : Word} (h1 : R s (tri u y y)) (h2 : R s (tri v y y)) :
    R u v :=
  Twelve.tie_pbB_z (x := z) (y := x) (z := y) (R := R) tie_cong tie_N12_z tie_N12_x tie_N12_y tie_N23_z tie_N23_x
    tie_N23_y tie_F_yzzz tie_F_yxxx tie_F_xyyy tie_pmF_z tie_pmB_x (Twelve.tie_meet (x := z) (R := R) tie_cong
    tie_N23_z tie_pmF_z h1 h2)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pmF_z tie_pmB_y in
/-- typings 4, 5, 6 with their base: the clause of typing 1 -/
theorem next_4 (w : Word) :
    R (tri z x (tri x x w)) (tri x x (tri x y w)) :=
  Twelve.tie_F_xzzz (x := z) (y := y) (z := x) (R := R) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y
    tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_yxxx tie_pmF_z tie_pmB_y w

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pmF_z tie_pmB_y in
/-- typings 4, 5, 6 with their base: the cancellation in front along `yy` of the next base -/
theorem baseF_4 {s u v : Word} (h1 : R s (tri y y u)) (h2 : R s (tri y y v)) :
    R u v :=
  Twelve.tie_pbF_y (x := z) (y := y) (z := x) (R := R) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y
    tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_yxxx tie_pmF_z tie_pmB_y (Twelve.tie_meet (x := z) (R := R) tie_cong
    tie_N23_z tie_pmF_z h1 h2)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_xzzz tie_pmF_z tie_pmB_y in
/-- typings 4, 5, 6 with their base: the cancellation behind along `zz` of the next base -/
theorem baseB_4 {s u v : Word} (h1 : R s (tri u z z)) (h2 : R s (tri v z z)) :
    R u v :=
  Twelve.tie_pbB_x (x := z) (y := y) (z := x) (R := R) tie_cong tie_N12_z tie_N12_y tie_N12_x tie_N23_z tie_N23_y
    tie_N23_x tie_F_xzzz tie_F_xyyy tie_F_yxxx tie_pmF_z tie_pmB_y (Twelve.tie_meet (x := z) (R := R) tie_cong
    tie_N23_z tie_pmF_z h1 h2)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pmF_y tie_pmB_z in
/-- typings 5, 6, 1 with their base: the clause of typing 2 -/
theorem next_5 (w : Word) :
    R (tri z y (tri y y w)) (tri y y (tri y x w)) :=
  Twelve.tie_F_yxxx (x := y) (y := z) (z := x) (R := R) tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z
    tie_N23_x tie_F_xyyy tie_F_xzzz tie_F_zxxx tie_pmF_y tie_pmB_z w

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pmF_y tie_pmB_z in
/-- typings 5, 6, 1 with their base: the cancellation behind along `xx` of the next base -/
theorem baseB_5 {s u v : Word} (h1 : R s (tri u x x)) (h2 : R s (tri v x x)) :
    R u v :=
  Twelve.tie_pbB_z (x := y) (y := z) (z := x) (R := R) tie_cong tie_N12_y tie_N12_z tie_N12_x tie_N23_y tie_N23_z
    tie_N23_x tie_F_xyyy tie_F_xzzz tie_F_zxxx tie_pmF_y tie_pmB_z (Twelve.tie_meet (x := y) (R := R) tie_cong
    tie_N23_y tie_pmF_y h1 h2)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pmF_y tie_pmB_x in
/-- typings 6, 1, 2 with their base: the clause of typing 3 -/
theorem next_6 (w : Word) :
    R (tri y z (tri z z w)) (tri z z (tri z x w)) :=
  Twelve.tie_F_xzzz (x := y) (y := x) (z := z) (R := R) tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x
    tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_xzzz tie_pmF_y tie_pmB_x w

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pmF_y tie_pmB_x in
/-- typings 6, 1, 2 with their base: the cancellation in front along `xx` of the next base -/
theorem baseF_6 {s u v : Word} (h1 : R s (tri x x u)) (h2 : R s (tri x x v)) :
    R u v :=
  Twelve.tie_pbF_y (x := y) (y := x) (z := z) (R := R) tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x
    tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_xzzz tie_pmF_y tie_pmB_x (Twelve.tie_meet (x := y) (R := R) tie_cong
    tie_N23_y tie_pmF_y h1 h2)

include tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pmF_y tie_pmB_x in
/-- typings 6, 1, 2 with their base: the cancellation behind along `yy` of the next base -/
theorem baseB_6 {s u v : Word} (h1 : R s (tri u y y)) (h2 : R s (tri v y y)) :
    R u v :=
  Twelve.tie_pbB_x (x := y) (y := x) (z := z) (R := R) tie_cong tie_N12_y tie_N12_x tie_N12_z tie_N23_y tie_N23_x
    tie_N23_z tie_F_zyyy tie_F_zxxx tie_F_xzzz tie_pmF_y tie_pmB_x (Twelve.tie_meet (x := y) (R := R) tie_cong
    tie_N23_y tie_pmF_y h1 h2)

end
end Typings

end Listings
end Tristar3
