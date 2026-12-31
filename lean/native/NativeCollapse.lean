module

prelude
public import NativeNesting

/-!
# Two letters tied from the tie of two words

Each theorem but the first two takes one premise, the tie of two words, and concludes, from the cube law's own rules, a
tie of two different letters. In the names, `P` is `x^6`, `T` is `xxxyyy` and `T'` is `yyyxxx`.

* The first two are steps that the pairs of the next item share: the tie of two cubes gives two letters, with any
  two words behind them (`letters_of_cubes`), and the tie of two powers of nine gives the tie of the two cubes
  (`cubes_of_nine`).
* The pairs of words of the sixth-power and square classes (`collapse_P_T`, `collapse_P2_TT` and their kin), each pair with
  one more letter where its count is even. The law, the squares and the pulls leave the tie of two cubes, or a pair of
  seven letters that gives it.
* The words of three letters: pairs of a word of `xxy`, `yyz`, ... and one of `yyx`, `zzy`, ... whose alternating sums
  differ.
-/

public section

namespace Tristar3

variable {Word : Type} {tri : Word → Word → Word → Word}
section apart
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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_y in
/-- `xxx ~ yyy` ties `y a b` and `z a b`, at every two words `a` and `b`: `yyy.y w` is `y.xxx.w`, the law turns it into
`xxx.z w`, which is `yyy.z w`, and the pull takes `yy` off in front, at `w = a` and then with `b` behind -/
theorem letters_of_cubes (h : R (tri x x x) (tri y y y)) (a b : Word) :
    R (tri y a b) (tri z a b) :=
  (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y a b))
    (Nesting.at2 tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y a)) (Nesting.at2
    tie_refl tie_cong (tie_back tie_refl tie_meet h))) (tie_N23_x y x x a)) (tie_trans tie_refl tie_meet (tie_F_yxxx a)
    (tie_back tie_refl tie_meet (tie_N23_x x x z a)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_x x x z a)) (Nesting.at1 tie_refl tie_cong h)) (tie_trans tie_refl tie_meet
    (tie_N12_y y y z a) (tie_N23_y y y z a))))))) (tie_N23_z y y a b)))

include tie_refl tie_meet tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_x in
/-- `x^9 ~ y^9` gives `xxx ~ yyy` where `yyy.x^6 ~ yyy.y^6`: the pull takes `xx` off behind three times -/
theorem cubes_of_nine (s : R (tri (tri (tri (tri y y y) x x) x x) x x) (tri (tri (tri (tri y y y) y y) y y) y y))
    (h : R (tri x x (tri x x (tri x x (tri x x x)))) (tri y y (tri y y (tri y y (tri y y y))))) :
    R (tri x x x) (tri y y y) :=
  (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri (tri x x x) x x) x x x) (tie_N23_x (tri (tri x x x) x x) x x
    x)) (tie_trans tie_refl tie_meet (tie_N12_x (tri x x x) x x (tri x x x)) (tie_N23_x (tri x x x) x x (tri x x x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x x (tri x x (tri x x x))) (tie_N23_x x x x
    (tri x x (tri x x x)))) h)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y y y y (tri y y (tri y y y)))) (tie_back tie_refl tie_meet (tie_N12_y y y y
    (tri y y (tri y y y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri y y y) y y (tri y
    y y))) (tie_back tie_refl tie_meet (tie_N12_y (tri y y y) y y (tri y y y))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri (tri y y y) y y) y y y)) (tie_back tie_refl
    tie_meet (tie_N12_y (tri (tri y y y) y y) y y y))) (tie_back tie_refl tie_meet s)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbF_y
  tie_pbB_x in
/-- `x x^6 ~ x xxxyyy` ties `y` and `z`: the pull in front leaves `xxx ~ yyy`, and `letters_of_cubes` does the rest -/
theorem collapse_P_T (h : R (tri x x (tri x x (tri x x x)))
    (tri x x (tri x x (tri y y y)))) :
    R y z :=
  (tie_pbB_x (letters_of_cubes tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx
    tie_pbF_y (tie_pbF_x (tie_pbF_x h)) x x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_y tie_pbB_x in
/-- `x^6 x ~ yyyxxx x` ties `y` and `z`: the pull behind leaves `xxx ~ yyy`, and `letters_of_cubes` does the rest -/
theorem collapse_P_T' (h : R (tri x x (tri x x (tri x x x)))
    (tri y y (tri y x (tri x x x)))) :
    R y z :=
  (tie_pbB_x (letters_of_cubes tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx
    tie_pbF_y (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri x x x) x x x) (tie_N23_x (tri x x x) x x x)) (tie_N12_x x x x
    (tri x x x))) (tie_trans tie_refl tie_meet (tie_N23_x x x x (tri x x x)) h)) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x x))) (tie_back tie_refl tie_meet (tie_N12_y
    y y x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x (tri y y y) x x x))
    (tie_back tie_refl tie_meet (tie_N12_x (tri y y y) x x x))))))) x x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz
  tie_pbF_y tie_pbB_x in
/-- `xxxyyy x ~ yyyxxx x` ties `y` and `x`: the law turns `zzz.xxxx` into `xxxyyyx`, so `zzz ~ yyy`, and `letters_of_cubes`
at the letters `z` `y` `x` does the rest -/
theorem collapse_T_T' (h : R (tri x x (tri x y (tri y y x)))
    (tri y y (tri y x (tri x x x)))) :
    R y x :=
  (tie_pbB_x (letters_of_cubes (x := z) (y := y) (z := x) tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z
    tie_N23_y tie_N23_x tie_F_yzzz tie_pbF_y (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri z z z) x x x) (tie_N23_x (tri z z
    z) x x x)) (tie_trans tie_refl tie_meet (tie_N12_z z z x (tri x x x)) (tie_N23_z z z x (tri x x x)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_F_zxxx x) (tie_back tie_refl tie_meet (tie_N23_x x x y x)))) (tie_back tie_refl tie_meet (tie_N23_x z z (tri x
    x y) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y)) (tie_N23_x z x (tri x y y)
    x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_N23_y x x y x)) (tie_F_zxxx (tri y y x))) (tie_trans tie_refl tie_meet h (tie_back tie_refl tie_meet
    (tie_N23_y y y x (tri x x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y y y x (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x (tri y y y) x x x))) (tie_back
    tie_refl tie_meet (tie_N12_x (tri y y y) x x x))))))) x x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy
  tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_z in
/-- `x^9 ~ y^9` ties `y` and `z`: the squares behind `yyy` give `xxx ~ yyy` (`cubes_of_nine`), and `letters_of_cubes` does
the rest -/
theorem collapse_x9_y9 (h : R (tri x x (tri x x (tri x x (tri x x x))))
    (tri y y (tri y y (tri y y (tri y y y))))) :
    R y z :=
  (tie_pbB_x (letters_of_cubes tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx
    tie_pbF_y (cubes_of_nine tie_refl tie_meet tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_x (tie_SB_x_y tie_refl
    tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz
    tie_pbB_z (tri y y y)) h) x x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `x^9 ~ z^9` ties `z` and `y`: the squares behind `zzz`, from `x` to `y` and from `y` to `z`, give `xxx ~ zzz`
(`cubes_of_nine`), and `letters_of_cubes` at the letters `x` `z` `y` does the rest -/
theorem collapse_x9_z9 (h : R (tri x x (tri x x (tri x x (tri x x x))))
    (tri z z (tri z z (tri z z (tri z z z))))) :
    R z y :=
  (tie_pbB_x (letters_of_cubes (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x
    tie_N23_z tie_N23_y tie_F_zxxx tie_pbF_z (cubes_of_nine (x := x) (y := z) tie_refl tie_meet tie_N12_x tie_N12_z
    tie_N23_x tie_N23_z tie_pbB_x (tie_trans tie_refl tie_meet (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x
    tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z (tri z z z))
    (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx
    tie_F_zyyy tie_F_yzzz tie_pbB_x (tri z z z))) h) x x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy
  tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y in
/-- `y^9 ~ z^9` ties `z` and `x`: the squares behind `zzz` give `yyy ~ zzz` (`cubes_of_nine`), and `letters_of_cubes` at the
letters `y` `z` `x` does the rest -/
theorem collapse_y9_z9 (h : R (tri y y (tri y y (tri y y (tri y y y))))
    (tri z z (tri z z (tri z z (tri z z z))))) :
    R z x :=
  (tie_pbB_y (letters_of_cubes (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y
    tie_N23_z tie_N23_x tie_F_zyyy tie_pbF_z (cubes_of_nine (x := y) (y := z) tie_refl tie_meet tie_N12_y tie_N12_z
    tie_N23_y tie_N23_z tie_pbB_y (tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x
    tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x (tri z z z)) h) y y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- `x x^12 ~ x (xxxyyy)^2` ties `z` and `y`: the law and the squares bring the two sides to `xxxxxxxyyyyyy` and
`xxxxzzzyyyyyy`, the pulls take off `yyyyyy` behind, and `collapse_P_T` at the letters `x` `z` `y` does the rest -/
theorem collapse_P2_TT (h : R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x))))))
    (tri x x (tri x x (tri y y (tri y x (tri x x (tri y y y))))))) :
    R z y :=
  (collapse_P_T (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z
    tie_N23_y tie_F_zxxx tie_pbF_x tie_pbF_z tie_pbB_x (tie_pbB_y (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x x x (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x x (tri x x x) x x))))))
    (tie_back tie_refl tie_meet (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z (tri x (tri (tri x x x) x x) x)))) (tie_trans tie_refl
    tie_meet (tie_N12_x (tri (tri x (tri (tri x x x) x x) x) x x) x x x) (tie_N12_x (tri x (tri (tri x x x) x x) x) x
    (tri x x x) x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x (tri (tri x x x) x x) (tri
    x x (tri x x x)) x) (tie_N23_x x (tri (tri x x x) x x) (tri x x (tri x x x)) x)) (tie_trans tie_refl tie_meet
    (tie_N23_x x (tri x x x) x (tri x (tri x x (tri x x x)) x)) (tie_N23_x x x x (tri x x (tri x (tri x x (tri x x x))
    x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3
    tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_x x x (tri x x x) x) (Nesting.at3 tie_refl tie_cong (tie_N23_x x x x x)))))) h) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y
    x (tri x x (tri y y y)))))) (tie_back tie_refl tie_meet (tie_N23_x x x x (tri y (tri y y x) (tri x x (tri y y
    y))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x y (tri y y x) x (tri y y y)))) (tie_back tie_refl tie_meet (tie_N23_y x (tri x x x)
    (tri (tri y y x) x x) (tri y y y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x (tri
    (tri x x x) y (tri (tri y y x) x x)) y y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x
    (tri (tri x x x) y (tri (tri y y x) x x)) y y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x y y x x)) (tie_back tie_refl
    tie_meet (tie_N23_y (tri x x x) y (tri y x x) x))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_F_zyyy x))) (tie_N23_y (tri x x x) z (tri y y x) x)))) (tie_back tie_refl
    tie_meet (tie_N12_z x (tri x x x) (tri y (tri y y x) x) y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y x x) (tie_back tie_refl tie_meet (tie_F_zyyy x)))) (tie_trans
    tie_refl tie_meet (tie_N23_y (tri x (tri x x x) z) z (tri y y x) y) (tie_N12_z x (tri x x x) z (tri y (tri y y x)
    y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_y y y x y) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy y))
    (tie_back tie_refl tie_meet (tie_N23_y z y y y))))) (tie_back tie_refl tie_meet (tie_N23_z x (tri (tri x x x) z z)
    (tri y y y) y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri (tri x x x) z z) (tri
    y y y) y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri x (tri (tri x x x) z z) z) y y
    y)) (Nesting.at1 tie_refl tie_cong (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x (tri x
    x x) z z) (tie_N23_x x x x (tri z z z)))))))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `x^12 x ~ (yyyxxx)^2 x` ties `z` and `y`: the law and the squares behind `zzz` bring the right side to `zzz x^10`, the
pulls leave `xxx ~ zzz`, and `letters_of_cubes` at the letters `x` `z` `y` does the rest -/
theorem collapse_P2_T'T' (h : R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x))))))
    (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x x))))))) :
    R z y :=
  (tie_pbB_x (letters_of_cubes (x := x) (y := z) (z := y) tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x
    tie_N23_z tie_N23_y tie_F_zxxx tie_pbF_z (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x (tri (tri (tri (tri x x x) x x) x x) x x) x x x) (tie_N23_x (tri (tri (tri (tri x x x) x x) x x)
    x x) x x x)) (tie_trans tie_refl tie_meet (tie_N12_x (tri (tri (tri x x x) x x) x x) x x (tri x x x)) (tie_N23_x
    (tri (tri (tri x x x) x x) x x) x x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x (tri (tri x x x) x x) x x (tri x x (tri x x x))) (tie_N23_x (tri (tri x x x) x x) x x (tri x x (tri x x
    x)))) (tie_N12_x (tri x x x) x x (tri x x (tri x x (tri x x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N23_x (tri x x x) x x (tri x x (tri x x (tri x x x)))) (tie_N12_x x x x
    (tri x x (tri x x (tri x x (tri x x x)))))) (tie_trans tie_refl tie_meet (tie_N23_x x x x (tri x x (tri x x (tri x x
    (tri x x x))))) h)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_zyyy (tri x x (tri y y (tri y x (tri x x x)))))) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x y y x (tri y y (tri y x (tri x x x))))))) (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x x) (tri y y
    (tri y x (tri x x x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy x))) (tie_N23_y
    z z (tri y y x) (tri y y (tri y x (tri x x x))))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_N23_y y y x (tri y y (tri y x (tri x x x)))) (tie_back tie_refl tie_meet
    (tie_F_zyyy (tri y y (tri y x (tri x x x))))))) (tie_back tie_refl tie_meet (tie_N23_z z z y (tri y y (tri y y (tri
    y x (tri x x x)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z z z y (tri y y (tri y y (tri y x (tri x x x)))))) (tie_back tie_refl tie_meet (tie_N23_y (tri z z z) y y
    (tri y y (tri y x (tri x x x)))))) (tie_back tie_refl tie_meet (tie_N12_y (tri z z z) y y (tri y y (tri y x (tri x x
    x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y (tri (tri z z z) y y) y y (tri y x (tri x x x)))) (tie_back tie_refl tie_meet (tie_N12_y (tri
    (tri z z z) y y) y y (tri y x (tri x x x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y
    (tri (tri (tri z z z) y y) y y) y x (tri x x x))) (tie_back tie_refl tie_meet (tie_N12_y (tri (tri (tri z z z) y y)
    y y) y x (tri x x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x (tri (tri (tri (tri z z z) y y) y y) y y) x x x)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z
    tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z (tri z z z))))) (tie_back tie_refl tie_meet (tie_N12_x (tri (tri (tri
    (tri z z z) x x) x x) x x) x x x))))))))))) x x))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy
  tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- `(xxxyyy)^2 x ~ (yyyxxx)^2 x` ties `z` and `x`: the law and the squares bring the two sides to `x^9 zzz x` and
`x^9 yyy x`, the pulls leave `yyy ~ zzz`, and `letters_of_cubes` at the letters `y` `z` `x` does the rest -/
theorem collapse_TT_T'T' (h : R (tri x x (tri x y (tri y y (tri x x (tri x y (tri y y x))))))
    (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x x))))))) :
    R z x :=
  (tie_pbB_x (letters_of_cubes (x := y) (y := z) (z := x) tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y
    tie_N23_z tie_N23_x tie_F_zyyy tie_pbF_z (tie_pbB_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_y y y x x)) (tie_back tie_refl
    tie_meet (tie_N23_y x x (tri y y x) x))) (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_pbF_x
    (tie_pbF_x (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x z (tri z z
    x)))) (tie_back tie_refl tie_meet (tie_N23_x x x (tri x x z) (tri z z x))))) (tie_back tie_refl tie_meet (tie_N23_x
    x x (tri x x (tri x x z)) (tri z z x)))) (Nesting.at2 tie_refl tie_cong (tie_SF_x_y tie_refl tie_meet tie_cong
    tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z z))) (tie_trans tie_refl tie_meet
    (tie_N23_y x y (tri y y (tri y y z)) (tri z z x)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_N23_y y y (tri y y z) (tri z z x)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y z (tri z z x)) (tie_back tie_refl tie_meet (tie_F_xyyy
    (tri z z x)))) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y
    y z x))) (tie_back tie_refl tie_meet (tie_N23_y x y (tri y z z) x)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_xyyy z))) (tie_N23_y x x (tri y
    y z) x)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y z x) (tie_back tie_refl tie_meet
    (tie_F_xyyy x)))))))))))) h) (tie_back tie_refl tie_meet (tie_N23_y y y x (tri x x (tri y y (tri y x (tri x x
    x))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y x (tri
    x x (tri y y (tri y x (tri x x x)))))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y
    y y x (tri x x x)))) (tie_back tie_refl tie_meet (tie_N23_y x x (tri y y x) (tri x x x)))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_xyyy x)) (tie_N23_y x y (tri y z x) (tri x x x)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N23_z y y x (tri x x x)))
    (tie_F_xyyy (tri z x (tri x x x)))) (tie_back tie_refl tie_meet (tie_N23_y y y z (tri z x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_N23_y (tri y y y) x (tri y y z) (tri z x (tri x x x)))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_xyyy z))
    (tie_back tie_refl tie_meet (tie_N12_y (tri y y y) y (tri y z z) (tri z x (tri x x x))))) (tie_back tie_refl
    tie_meet (tie_N12_z (tri (tri y y y) y y) y z (tri z x (tri x x x))))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y
    (tri y y y) y y z) (tie_N23_y (tri y y y) y y z)) (tie_N12_y y y y (tri y y z))) (tie_trans tie_refl tie_meet
    (tie_N23_y y y y (tri y y z)) (tie_back tie_refl tie_meet (tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y
    tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z z))))) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_F_zxxx x) (tie_back tie_refl tie_meet (tie_N23_x x x y x))))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x (tri x x (tri x x (tri x x z))) z (tri x x y) x)) (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y)))
    (tie_N23_x (tri x x (tri x x (tri x x z))) x (tri x y y) x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x z))) (tie_back tie_refl
    tie_meet (tie_N23_x x (tri x x x) x z)))) (tie_N12_z x (tri (tri x x x) x x) x (tri x (tri x y y) x)))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_N23_y x x y x)) (tie_N23_z x (tri (tri x x x) x x) x (tri x x (tri y y x)))) (Nesting.at3 tie_refl tie_cong
    (tie_F_zxxx (tri y y x)))) (tie_trans tie_refl tie_meet (tie_N23_x x (tri x x x) x (tri x x (tri x y (tri y y x))))
    (tie_N23_x x x x (tri x x (tri x x (tri x y (tri y y x)))))))))))))))) (tie_trans tie_refl tie_meet (tie_N23_z x x
    (tri z z x) x) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_z z z x x))))))) x x))

end apart

section words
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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yyx` ties `x` and `y` -/
theorem collapse_xxy_yyx (h : R (tri x x y) (tri y y x)) :
    R x
      y :=
  (tie_pbB_x (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x y y) (tie_N23_x x x y
    y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_trans tie_refl tie_meet
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x x y))) (tie_N12_y z
    (tri x x x) x x)) (tie_trans tie_refl tie_meet (tie_N23_y z (tri x x x) x x) (tie_back tie_refl tie_meet
    (tie_N12_x z x x (tri y x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x y y) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_N23_y y y x y))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_F_zyyy y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y y))
    (tie_back tie_refl tie_meet (tie_N12_y z y y y))))))) (tie_back tie_refl tie_meet (tie_N23_z (tri z x x) x y y)))
    (tie_trans tie_refl tie_meet (tie_N12_x z x (tri x z y) y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y x x y)) (tie_back tie_refl tie_meet
    (tie_N12_x y x x y)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_y (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x y y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong h) (tie_N23_y y y x y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y y)) (tie_back tie_refl tie_meet
    (tie_N12_y z y y y))))))) (tie_trans tie_refl tie_meet (tie_N12_y z y x y) (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet h))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x z x y y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_x (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (tie_N23_x z x x
    x) (tie_F_zxxx x))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y x)) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_back tie_refl tie_meet (tie_N12_y x y x x)))))))
    (tie_N12_y x y y y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y y y) (tie_F_xyyy
    y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z y)) (tie_back tie_refl tie_meet
    (tie_N12_y y y z y)))))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z z (tri y y y) y y)) (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_y z y y z) (tie_trans tie_refl tie_meet (tie_F_zyyy z) (tie_back tie_refl tie_meet
    (tie_N23_y y y x z)))))) (tie_trans tie_refl tie_meet (tie_N12_z y (tri y y x) y y) (tie_N23_z y (tri y y x) y
    y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl
    tie_meet h)) (Nesting.at3 tie_refl tie_cong (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_y z y y y) (tie_trans tie_refl tie_meet (tie_N23_y z y y y) (tie_F_zyyy y))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y y y x y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet h)) (tie_back tie_refl tie_meet (tie_N12_x y x y y)))))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y y (tri x x y) x x)) (tie_back tie_refl tie_meet (tie_N12_y y (tri
    x x y) x x))))))) (tie_back tie_refl tie_meet (tie_N12_x y x y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yxy` ties `x` and `y` -/
theorem collapse_xxy_yxy (h : R (tri x x y) (tri y x y)) :
    R x
      y :=
  (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_pbB_y (tie_trans tie_refl tie_meet (tie_N12_x x x y y) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong h) (tie_back tie_refl tie_meet (tie_N12_x x y y y)))))) (tie_back tie_refl tie_meet
    (tie_N12_y x x x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ zyz` ties `x` and `y` -/
theorem collapse_xxy_zyz (h : R (tri x x y) (tri z y z)) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbF_x (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x x (tri x x x))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x (tri x x x) x x)) (tie_back tie_refl tie_meet (tie_N12_x x (tri
    x x x) x x))))) (tie_N12_x (tri x (tri x x x) x) x y y)) (tie_trans tie_refl tie_meet (tie_N12_x x (tri x x x)
    (tri x x y) y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong h) (tie_back tie_refl tie_meet (tie_N23_z (tri x x x) x y z))) (tie_trans tie_refl
    tie_meet (tie_N12_x x x (tri x z y) z) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_F_yxxx y))) (tie_N23_x x y (tri x x y) z))))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x x (tri x (tri x x y) z) y)) (Nesting.at1 tie_refl
    tie_cong h)) (tie_trans tie_refl tie_meet (tie_N12_z z y (tri x (tri x x y) z) y) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z (tri x x y)
    z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_zxxx y)) (tie_N23_x y x (tri x y y) z))))
    (tie_back tie_refl tie_meet (tie_N12_x z y (tri x (tri x y y) z) y)))))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N12_y x x y z))) (tie_back tie_refl tie_meet (tie_N12_y (tri z y x) (tri x x y) z y))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x z y (tri x x y) y) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_yxxx y) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z y)) (tie_back tie_refl tie_meet (tie_N12_x x x z y)))))
    (tie_back tie_refl tie_meet (tie_N12_z z (tri x x x) y y))))) (tie_N12_y (tri z (tri x x x) z) y z y))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N23_x z x x z) (tie_F_zxxx z)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x y z)) (tie_back tie_refl tie_meet (tie_N12_x x x y z))))) (tie_N12_z (tri x x x) y (tri y
    y z) y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbF_z (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z z (tri y y z))) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_x z x y (tri y y z))) (tie_back tie_refl tie_meet (tie_N23_y (tri z x x) y y z)))) (tie_N12_z
    (tri z x x) (tri y y y) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y z x) (tie_N23_y y y z x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_F_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x
    y y x)) (tie_back tie_refl tie_meet (tie_N12_y x y y x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y (tri z x x) (tri x y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N12_x z x (tri x y y)
    y)))))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx y)))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) y) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N12_x x x y y)))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y (tri x x
    x) (tri x x x) y y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_x x x (tri x x x) y)
    (tie_N23_x x x (tri x x x) y)))))))))) (tie_N23_x x x x y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz
  tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ zyy` ties `x` and `y` -/
theorem collapse_xxy_zyy (h : R (tri x x y) (tri z y y)) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z z x x))) (tie_N12_x z (tri z x x)
    x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x z x x x) (tie_N23_x z x x x)) (tie_trans tie_refl tie_meet (tie_F_zxxx x) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y x)) (tie_back tie_refl tie_meet (tie_N12_x x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y z (tri x x x) x x)) (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x x y) (tie_F_zxxx y))))))) (tie_trans tie_refl tie_meet
    (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x y y))) (tie_back
    tie_refl tie_meet (tie_N23_x y y (tri x x y) y))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_F_yxxx y) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x
    x z y)) (tie_back tie_refl tie_meet (tie_N12_x x x z y))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z y (tri x x x) y y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x
    x z) (tie_trans tie_refl tie_meet (tie_F_yxxx z) (tie_back tie_refl tie_meet (tie_N23_x x x z z)))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z x (tri x x z) y y) (tie_trans tie_refl tie_meet
    (tie_N23_z x (tri x x z) y y) (tie_back tie_refl tie_meet (tie_N12_x x x z (tri z y y))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z (tri x x x) z y y)) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x y y)
    (tie_trans tie_refl tie_meet (tie_N23_x x x y y) (tie_back tie_refl tie_meet (tie_F_zxxx y)))) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z x
    y y)) (tie_back tie_refl tie_meet (tie_N12_z z x y y))))))) (tie_N12_z z x (tri z z y) y))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xzzz y) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet h))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x y)) (tie_back tie_refl
    tie_meet (tie_N12_x z z x y))))) (tie_back tie_refl tie_meet (tie_N12_x z (tri z z x) y y))) (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z x x) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_back tie_refl tie_meet (tie_N23_z y z z x)))))
    (tie_trans tie_refl tie_meet (tie_N12_x y (tri z z z) y y) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_z z z x y) (tie_trans tie_refl tie_meet (tie_N23_z z z x y) (tie_back tie_refl tie_meet
    (tie_F_yzzz y)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_z y y (tri z z y) y)) (tie_trans tie_refl tie_meet (tie_N23_z (tri y y z) z y y) (Nesting.at3 tie_refl
    tie_cong (tie_back tie_refl tie_meet h)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x
    (tri y y z) z x y)) (tie_trans tie_refl tie_meet (tie_N12_z y y (tri z x x) y) (tie_N23_z y y (tri z x x) y)))))))
    (tie_N23_x z z x y)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_xyyy tie_pbF_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ xxz` ties `x` and `y` -/
theorem collapse_xxy_xxz (h : R (tri x x y) (tri x x z)) :
    R x
      y :=
  (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y y) (tie_trans
    tie_refl tie_meet (tie_N23_y x y y y) (tie_F_xyyy y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y z y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y z y)) (Nesting.at2
    tie_refl tie_cong (tie_pbF_x (tie_back tie_refl tie_meet h))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xxy ~ xzz` ties `x` and `y` -/
theorem collapse_xxy_xzz (h : R (tri x x y) (tri x z z)) :
    R x
      y :=
  (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_x x x z z) (tie_N23_x x x z z)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet h)) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x x x x
    y))) (tie_trans tie_refl tie_meet (tie_N12_y x (tri x x x) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_x x x y x) (tie_trans tie_refl tie_meet (tie_N23_x x x y x) (tie_back tie_refl tie_meet
    (tie_F_zxxx x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x z (tri x x x) x))
    (tie_trans tie_refl tie_meet (tie_N23_x (tri x z x) x x x) (Nesting.at1 tie_refl tie_cong (tie_pbB_y (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_N12_x x z y y)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x (tri z x y) y)) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x x y)) (tie_back tie_refl tie_meet (tie_N12_z x x x
    y)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x (tri x x z) y y)) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x z x) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_back tie_refl tie_meet (tie_N23_x y x x x)))))
    (tie_N12_x y (tri x x x) y y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x x y) (tie_N23_x x x x y))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x z z)) (tie_back tie_refl tie_meet (tie_N12_x x x z z)))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_z y (tri x x x) z y)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_x y x x z) (tie_trans tie_refl tie_meet (tie_F_yxxx z) (tie_back tie_refl tie_meet (tie_N23_x x
    x z z))))))) (tie_trans tie_refl tie_meet (tie_N12_z x (tri x x z) z y) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z x x z z) (tie_N23_z x x z z))) (tie_N23_x x x (tri z z
    z) y)))))) (tie_N23_z x z z y)) (tie_trans tie_refl tie_meet (tie_F_xzzz y) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_z z z y y)) (tie_back tie_refl tie_meet (tie_N12_z z z y y)))))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z x (tri x x x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_x z (tri z z x) x x)) (tie_back tie_refl tie_meet (tie_N12_x z (tri z z x) x
    x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_z z z x x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_back
    tie_refl tie_meet (tie_N23_z y z z x))))) (tie_N12_x y (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_N23_z z z x
    x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z y z z x)) (tie_back tie_refl tie_meet (tie_N12_z y z z x)))))) (tie_back
    tie_refl tie_meet (tie_N12_z y (tri y z z) x x))))))) (tie_back tie_refl tie_meet (tie_N12_z y y z z))))))
    (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y x x y z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x (tri x y y) z)) (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x z x x
    y))) (tie_N12_y z (tri x x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x y x) (tie_N23_x x x y x)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x z x x x)) (tie_back tie_refl tie_meet (tie_N12_x z x x x)))))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N12_x z (tri z x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x z z x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x z (tri x x x)
    z)) (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet h))) (tie_trans tie_refl tie_meet (tie_N12_y x x
    (tri x x x) z) (tie_N23_y x x (tri x x x) z))))) (tie_N23_x y x x z)) (tie_trans tie_refl tie_meet (tie_F_yxxx z)
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyx ~ yyx` ties `x` and `y` -/
theorem collapse_xyx_yyx (h : R (tri x y x) (tri y y x)) :
    R x
      y :=
  (tie_pbF_x (tie_pbB_y (tie_trans tie_refl tie_meet (tie_N12_x x x y y) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_y x x x x) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong h) (tie_back tie_refl tie_meet (tie_N12_y x y x x)))))) (tie_back tie_refl tie_meet
    (tie_N12_y x x y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_zyyy tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyx ~ yxx` ties `x` and `y` -/
theorem collapse_xyx_yxx (h : R (tri x y x) (tri y x x)) :
    R x
      y :=
  (tie_pbF_y (tie_pbF_y (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y y x))) (tie_N12_x y (tri y y y) x x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y x
    x) (tie_N23_y y y x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y x)) (tie_back tie_refl tie_meet (tie_N12_y z y y
    x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y (tri z y y) x x)) (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y z y y) (Nesting.at2 tie_refl tie_cong (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x
    x) (tie_trans tie_refl tie_meet (tie_N23_x z x x x) (tie_F_zxxx x))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong h) (tie_back tie_refl tie_meet (tie_N23_y x x x x))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_back tie_refl tie_meet (tie_N12_x x y x x))))))
    h)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz
  tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xyx ~ zzy` ties `x` and `y` -/
theorem collapse_xyx_zzy (h : R (tri x y x) (tri z z y)) :
    R x
      y :=
  (tie_pbF_y (tie_pbF_y (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y (tri y y x))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_y z z y (tri y y x))) (tie_back tie_refl tie_meet (tie_N23_y (tri z
    z y) y y x))))) (tie_trans tie_refl tie_meet (tie_N12_x (tri z z y) (tri y y y) x x) (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y x x) (tie_trans tie_refl tie_meet (tie_N23_y y y x x)
    (tie_back tie_refl tie_meet (tie_F_zyyy x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_y (tri z z y) z (tri y y x) x)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_N12_y z
    z z y)) (tie_back tie_refl tie_meet (tie_N12_y (tri z (tri z y z) y) y x x)))))) (tie_pbF_z (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N12_y z (tri z y z) y y) (tie_N23_y z (tri z y z) y y))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z z z (tri z y z) (tri y y y))) (Nesting.at2 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_F_xzzz z))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z x (tri
    z z z) (tri y y y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri z x z) (tri z z z) y
    y)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z y y) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_N23_y z x x y))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri z x z) z (tri y x y) y))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_z (tie_pbB_z (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z (tri (tri z x z)
    z x) z z z) (tie_N12_x (tri z x z) z (tri z z z) z)) (tie_trans tie_refl tie_meet (tie_N23_x (tri z x z) z (tri z
    z z) z) (tie_N12_z z x z (tri x (tri z z z) z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z z z) (tie_trans tie_refl tie_meet
    (tie_F_xzzz z) (tie_back tie_refl tie_meet (tie_N23_z z z y z))))) (tie_back tie_refl tie_meet (tie_N23_z z (tri x
    z z) (tri z z y) z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_back tie_refl
    tie_meet (tie_N23_x (tri x z z) z y x))) (tie_trans tie_refl tie_meet (tie_N12_z x z (tri z x y) x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_yzzz y))) (tie_N23_z x y (tri
    z z y) x))))) (tie_back tie_refl tie_meet (tie_N12_y z x (tri z (tri z z y) x) z))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N23_z z z y x) (tie_back tie_refl tie_meet (tie_F_xzzz x)))) (tie_N23_z (tri z x y) x (tri z z x)
    z)) (tie_trans tie_refl tie_meet (tie_N12_y z x x (tri z (tri z z x) z)) (Nesting.at3 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_z z z x z) (tie_back tie_refl tie_meet (tie_F_yzzz z)))))) (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z (tri x y x) z (tri z z z))) (tie_back
    tie_refl tie_meet (tie_N12_y z (tri x y x) z (tri z z z)))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_z (tri z (tri x y x) y) z z z)) (tie_back tie_refl tie_meet (tie_N12_z (tri z (tri x y x) y) z z
    z))))))))) (tie_N12_y z (tri x y x) (tri y x y) y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N23_y z (tri x y x) (tri y x y) y) (Nesting.at2 tie_refl tie_cong h)) (tie_trans tie_refl tie_meet (tie_N23_z
    z z y (tri y (tri y x y) y)) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y z y (tri y x y)
    y))))))))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy
    y))) (tie_N23_y z z (tri y y y) y)))) (tie_N23_y y y y y))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_F_xyyy tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyx ~ xzx` ties `x` and `y` -/
theorem collapse_xyx_xzx (h : R (tri x y x) (tri x z x)) :
    R x
      y :=
  (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y y) (tie_trans
    tie_refl tie_meet (tie_N23_y x y y y) (tie_F_xyyy y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y z y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y y y z y)) (Nesting.at2
    tie_refl tie_cong (tie_pbF_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z x x x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_back tie_refl tie_meet (tie_N12_y x x
    x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzz` ties `x` and `y` -/
theorem collapse_xyx_xzz (h : R (tri x y x) (tri x z z)) :
    R x
      y :=
  (tie_pbF_y (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x z z x (tri y y x))) (tie_back tie_refl tie_meet (tie_N12_x z z x (tri y y x)))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y (tri z z x) x y x)) (Nesting.at1 tie_refl tie_cong
    (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_N23_y x x x x))))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y x (tri x y y) x) (Nesting.at2 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_F_zxxx y)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x
    y z (tri x x y) x)) (tie_N23_x (tri y z x) x y x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_x y z x (tri x y x)) (Nesting.at3 tie_refl tie_cong h)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x y (tri z x x) z z)) (tie_back tie_refl tie_meet (tie_N12_x y (tri
    z x x) z z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_trans tie_refl tie_meet (tie_N23_x z x x x)
    (tie_F_zxxx x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong h)
    (tie_back tie_refl tie_meet (tie_F_yxxx z))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_x y x x z)))
    (tie_N12_z y (tri x x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z x) (tie_N23_x x x z x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y
    x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))) (tie_back tie_refl tie_meet (tie_N12_x y (tri y x x)
    x x))))) (tie_back tie_refl tie_meet (tie_N12_x y y x x))))))) (tie_N23_y y y x x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_back tie_refl tie_meet (tie_N23_y z y y x))))) (tie_N12_x z (tri
    y y y) z z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y
    y x z) (tie_trans tie_refl tie_meet (tie_N23_y y y x z) (tie_back tie_refl tie_meet (tie_F_zyyy z))))) (tie_N23_y
    z z (tri y y z) z)))))) (tie_N23_y y y z z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy
    z)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_y x y y z))) (tie_N12_z x (tri y y y) x x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y y y z x) (tie_N23_y y y z
    x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y x y y x)) (tie_back tie_refl tie_meet (tie_N12_y x y y x)))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x (tri x y y) x x)) (Nesting.at1 tie_refl tie_cong
    (tie_N23_y x x y y))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_F_yxxx tie_F_xyyy tie_pbF_y
  tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ yxy` ties `x` and `y` -/
theorem collapse_xyy_yxy (h : R (tri x y y) (tri y x y)) :
    R x
      y :=
  (tie_pbB_x (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x x x) (tie_trans
    tie_refl tie_meet (tie_N23_x x x x x) (Nesting.at3 tie_refl tie_cong (Nesting.at2 tie_refl tie_cong (tie_pbF_y
    (tie_pbF_y (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_y y y y x))) (tie_N12_x y (tri y y y) y y)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_y y y x y) (tie_trans tie_refl tie_meet (tie_N23_y y y x y) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet h)))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y y y))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_back tie_refl
    tie_meet (tie_N12_y y x y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet h)) (tie_trans tie_refl tie_meet (tie_N12_y x y y y) (tie_N23_y x y y y)))
    (tie_trans tie_refl tie_meet (tie_F_xyyy y) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y
    y z y)) (tie_back tie_refl tie_meet (tie_N12_y y y z y))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_z y (tri y y y) y y)) (Nesting.at1 tie_refl tie_cong (tie_N23_y y y y z)))))))))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ yxx` ties `x` and `y` -/
theorem collapse_xyy_yxx (h : R (tri x y y) (tri y x x)) :
    R x
      y :=
  (tie_pbF_x (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x y y) (tie_N23_x x x y
    y)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_pbF_y
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y x (tri y x
    x))) (tie_back tie_refl tie_meet (tie_N23_y y (tri y x x) x x))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet h)) (tie_N12_y x y y x)) (tie_trans tie_refl tie_meet (tie_N23_y x y y x) (tie_F_xyyy
    x)))) (tie_N23_y y y (tri y z x) x)))) (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri y z x)
    x)) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y x y z x)) (tie_back tie_refl tie_meet (tie_N12_y x y z x))) (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_N12_x y x z x) (tie_N23_x y x z x))))))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x z x) x) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl
    tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x (tri x z x) x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_x y x x x)) (tie_back tie_refl tie_meet (tie_N12_x y x x x)))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_trans tie_refl tie_meet (tie_N12_y x y x x) (tie_N23_y x y
    x x))))) (tie_N23_y x x (tri y x x) x))))) (tie_back tie_refl tie_meet (tie_N23_y x y (tri y x x) x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x))))
    (tie_back tie_refl tie_meet (tie_N12_x x (tri y y y) x x))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y y x) (tie_trans tie_refl tie_meet (tie_F_xyyy x) (tie_back
    tie_refl tie_meet (tie_N23_y y y z x))))) (tie_trans tie_refl tie_meet (tie_N12_x y (tri y y z) x x) (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z y y x x) (tie_N23_z y y x x))))))) (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z x x) x) (Nesting.at3
    tie_refl tie_cong (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_x y (tri z x x) x x) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x
    x) (tie_N23_x z x x x)) (tie_trans tie_refl tie_meet (tie_F_zxxx x) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x x x y x)) (tie_back tie_refl tie_meet (tie_N12_x x x y x)))))) (tie_back tie_refl
    tie_meet (tie_N12_y y (tri x x x) x x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y
    y (tri x x x) y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x y
    (tri x x x))) (tie_back tie_refl tie_meet (tie_N23_x x (tri x y y) x x))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong h) (tie_N12_x y x x x)) (tie_trans tie_refl tie_meet (tie_N23_x y x x x) (tie_F_yxxx x)))) (tie_N23_x x x
    (tri x z x) x)))) (tie_N23_z x x x x))) (tie_back tie_refl tie_meet (tie_N12_x y x (tri z x x) y))))) (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet h))
    (tie_N12_y x y (tri z x x) y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_z y y x x))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y z x) x)))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x y y x)) (tie_back tie_refl tie_meet (tie_N12_y x y y x)))) (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong h) (tie_trans tie_refl tie_meet (tie_N12_x y x y x) (tie_N23_x y x y x))))) (tie_N23_x y y (tri
    x y x) x)))) (tie_N23_y x x x x))) (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y x x) y) (Nesting.at3
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_N12_y x x y y)))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz
  tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ zzy` ties `x` and `y` -/
theorem collapse_xyy_zzy (h : R (tri x y y) (tri z z y)) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_x x x x x))) (tie_back tie_refl tie_meet (tie_N23_x y y (tri x x x) x))) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_yxxx x) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z x)) (tie_back tie_refl tie_meet (tie_N12_x x x z x)))))
    (tie_back tie_refl tie_meet (tie_N12_z y (tri x x x) x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x x z) (tie_trans tie_refl
    tie_meet (tie_F_yxxx z) (tie_back tie_refl tie_meet (tie_N23_x x x z z))))) (tie_N12_z x (tri x x z) x x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_z x x z x) (Nesting.at2 tie_refl tie_cong (tie_pbB_y (tie_trans tie_refl tie_meet (tie_N12_z x z
    y y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_back
    tie_refl tie_meet (tie_N12_y x x y y))))))) (tie_trans tie_refl tie_meet (tie_N23_x x x y x) (tie_back tie_refl
    tie_meet (tie_F_zxxx x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x x z (tri x x x)
    x)) (tie_N23_x (tri x z x) x x x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_x x z y y) (tie_trans tie_refl tie_meet (tie_N23_x x z y y) (Nesting.at3 tie_refl tie_cong h)))
    (tie_trans tie_refl tie_meet (tie_F_xzzz y) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z
    z y y)) (tie_back tie_refl tie_meet (tie_N12_z z z y y))))))) (tie_N12_z z z x (tri x x x))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x z (tri z z x) x x)) (tie_back tie_refl tie_meet (tie_N12_x z (tri
    z z x) x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_N23_z z z x x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x))
    (tie_back tie_refl tie_meet (tie_N23_z y z z x))))) (tie_N12_x y (tri z z z) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z z z x x) (tie_trans tie_refl tie_meet
    (tie_N23_z z z x x) (tie_back tie_refl tie_meet (tie_F_yzzz x))))) (tie_trans tie_refl tie_meet (tie_N23_z y y
    (tri z z x) x) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z
    z z x x)) (Nesting.at1 tie_refl tie_cong (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (tie_N12_z z z y y) (tie_trans tie_refl tie_meet (tie_N23_z z z y y) (tie_back tie_refl tie_meet (tie_F_xzzz y))))
    (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z y y)) (tie_back tie_refl tie_meet (tie_N12_x x z y
    y))))))))))))))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x (tri x z x) x x
    x) (tie_N12_x x z (tri x x x) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_F_zxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x y x)) (tie_back
    tie_refl tie_meet (tie_N12_x x x y x))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_y x
    (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x x x x y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ zyy` ties `x` and `y` -/
theorem collapse_xyy_zyy (h : R (tri x y y) (tri z y y)) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbB_y h)) (tie_pbB_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N23_x x z x x))) (tie_N12_x x (tri z x x) x x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x x) (tie_N23_x z x x x))
    (tie_trans tie_refl tie_meet (tie_F_zxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x
    x y x)) (tie_back tie_refl tie_meet (tie_N12_x x x y x)))))) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N12_y x (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x x x x y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx
  tie_F_xyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyy ~ xxz` ties `x` and `y` -/
theorem collapse_xyy_xxz (h : R (tri x y y) (tri x x z)) :
    R x
      y :=
  (tie_pbF_x (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x x x z z) (tie_trans
    tie_refl tie_meet (tie_N23_x x x z z) (tie_back tie_refl tie_meet (tie_F_yxxx z)))) (tie_trans tie_refl tie_meet
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_x y x y y))) (tie_N12_y y (tri x x y) y y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_N12_y (tri x x y) y x x) (tie_N12_y x x (tri y y x) x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_xyyy x) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y y y z x)) (tie_back tie_refl tie_meet (tie_N12_y y y z x))))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_y x y
    y z)))))) (tie_trans tie_refl tie_meet (tie_F_xyyy z) (tie_back tie_refl tie_meet (tie_N23_y y y z z))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y x x y z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_N23_x x
    x z z))))) (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_N12_z y (tri x z z) x x)
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_z x z z x) (tie_N23_z x z z x)) (tie_trans tie_refl tie_meet (tie_F_xzzz x) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y x)) (tie_back tie_refl tie_meet (tie_N12_z z z y x))))))
    (tie_back tie_refl tie_meet (tie_N12_y y (tri z z z) x x))))) (tie_back tie_refl tie_meet (tie_N12_z y z z y))))))
    (tie_back tie_refl tie_meet (tie_N12_z y (tri y z z) y y))))) (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x (tri y z z) z))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y x y z z)) (tie_back tie_refl tie_meet (tie_N12_y x y z z)))) (tie_back tie_refl tie_meet
    (tie_N12_z x (tri x y y) z z)))) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_N23_x x x z z)) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_back tie_refl tie_meet (tie_N23_x y x x z)))))
    (tie_trans tie_refl tie_meet (tie_N12_z y (tri x x x) z z) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl
    tie_meet (tie_N12_x x x z z) (tie_trans tie_refl tie_meet (tie_N23_x x x z z) (tie_back tie_refl tie_meet
    (tie_F_yxxx z)))))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N12_x y y (tri x x z) z)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbF_x (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x y x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong h) (tie_N23_x x x z x))))) (tie_N12_x x z (tri x x z) z))) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_F_zxxx z)) (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y z) z)
    (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N12_y x x z z)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy
  tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `xyy ~ xzx` ties `x` and `y` -/
theorem collapse_xyy_xzx (h : R (tri x y y) (tri x z x)) :
    R x
      y :=
  (tie_pbF_y (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y x x y x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_F_yzzz x)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet
    (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_z y z z x))) (tie_N12_x y (tri z z z) x x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_z z z x x) (tie_N23_z z z x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_F_yzzz x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z z x)) (tie_back tie_refl
    tie_meet (tie_N12_z y z z x)))))) (tie_back tie_refl tie_meet (tie_N12_z y (tri y z z) x x)))))) (tie_trans
    tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y (tri y z z)
    z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z z)) (tie_back tie_refl tie_meet (tie_N12_y y y z z)))
    (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbF_y (tie_trans tie_refl tie_meet (tie_pbF_x
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x y (tri y y
    y))) (tie_back tie_refl tie_meet (tie_N23_y x (tri x y y) y y))) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong h) (tie_trans tie_refl tie_meet
    (tie_N12_x x z y y) (tie_N23_x x z y y)))) (tie_N23_z x x (tri x y y) y)))) (tie_pbB_x (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_N12_y z (tri x y y) x x) (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y x) (tie_N23_y x y y x)) (tie_trans tie_refl
    tie_meet (tie_F_xyyy x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z x)) (tie_back
    tie_refl tie_meet (tie_N12_y y y z x))))))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z z
    (tri y y y) x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y y z) (tie_F_zyyy
    z))))))))) (tie_trans tie_refl tie_meet (tie_N12_z y x z z) (tie_N23_z y x z z))))) (tie_N23_x y y (tri z z z)
    z)))) (tie_trans tie_refl tie_meet (tie_N23_z x z z z) (tie_F_xzzz z))))) (tie_pbB_x (tie_trans tie_refl tie_meet
    (tie_trans tie_refl tie_meet (tie_N12_z z y x x) (tie_trans tie_refl tie_meet (tie_N23_z z y x x) (Nesting.at3
    tie_refl tie_cong (tie_pbF_x (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x x x))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_N23_y x x y
    x))))))) (tie_trans tie_refl tie_meet (tie_F_zyyy x) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y x x)) (tie_back tie_refl tie_meet (tie_N12_y y y x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_F_zxxx tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `yyz ~ yyx` ties `x` and `y` -/
theorem collapse_yyz_yyx (h : R (tri y y z) (tri y y x)) :
    R x
      y :=
  (tie_pbF_x (tie_pbF_x (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_pbF_y (tie_back tie_refl
    tie_meet h))) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong
    (tie_back tie_refl tie_meet (tie_N23_x x z x x))) (tie_N12_x x (tri z x x) x x)) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x z x x x)
    (tie_N23_x z x x x)) (tie_trans tie_refl tie_meet (tie_F_zxxx x) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_x x x y x)) (tie_back tie_refl tie_meet (tie_N12_x x x y x)))))) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N12_y x (tri x x x) x x)) (Nesting.at1 tie_refl tie_cong (tie_N23_x x x x
    y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy
  tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ yxx` ties `x` and `y`: `collapse_xyy_xxz` at the letters `y` `x` `z`, the
premise read backwards -/
theorem collapse_yyz_yxx (h : R (tri y y z) (tri y x x)) :
    R x
      y :=
  (tie_back tie_refl tie_meet (collapse_xyy_xxz (x := y) (y := x) (z := z) tie_refl tie_meet tie_cong tie_N12_y
    tie_N12_x tie_N12_z tie_N23_y tie_N23_x tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_yxxx tie_F_yzzz tie_pbF_y tie_pbB_y
    tie_pbB_x tie_pbB_z (tie_back tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz
  tie_F_yzzz tie_pbF_z tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` ties `x` and `y` -/
theorem collapse_yyz_zzy (h : R (tri y y z) (tri z z y)) :
    R x
      y :=
  (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y y) (tie_trans
    tie_refl tie_meet (tie_N23_y x y y y) (tie_F_xyyy y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y z y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong h) (tie_pbF_z (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y z z (tri z z y) y)) (tie_back tie_refl tie_meet (tie_N12_y z z (tri z z y) y))) (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_N12_z y y (tri z z y) y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_F_yzzz y)) (tie_back
    tie_refl tie_meet (tie_N12_z y z (tri z x y) y))) (tie_trans tie_refl tie_meet (tie_N23_x (tri y z z) z y y)
    (Nesting.at1 tie_refl tie_cong (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y z
    y y) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_N23_y y y z
    y))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy y)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y x y y y)) (tie_back tie_refl tie_meet (tie_N12_y x y y y))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y z (tri x y
    y)) (Nesting.at2 tie_refl tie_cong h)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x z y
    (tri x y y))) (tie_back tie_refl tie_meet (tie_N23_x (tri x z z) y y y)))) (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_z x z z z) (tie_trans tie_refl tie_meet (tie_N23_z x z z z) (tie_F_xzzz z))) (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_back tie_refl tie_meet h)) (tie_back tie_refl tie_meet (tie_N12_y z y z z))))))) (tie_N12_y z y (tri
    y x y) y)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy
    y))) (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y y) y) (Nesting.at3 tie_refl tie_cong (tie_back tie_refl
    tie_meet (tie_N12_y y y y y))))))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zyz` ties `x` and `y` -/
theorem collapse_yyz_zyz (h : R (tri y y z) (tri z y z)) :
    R x
      y :=
  (tie_pbB_y (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y y y) (tie_N23_y x y y
    y)) (tie_trans tie_refl tie_meet (tie_F_xyyy y) (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z
    y))) (tie_N12_y y (tri y y z) z z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z y y y z) (tie_N23_z y y y z)) (tie_trans tie_refl
    tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_y y y y z)) (tie_back tie_refl tie_meet (tie_N12_y y y y z)))))) (tie_back tie_refl
    tie_meet (tie_N12_y y (tri y y y) z z))))) (tie_back tie_refl tie_meet (tie_N12_y y y y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy
  tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzx` ties `x` and `y` -/
theorem collapse_yyz_xzx (h : R (tri y y z) (tri x z x)) :
    R x
      y :=
  (tie_pbB_y (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_y x y z z) (tie_trans
    tie_refl tie_meet (tie_N23_y x y z z) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_pbF_y
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet (tie_N23_y y y z z))) (tie_back
    tie_refl tie_meet (tie_N23_y x x (tri y y z) z))) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong
    (tie_F_xyyy z)) (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_back tie_refl tie_meet (tie_N12_y x y (tri y z z) z))) (tie_trans tie_refl tie_meet (tie_N12_z (tri
    x y y) (tri y z z) x x) (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z y z z x) (tie_trans
    tie_refl tie_meet (tie_N23_z y z z x) (tie_F_yzzz x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_back tie_refl tie_meet (tie_N12_z (tri x y y) z (tri z x x) x)) (Nesting.at1 tie_refl tie_cong
    (tie_N12_y x y z z))) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_x (tri x (tri y y z) z) z
    x x)) (Nesting.at1 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z x (tri y y z) z x) (tie_trans
    tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong h)
    (tie_trans tie_refl tie_meet (tie_N12_x x z z z) (tie_N23_x x z z z)))) (tie_N23_z x x (tri x z z) x)))))))))))
    (tie_N23_z z x z x)) (tie_trans tie_refl tie_meet (tie_pbF_y (tie_pbF_y (tie_trans tie_refl tie_meet (tie_trans
    tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet
    (tie_N23_z y y x (tri z z x)))) (tie_back tie_refl tie_meet (tie_N23_y y y (tri y z x) (tri z z x)))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y (tri y y (tri y z x)) z x)) (tie_trans tie_refl
    tie_meet (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy x)) (tie_back tie_refl
    tie_meet (tie_N23_y x y y x)))) (tie_N12_x x (tri y y y) z z)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N12_y y y x z) (tie_trans tie_refl tie_meet (tie_N23_y y y x z)
    (tie_back tie_refl tie_meet (tie_F_zyyy z))))) (tie_N23_y x z (tri y y z) z)))) (tie_back tie_refl tie_meet
    (tie_N12_z y x (tri y (tri y y z) z) x))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y z z) (tie_back tie_refl tie_meet (tie_F_xyyy z))))
    (tie_trans tie_refl tie_meet (tie_N23_y (tri y x z) x (tri y y z) x) (tie_N12_z y x x (tri y (tri y y z) x))))
    (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_trans tie_refl
    tie_meet (tie_N23_y y y z (tri y (tri y y z) x)) (Nesting.at3 tie_refl tie_cong (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_y y z (tri y y z) x)) (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_F_zyyy z)) (tie_N23_y y y (tri y x z) x)))))))))) (tie_N23_x y y z x)))) (tie_back tie_refl tie_meet
    h))))) (tie_trans tie_refl tie_meet (tie_F_xyyy z) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet
    (tie_N23_y y y z z)) (tie_back tie_refl tie_meet (tie_N12_y y y z z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy
  tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzz` ties `x` and `y` -/
theorem collapse_yyz_xzz (h : R (tri y y z) (tri x z z)) :
    R x
      y :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_pbF_z (tie_trans tie_refl tie_meet (tie_pbF_y (tie_trans tie_refl
    tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z
    (tri x y y))) (tie_back tie_refl tie_meet (tie_N12_z y y z (tri x y y)))) (tie_trans tie_refl tie_meet (tie_back
    tie_refl tie_meet (tie_N23_x (tri y y z) z y y)) (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong h)
    (tie_N12_z x z (tri z x y) y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at2 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz y)) (tie_trans tie_refl tie_meet
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl tie_cong (tie_back
    tie_refl tie_meet (tie_N23_z y z z y))) (tie_N12_y y (tri z z z) x x)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_z z z y x) (tie_N23_z z z y
    x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz x)) (tie_trans tie_refl tie_meet
    (tie_back tie_refl tie_meet (tie_N23_z x z z x)) (tie_back tie_refl tie_meet (tie_N12_z x z z x)))))) (tie_back
    tie_refl tie_meet (tie_N12_z y (tri x z z) x x))))) (tie_back tie_refl tie_meet (tie_N12_z y x z z))))) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N12_z x (tri y x z) z y)) (Nesting.at1 tie_refl tie_cong
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x y z z) (Nesting.at3 tie_refl tie_cong
    (tie_back tie_refl tie_meet h))) (tie_trans tie_refl tie_meet (tie_F_xyyy z) (tie_back tie_refl tie_meet
    (tie_N23_y y y z z))))))) (tie_trans tie_refl tie_meet (tie_N12_z y (tri y y z) z y) (tie_trans tie_refl tie_meet
    (Nesting.at2 tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N12_z y y z z) (tie_N23_z y y z z))) (tie_N23_y y
    y (tri z z z) y)))))) (tie_trans tie_refl tie_meet (tie_N23_z y z z y) (tie_F_yzzz y)))) (tie_pbB_y (tie_trans
    tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl
    tie_meet (tie_N12_y (tri z x y) y z z) (tie_N12_y z x (tri y y z) z)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_F_xyyy z) (tie_trans tie_refl tie_meet (tie_back tie_refl
    tie_meet (tie_N23_y y y z z)) (tie_back tie_refl tie_meet (tie_N12_y y y z z))))) (tie_back tie_refl tie_meet
    (tie_N12_z z (tri y y y) z z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (Nesting.at1 tie_refl
    tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y y z) (tie_trans tie_refl tie_meet (tie_F_zyyy z) (tie_back
    tie_refl tie_meet (tie_N23_y y y x z))))) (tie_N12_z y (tri y y x) z z)) (tie_trans tie_refl tie_meet (Nesting.at2
    tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N12_x y y z z) (tie_N23_x y y z
    z)) (tie_trans tie_refl tie_meet (Nesting.at3 tie_refl tie_cong (tie_back tie_refl tie_meet h)) (tie_trans
    tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y z)) (tie_back tie_refl tie_meet (tie_N12_y y y y
    z)))))) (tie_back tie_refl tie_meet (tie_N12_y y (tri y y y) z z)))))) (tie_back tie_refl tie_meet (tie_N12_y y y
    y y))))))

end words

end Tristar3
