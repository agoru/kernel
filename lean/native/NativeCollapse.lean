module

prelude
public import NativeSteps

/-!
# Separations in their collapse form at the letters

Each theorem takes one premise, the tie of two words, and concludes, from the cube law's own rules, a tie of two
different letters. No reading is listed, no least relation and no map on words is read: the conclusion is a tie of
the law's own relation, and no copy rule is named.

Three parts.

* Seven of the nine separations of `bridge/Path3` (`apart_*`, the hub classes), each pair in a context of one letter
  where its count is even (none at the odd pairs), and the mirrors of two of them (each word read backwards). Path3
  puts the context of `apart_P_T` and `apart_P2_TT` behind; `collapse_P_T` and `collapse_P2_TT` put the letter in
  front, so they are the mirrors of `collapse_P_T'` and `collapse_P2_T'T'`, not instances of those two, whose collapse
  forms at the letters are `collapse_P_T_x` and `collapse_P2_TT_x` (the third part). The chain: the pull-back takes the context and the common laps off, the cube
  clauses and the squares bring the two sides to two cubes, and a cube clause with the pull-back turns a tie of two
  cubes into a tie of two letters. Written with `gen.py`'s chain writer.
* The words of three letters: each pair of `nine_apart` (a word of the nine, a word of the nine') whose alternating
  sums differ, and `xyz ~ xxx`. The chains are found outside Lean, by the closure of the cube law on the strings of
  letters to the count 7 with the premise pinned (`gen_pairs.py`'s closure, which names no copy):
  every tie it joins is recorded with its reason (a clause at a place, a shorter tie in a context, the pull-back along
  a doubled letter, the premise), and Lean checks each term. Each tie a chain cites is written once for its theorem
  (`collapse_<u>_<v>_<n>`). A tie that the closure of the law alone already joins would be written once as `col_<n>`
  and shared; none of the cited ties is one.
* The separations of `bridge/Path3` with a word behind, at each written letter (`NativeCollapseContexts`): at a word
  variable each is a schema, so each is written one member at a time. The words of six
  letters and `a^9 p w ~ b^9 p w` by chains of the closure (to the counts 7 and 11), the latter one in each class
  under the relabellings, read at the others (a relabelling of the letters maps each rule of the law to a rule of
  the law, so a theorem read at relabelled letters, each rule given as its image, is one application); those of
  twelve letters by the law and the pull-back to those of six, read at the same letters or with `y` and `z`
  exchanged.

Of the 81 pairs of `nine_apart`, 27 have one alternating sum: the reading `a - b + c` onto three letters holds the
rules, the join included, and ties each of them, so they have no collapse form at the letters; of all 351 pairs of
three letters, 108 are so. Of the other 243, 240 have their collapse forms over the eleven lines
in `results/CollapseForms.lean` (`col3_*`), the 52 here among them. The last three, `xyx ~ zyz`, `yzy ~ xzx`,
`zxz ~ yxy`, have none over the eleven: a model of the rules on the eight points of the projective line over F7 ties
them and keeps the letters apart. With the join they have one (`tests/collapse.py`, C3), not written here.
Neither model is stated here (a model is no theorem of the kernel); the closure does not join the letters of those
three, which the generator checks.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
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

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbF_y tie_pbB_x in
/-- `x x^6 ~ x xxxyyy` ties `y` and `z`: the mirror of `collapse_P_T'`, each word read backwards; not an instance of `apart_P_T`, whose context is behind -/
theorem collapse_P_T (h : R (tri x x (tri x x (tri x x x)))
    (tri x x (tri x x (tri y y y)))) :
    R y z :=
  (tie_pbB_x (u := y) (v := z) (tie_pbF_y (u := (tri y x x)) (v := (tri z x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_pbF_y (u := (tri y y x)) (v := (tri y z x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_pbF_x (u := (tri x x x)) (v := (tri y y y)) (tie_pbF_x (u := (tri x x (tri x x x))) (v := (tri x x (tri y y y))) h))) (tie_refl x))
    (tie_N23_x y x x x)))
    (tie_trans tie_refl tie_meet (tie_F_yxxx x)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_pbF_x (u := (tri x x x)) (v := (tri y y y)) (tie_pbF_x (u := (tri x x (tri x x x))) (v := (tri x x (tri y y y))) h)) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y z x)))))) (tie_refl x))
    (tie_N23_z y y x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_y tie_pbB_x in
/-- `x^6 x ~ yyyxxx x` ties `y` and `z`: the collapse form of `apart_P_T'` -/
theorem collapse_P_T' (h : R (tri x x (tri x x (tri x x x)))
    (tri y y (tri y x (tri x x x)))) :
    R y z :=
  (tie_pbB_x (u := y) (v := z) (tie_pbF_y (u := (tri y x x)) (v := (tri z x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_pbF_y (u := (tri y y x)) (v := (tri y z x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_pbB_x (u := (tri x x x)) (v := (tri y y y)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x x))) (v := (tri y y (tri y x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))
    (tie_trans tie_refl tie_meet h
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x) y y x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x x)))))) (tie_refl x))
    (tie_N23_x y x x x)))
    (tie_trans tie_refl tie_meet (tie_F_yxxx x)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_pbB_x (u := (tri x x x)) (v := (tri y y y)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x x))) (v := (tri y y (tri y x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))
    (tie_trans tie_refl tie_meet h
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x) y y x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x x))))) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y z x)))))) (tie_refl x))
    (tie_N23_z y y x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_z in
/-- `xxxyyy x ~ yyyxxx x` ties `y` and `x`: the collapse form of `apart_T_T'` -/
theorem collapse_T_T' (h : R (tri x x (tri x y (tri y y x)))
    (tri y y (tri y x (tri x x x)))) :
    R y x :=
  (tie_pbB_z (u := y) (v := x) (tie_pbF_y (u := (tri y z z)) (v := (tri x z z)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_pbF_y (u := (tri y y z)) (v := (tri y x z)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_pbB_x (u := (tri z z z)) (v := (tri y y y)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri z z (tri z x x))) (v := (tri y y (tri y x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x) z z x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x y x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) z)) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x y x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x y x)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx x))))))
    h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x) y y x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x x)))))) (tie_refl z))
    (tie_N23_z y z z z)))
    (tie_trans tie_refl tie_meet (tie_F_yzzz z)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_pbB_x (u := (tri z z z)) (v := (tri y y y)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri z z (tri z x x))) (v := (tri y y (tri y x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x) z z x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x y x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) z)) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x y x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x y x)))))
    (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx x))))))
    h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x) y y x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x x))))) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x z)))))) (tie_refl z))
    (tie_N23_x y y z z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbF_y tie_pbB_x tie_pbB_z in
/-- `x^9 ~ y^9` ties `y` and `z`: the collapse form of `apart_x9_y9` -/
theorem collapse_x9_y9 (h : R (tri x x (tri x x (tri x x (tri x x x))))
    (tri y y (tri y y (tri y y (tri y y y))))) :
    R y z :=
  (tie_pbB_x (u := y) (v := z) (tie_pbF_y (u := (tri y x x)) (v := (tri z x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_pbF_y (u := (tri y y x)) (v := (tri y z x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_pbB_x (u := (tri x x x)) (v := (tri y y y)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x x))) (v := (tri y y (tri y x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x x)))) (v := (tri y y (tri y x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet h
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri y y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) y))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) y y x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) y x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x) y y x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x x)))))) (tie_refl x))
    (tie_N23_x y x x x)))
    (tie_trans tie_refl tie_meet (tie_F_yxxx x)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_pbB_x (u := (tri x x x)) (v := (tri y y y)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x x))) (v := (tri y y (tri y x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x x)))) (v := (tri y y (tri y x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet h
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri y y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) y))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) y y x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) y x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x) y y x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x x))))) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y z x)))))) (tie_refl x))
    (tie_N23_z y y x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_z in
/-- `x^9 ~ z^9` ties `z` and `y`: the collapse form of `apart_x9_z9` -/
theorem collapse_x9_z9 (h : R (tri x x (tri x x (tri x x (tri x x x))))
    (tri z z (tri z z (tri z z (tri z z z))))) :
    R z y :=
  (tie_pbB_x (u := z) (v := y) (tie_pbF_z (u := (tri z x x)) (v := (tri y x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_pbF_z (u := (tri z z x)) (v := (tri z y x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_pbB_x (u := (tri x x x)) (v := (tri z z z)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x x))) (v := (tri z z (tri z x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x x)))) (v := (tri z z (tri z x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet h
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y))))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) z z x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) z x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x) z z x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x x)))))) (tie_refl x))
    (tie_N23_x z x x x)))
    (tie_trans tie_refl tie_meet (tie_F_zxxx x)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_pbB_x (u := (tri x x x)) (v := (tri z z z)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x x))) (v := (tri z z (tri z x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x x)))) (v := (tri z z (tri z x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet h
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y))))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) z z x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) z x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x) z z x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x x))))) (tie_refl y) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z y x)))))) (tie_refl x))
    (tie_N23_y z z x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y in
/-- `y^9 ~ z^9` ties `z` and `x`: the collapse form of `apart_y9_z9` -/
theorem collapse_y9_z9 (h : R (tri y y (tri y y (tri y y (tri y y y))))
    (tri z z (tri z z (tri z z (tri z z z))))) :
    R z x :=
  (tie_pbB_y (u := z) (v := x) (tie_pbF_z (u := (tri z y y)) (v := (tri x y y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_pbF_z (u := (tri z z y)) (v := (tri z x y)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_pbB_y (u := (tri y y y)) (v := (tri z z z)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y y)
    (tie_trans tie_refl tie_meet (tie_pbB_y (u := (tri y y (tri y y y))) (v := (tri z z (tri z y y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) y y y y)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y y)))
    (tie_trans tie_refl tie_meet (tie_pbB_y (u := (tri y y (tri y y (tri y y y)))) (v := (tri z z (tri z y (tri y y y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) y y y y)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) y y y y)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet h
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_z tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_z tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) z z y y)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) z y y y)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y y)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_z tie_N23_y tie_N23_y) z z y y)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y y)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z y y)))))) (tie_refl y))
    (tie_N23_y z y y y)))
    (tie_trans tie_refl tie_meet (tie_F_zyyy y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_pbB_y (u := (tri y y y)) (v := (tri z z z)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y y)
    (tie_trans tie_refl tie_meet (tie_pbB_y (u := (tri y y (tri y y y))) (v := (tri z z (tri z y y))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) y y y y)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y y)))
    (tie_trans tie_refl tie_meet (tie_pbB_y (u := (tri y y (tri y y (tri y y y)))) (v := (tri z z (tri z y (tri y y y)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) y y y y)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) y y y y)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet h
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z z z) z z z)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_y_z tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_yzzz tie_pbB_x) z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_z tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_z tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) z z y y)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) z y y y)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y y)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_y tie_N23_z tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_z tie_N23_y tie_N23_y) z z y y)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y y)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z y y))))) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x y)))))) (tie_refl y))
    (tie_N23_x z z y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- `x x^12 ~ x (xxxyyy)^2` ties `z` and `y`: the mirror of `collapse_P2_T'T'`, each word read backwards; not an instance of `apart_P2_TT`, whose context is behind -/
theorem collapse_P2_TT (h : R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x))))))
    (tri x x (tri x x (tri y y (tri y x (tri x x (tri y y y))))))) :
    R z y :=
  (tie_pbB_x (u := z) (v := y) (tie_pbF_z (u := (tri z x x)) (v := (tri y x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_pbF_z (u := (tri z z x)) (v := (tri z y x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_pbB_x (u := (tri x x x)) (v := (tri z z z)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x x))) (v := (tri z z (tri z x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x x)))) (v := (tri z z (tri z x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x (u := (tri x x (tri x x (tri x x (tri x x x))))) (v := (tri y y (tri y x (tri x x (tri y y y))))) (tie_pbF_x (u := (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (v := (tri x x (tri y y (tri y x (tri x x (tri y y y)))))) h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x (tri y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x (tri y y y)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y) z)) (tie_refl x) (tie_refl (tri y y y)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x (tri y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri y y y))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) z z x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) z x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x) z z x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x x)))))) (tie_refl x))
    (tie_N23_x z x x x)))
    (tie_trans tie_refl tie_meet (tie_F_zxxx x)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_pbB_x (u := (tri x x x)) (v := (tri z z z)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x x))) (v := (tri z z (tri z x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x x)))) (v := (tri z z (tri z x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x (u := (tri x x (tri x x (tri x x (tri x x x))))) (v := (tri y y (tri y x (tri x x (tri y y y))))) (tie_pbF_x (u := (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (v := (tri x x (tri y y (tri y x (tri x x (tri y y y)))))) h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x (tri y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x (tri y y y)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y) z)) (tie_refl x) (tie_refl (tri y y y)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x (tri y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri y y y))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) z z x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) z x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x) z z x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x x))))) (tie_refl y) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z y x)))))) (tie_refl x))
    (tie_N23_y z z x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- `x^12 x ~ (yyyxxx)^2 x` ties `z` and `y`: the collapse form of `apart_P2_T'T'` -/
theorem collapse_P2_T'T' (h : R (tri x x (tri x x (tri x x (tri x x (tri x x (tri x x x))))))
    (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x x))))))) :
    R z y :=
  (tie_pbB_x (u := z) (v := y) (tie_pbF_z (u := (tri z x x)) (v := (tri y x x)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_pbF_z (u := (tri z z x)) (v := (tri z y x)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_pbB_x (u := (tri x x x)) (v := (tri z z z)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x x))) (v := (tri z z (tri z x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x x)))) (v := (tri z z (tri z x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x (tri x x x))))) (v := (tri y y (tri y x (tri x x (tri y y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (v := (tri y y (tri y x (tri x x (tri y y (tri y x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)))) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))))
    (tie_trans tie_refl tie_meet h
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)))) y y x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) y x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x) y y x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) y y x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) y x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x (tri y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x (tri y y y)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y) z)) (tie_refl x) (tie_refl (tri y y y)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x (tri y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri y y y))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) z z x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) z x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x) z z x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x x)))))) (tie_refl x))
    (tie_N23_x z x x x)))
    (tie_trans tie_refl tie_meet (tie_F_zxxx x)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_pbB_x (u := (tri x x x)) (v := (tri z z z)) (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x x))) (v := (tri z z (tri z x x))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x x)))) (v := (tri z z (tri z x (tri x x x)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x (tri x x x))))) (v := (tri y y (tri y x (tri x x (tri y y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri x x (tri x x (tri x x (tri x x (tri x x x)))))) (v := (tri y y (tri y x (tri x x (tri y y (tri y x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)))) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x))) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))))
    (tie_trans tie_refl tie_meet h
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)))) y y x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) y x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x) y y x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) y y x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) y x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x (tri y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x (tri y y y)))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zyyy tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zyyy tie_pbB_y) z)) (tie_refl x) (tie_refl (tri y y y)))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x (tri y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zyyy (tri y y y))))
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y y)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SB_x_y tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_yzzz tie_pbB_z) z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x)) z z x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x tie_N12_x tie_N23_x tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_N23_x tie_N23_x) z x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x) z z x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))))))
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x x))))) (tie_refl y) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z y x)))))) (tie_refl x))
    (tie_N23_y z z x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- `(xxxyyy)^2 x ~ (yyyxxx)^2 x` ties `z` and `x`: the collapse form of `apart_TT_T'T'` -/
theorem collapse_TT_T'T' (h : R (tri x x (tri x y (tri y y (tri x x (tri x y (tri y y x))))))
    (tri y y (tri y x (tri x x (tri y y (tri y x (tri x x x))))))) :
    R z x :=
  (tie_pbB_y (u := z) (v := x) (tie_pbF_z (u := (tri z y y)) (v := (tri x y y)) (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_pbF_z (u := (tri z z y)) (v := (tri z x y)) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_pbF_x (u := (tri y y y)) (v := (tri z z z)) (tie_pbF_x (u := (tri x x (tri y y y))) (v := (tri x x (tri z z z))) (tie_pbF_x (u := (tri x x (tri x x (tri y y y)))) (v := (tri x x (tri x x (tri z z z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z z))
    (tie_trans tie_refl tie_meet ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) x)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x z z y)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz y)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z x z) z y y)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_cong ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) z) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z z z) z y y)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x) (tri y y y)))
    (tie_back tie_refl tie_meet ((tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (tri y y y))))))))
    (tie_pbB_x (u := (tri z z (tri z x (tri x x (tri z z z))))) (v := (tri y y (tri y x (tri x x (tri y y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z))) z z x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) z x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x x)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri z z (tri z x (tri x x (tri z z (tri z x x)))))) (v := (tri y y (tri y x (tri x x (tri y y (tri y x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x))) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x))) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)))) z z x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x))) z x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x) z z x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri x x (tri x y (tri y y x))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x y (tri x x (tri x y (tri y y x))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y y (tri x x (tri x y (tri y y x)))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) z)) (tie_refl y) (tie_refl (tri x x (tri x y (tri y y x)))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x y (tri x x (tri x y (tri y y x))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x y (tri x x (tri x y (tri y y x))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x (tri x y (tri y y x))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y x))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x y x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) z)) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x y x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x y x))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx x))))))))))))
    h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)))) y y x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) y x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x) y y x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) y y x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) y x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x x y y))
    (tie_trans tie_refl tie_meet ((tie_B_xyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y) x)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x y y z)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy z)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y z z)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y z z))))
    (tie_trans tie_refl tie_meet (tie_cong ((tie_B_xyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y) y) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y z z)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z z z))))))
    (tie_back tie_refl tie_meet ((tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (tri z z z))))))))))) (tie_refl y))
    (tie_N23_y z y y y)))
    (tie_trans tie_refl tie_meet (tie_F_zyyy y)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_pbF_x (u := (tri y y y)) (v := (tri z z z)) (tie_pbF_x (u := (tri x x (tri y y y))) (v := (tri x x (tri z z z))) (tie_pbF_x (u := (tri x x (tri x x (tri y y y)))) (v := (tri x x (tri x x (tri z z z)))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x x z z))
    (tie_trans tie_refl tie_meet ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) x)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z x z z y)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xzzz y)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri z x z) z y y)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_cong ((tie_B_xzzz tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xzzz tie_pbB_z) z) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z z z) z y y)
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet ((tie_SF_y_z tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_pbF_x) (tri y y y)))
    (tie_back tie_refl tie_meet ((tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (tri y y y))))))))
    (tie_pbB_x (u := (tri z z (tri z x (tri x x (tri z z z))))) (v := (tri y y (tri y x (tri x x (tri y y y))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z))) z z x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z)) z x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_z tie_N23_z tie_N23_z tie_N23_z) (nest23_tri tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_N23_z tie_N23_z) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x x)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (u := (tri z z (tri z x (tri x x (tri z z (tri z x x)))))) (v := (tri y y (tri y x (tri x x (tri y y (tri y x x)))))) (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x))) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x))) tie_N23_z tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)))) z z x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x))) z x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) tie_N23_z tie_N23_z (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_z tie_N12_x tie_N23_z tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_z tie_N23_x tie_N23_x) z z x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y (tri x x (tri x y (tri y y x))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x y (tri x x (tri x y (tri y y x))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y y (tri x x (tri x y (tri y y x)))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) z)) (tie_refl y) (tie_refl (tri x x (tri x y (tri y y x)))))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x y (tri x x (tri x y (tri y y x))))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x y (tri x x (tri x y (tri y y x))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x (tri x y (tri y y x))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y x))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x y x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet ((tie_B_zxxx tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_F_zxxx tie_pbB_x) z)) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x y x)
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x y x))))))))
    (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_back tie_refl tie_meet (tie_F_zxxx x))))))))))))
    h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)))) y y x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x))) y x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) tie_N23_y tie_N23_y (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x)) x x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_x tie_N23_y tie_N23_x tie_N23_x) (nest23_tri tie_refl tie_meet tie_cong tie_N12_x tie_N23_y tie_N23_x tie_N23_x) y y x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) tie_N23_y tie_N23_x (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y))) y y x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_x (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) (nest23_tri tie_refl tie_meet tie_cong (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) tie_N23_x tie_N23_x (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y)) y x x x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet (nest12_tri tie_refl tie_meet tie_cong tie_N12_y tie_N12_y tie_N23_y tie_N23_y tie_N23_y) (nest23_tri tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_N23_y tie_N23_y) x x x x)
    (tie_push tie_refl tie_cong (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x x y y))
    (tie_trans tie_refl tie_meet ((tie_B_xyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y) x)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y x y y z)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_push tie_refl tie_cong (tie_F_xyyy z)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y z z)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y z z))))
    (tie_trans tie_refl tie_meet (tie_cong ((tie_B_xyyy tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_F_xyyy tie_pbB_y) y) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y z z)
    (tie_lift_x tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z z z))))))
    (tie_back tie_refl tie_meet ((tie_SF_x_y tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_pbF_z) (tri z z z)))))))))) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_z tie_N23_z z z x y)))))) (tie_refl y))
    (tie_N23_x z z y y)))))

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

include tie_refl tie_meet in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart`: `yyx ~ xxy` -/
theorem collapse_xxy_yyx_1 (h : R (tri x x y) (tri y y x)) :
    R (tri y y x)
      (tri x x y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart`: `xxxzz ~ xxyxx` -/
theorem collapse_xxy_yyx_2 (h : R (tri x x y) (tri y y x)) :
    R (tri x x (tri x z z))
      (tri x x (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_yyx_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart`: `yxx ~ xzz` -/
theorem collapse_xxy_yyx_3 (h : R (tri x x y) (tri y y x)) :
    R (tri y x x)
      (tri x z z) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xxy_yyx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart`: `yxxyy ~ zyyyy` -/
theorem collapse_xxy_yyx_4 (h : R (tri x x y) (tri y y x)) :
    R (tri y x (tri x y y))
      (tri z y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_yyx_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x y x y y))))
    (tie_back tie_refl tie_meet (tie_F_zyyy y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart`: `zyy ~ xzz` -/
theorem collapse_xxy_yyx_5 (h : R (tri x x y) (tri y y x)) :
    R (tri z y y)
      (tri x z z) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)
    (tie_trans tie_refl tie_meet (collapse_xxy_yyx_4 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zyyy h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y))))))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xxy_yyx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x h))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart`: `xyyxx ~ zxxxx` -/
theorem collapse_xxy_yyx_6 (h : R (tri x x y) (tri y y x)) :
    R (tri x y (tri y x x))
      (tri z x (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_yyx_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_x x x y x)))
    (tie_back tie_refl tie_meet (tie_F_zxxx x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart`: `zxx ~ xyy` -/
theorem collapse_xxy_yyx_7 (h : R (tri x x y) (tri y y x)) :
    R (tri z x x)
      (tri x y y) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)
    (tie_trans tie_refl tie_meet (collapse_xxy_yyx_6 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_F_zxxx h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart`: `yyxxx ~ yyyyz` -/
theorem collapse_xxy_yyx_8 (h : R (tri x x y) (tri y y x)) :
    R (tri y y (tri x x x))
      (tri y y (tri y y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_yyx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h) (tie_refl x))
    (tie_N23_z y x z x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_pbF_x tie_pbB_x tie_pbB_y h) (tie_refl x))
    (tie_N23_z y x z x)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_yyx_1 tie_refl tie_meet h))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_yyx_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h) (tie_refl y))
    (tie_N23_y y x y y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart`: `xxyxx ~ yyzxx` -/
theorem collapse_xxy_yyx_9 (h : R (tri x x y) (tri y y x)) :
    R (tri x x (tri y x x))
      (tri y y (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_yyx_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_yyx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h) (tie_refl x) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_pbF_x tie_pbB_x tie_pbB_y h) (tie_refl x) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xxy_yyx_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_x z x y z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_yyx_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_yyx_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_yyx_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xxy_yyx_10 (h : R (tri x x y) (tri y y x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_xxy_yyx_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbB_x tie_pbB_y h))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)
    (tie_trans tie_refl tie_meet (collapse_xxy_yyx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbB_x tie_pbB_y h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yyx` of `nine_apart` ties `x` and `y` -/
theorem collapse_xxy_yyx (h : R (tri x x y) (tri y y x)) :
    R x
      y :=
  (tie_pbF_x (collapse_xxy_yyx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `xxy ~ yxy` of `nine_apart`: `yxy ~ xxy` -/
theorem collapse_xxy_yxy_1 (h : R (tri x x y) (tri y x y)) :
    R (tri y x y)
      (tri x x y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N23_x in
/-- the cube law with the pair `xxy ~ yxy` of `nine_apart`: `xxxyy ~ xyxyy` -/
theorem collapse_xxy_yxy_2 (h : R (tri x x y) (tri y x y)) :
    R (tri x x (tri x y y))
      (tri x y (tri x y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x y y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_yxy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x x x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yxy` of `nine_apart`: `xyx ~ xxx` -/
theorem collapse_xxy_yxy_3 (h : R (tri x x y) (tri y x y)) :
    R (tri x y x)
      (tri x x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)
    (tie_trans tie_refl tie_meet (collapse_xxy_yxy_2 tie_refl tie_meet tie_cong tie_N23_x h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_yxxx in
/-- the cube law with the pair `xxy ~ yxy` of `nine_apart`: `xxxxy ~ xxxzy` -/
theorem collapse_xxy_yxy_4 (h : R (tri x x y) (tri y x y)) :
    R (tri x x (tri x x y))
      (tri x x (tri x z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_yxy_1 tie_refl tie_meet h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_yxy_1 tie_refl tie_meet h) (tie_refl x) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x y)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_yxy_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_yxxx tie_pbF_x in
/-- the cube law with the pair `xxy ~ yxy` of `nine_apart`: `xzy ~ xxy` -/
theorem collapse_xxy_yxy_5 (h : R (tri x x y) (tri y x y)) :
    R (tri x z y)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xxy_yxy_4 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_yxxx h)))

include tie_refl tie_meet tie_cong tie_N23_x in
/-- the cube law with the pair `xxy ~ yxy` of `nine_apart`: `zxxyy ~ zyxyy` -/
theorem collapse_xxy_yxy_6 (h : R (tri x x y) (tri y x y)) :
    R (tri z x (tri x y y))
      (tri z y (tri x y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xxy_yxy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x z x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yxy` of `nine_apart`: `zyx ~ zxx` -/
theorem collapse_xxy_yxy_7 (h : R (tri x x y) (tri y x y)) :
    R (tri z y x)
      (tri z x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y y)
    (tie_trans tie_refl tie_meet (collapse_xxy_yxy_6 tie_refl tie_meet tie_cong tie_N23_x h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yxy` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_xxy_yxy_8 (h : R (tri x x y) (tri y x y)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_yxy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_y h) (tie_refl x))
    (tie_N23_x x x x x))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_yxy_5 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_yxxx tie_pbF_x h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_yxy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_pbB_y h) (tie_refl x))
    (tie_N23_x x z x x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yxy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xxy_yxy_9 (h : R (tri x x y) (tri y x y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_xxy_yxy_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ yxy` of `nine_apart` ties `x` and `y` -/
theorem collapse_xxy_yxy (h : R (tri x x y) (tri y x y)) :
    R x
      y :=
  (tie_pbF_x (collapse_xxy_yxy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart`: `zyz ~ xxy` -/
theorem collapse_xxy_zyz_1 (h : R (tri x x y) (tri z y z)) :
    R (tri z y z)
      (tri x x y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart`: `zyzyy ~ xxyyy` -/
theorem collapse_xxy_zyz_2 (h : R (tri x x y) (tri z y z)) :
    R (tri z y (tri z y y))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyz_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart`: `xzxxzzz ~ yyyxxzz` -/
theorem collapse_xxy_zyz_3 (h : R (tri x x y) (tri z y z)) :
    R (tri x z (tri x x (tri z z z)))
      (tri y y (tri y x (tri x z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri z z (tri y x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xzzz y)))
    (tie_trans tie_refl tie_meet (tie_F_xzzz (tri z y y))
    (tie_push tie_refl tie_cong (collapse_xxy_zyz_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z z (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y (tri y y (tri z x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xyyy z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x y y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y z z))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x z z)))))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart`: `xxzyz ~ xxxxy` -/
theorem collapse_xxy_zyz_4 (h : R (tri x x y) (tri z y z)) :
    R (tri x x (tri z y z))
      (tri x x (tri x x y)) :=
  (tie_push tie_refl tie_cong (collapse_xxy_zyz_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart`: `zyzxx ~ xxyxx` -/
theorem collapse_xxy_zyz_5 (h : R (tri x x y) (tri z y z)) :
    R (tri z y (tri z x x))
      (tri x x (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyz_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart`: `xxxxxyy ~ xxxzxxz` -/
theorem collapse_xxy_zyz_6 (h : R (tri x x y) (tri z y z)) :
    R (tri x x (tri x x (tri x y y)))
      (tri x x (tri x z (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x z z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_zyz_4 tie_refl tie_meet tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri y z y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) x x (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z y)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z (tri y z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) z x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri x x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_zyz_5 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x y x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x x)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri x y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) y x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart`: `yyyxx ~ zzxxx` -/
theorem collapse_xxy_zyz_7 (h : R (tri x x y) (tri z y z)) :
    R (tri y y (tri y x x))
      (tri z z (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_xxy_zyz_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x z z))))))))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xxy_zyz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart`: `zzxxx ~ zzyyy` -/
theorem collapse_xxy_zyz_8 (h : R (tri x x y) (tri z y z)) :
    R (tri z z (tri x x x))
      (tri z z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y)))
    (tie_pbF_x (collapse_xxy_zyz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_xxy_zyz_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x z z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart`: `xxxyy ~ zzyyy` -/
theorem collapse_xxy_zyz_9 (h : R (tri x x y) (tri z y z)) :
    R (tri x x (tri x y y))
      (tri z z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_x (collapse_xxy_zyz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h))
    (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_xxy_zyz_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x z z))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart`: `zzx ~ zzy` -/
theorem collapse_xxy_zyz_10 (h : R (tri x x y) (tri z y z)) :
    R (tri z z x)
      (tri z z y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)
    (tie_trans tie_refl tie_meet (collapse_xxy_zyz_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_xxy_zyz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_z h)))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)
    (tie_trans tie_refl tie_meet (collapse_xxy_zyz_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xxy ~ zyz` of `nine_apart` ties `x` and `y` -/
theorem collapse_xxy_zyz (h : R (tri x x y) (tri z y z)) :
    R x
      y :=
  (tie_pbF_z (collapse_xxy_zyz_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `zyy ~ xxy` -/
theorem collapse_xxy_zyy_1 (h : R (tri x x y) (tri z y y)) :
    R (tri z y y)
      (tri x x y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `xxzyy ~ xxxxy` -/
theorem collapse_xxy_zyy_2 (h : R (tri x x y) (tri z y y)) :
    R (tri x x (tri z y y))
      (tri x x (tri x x y)) :=
  (tie_push tie_refl tie_cong (collapse_xxy_zyy_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_zyyy in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `yyyxy ~ xxyyy` -/
theorem collapse_xxy_zyy_3 (h : R (tri x x y) (tri z y y)) :
    R (tri y y (tri y x y))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `xyyyx ~ xxxyy` -/
theorem collapse_xxy_zyy_4 (h : R (tri x x y) (tri z y y)) :
    R (tri x y (tri y y x))
      (tri x x (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x x x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `xxxxxyy ~ xxxyzyy` -/
theorem collapse_xxy_zyy_5 (h : R (tri x x y) (tri z y y)) :
    R (tri x x (tri x x (tri x y y)))
      (tri x x (tri x y (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_zyy_2 tie_refl tie_meet tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x y)) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y y) x z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_zyyy h) (tie_refl z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y z x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri y z x)))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_zyy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `zzxxxyz ~ zzxxxzx` -/
theorem collapse_xxy_zyy_6 (h : R (tri x x y) (tri z y y)) :
    R (tri z z (tri x x (tri x y z)))
      (tri z z (tri x x (tri x z x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri z x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_zyy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y z x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h) (tie_refl z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y z x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y z x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x)))))))))

include tie_refl tie_meet tie_cong tie_F_zxxx in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `xxxyy ~ zxzyy` -/
theorem collapse_xxy_zyy_7 (h : R (tri x x y) (tri z y y)) :
    R (tri x x (tri x y y))
      (tri z x (tri z y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_zyy_1 tie_refl tie_meet h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_zxxx tie_pbB_y in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `zxz ~ xxx` -/
theorem collapse_xxy_zyy_8 (h : R (tri x x y) (tri z y y)) :
    R (tri z x z)
      (tri x x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)
    (tie_trans tie_refl tie_meet (collapse_xxy_zyy_7 tie_refl tie_meet tie_cong tie_F_zxxx h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `yyyxyxy ~ yyyxzxz` -/
theorem collapse_xxy_zyy_9 (h : R (tri x x y) (tri z y y)) :
    R (tri y y (tri y x (tri y x y)))
      (tri y y (tri y x (tri z x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x y)) (tie_refl x) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri y x y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_F_zyyy h) (tie_refl x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x y)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) y y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_2 tie_refl tie_meet tie_cong h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri z x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xxy_zyy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y x z)))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri z x z)))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `yyyxy ~ yyyzz` -/
theorem collapse_xxy_zyy_10 (h : R (tri x x y) (tri z y y)) :
    R (tri y y (tri y x y))
      (tri y y (tri y z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x)))))))
    (tie_F_xyyy z)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `yzz ~ yxy` -/
theorem collapse_xxy_zyy_11 (h : R (tri x x y) (tri z y y)) :
    R (tri y z z)
      (tri y x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xxy_zyy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `zxxyy ~ zzyyy` -/
theorem collapse_xxy_zyy_12 (h : R (tri x x y) (tri z y y)) :
    R (tri z x (tri x y y))
      (tri z z (tri y y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xxy_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x z x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_y in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `zzy ~ zxx` -/
theorem collapse_xxy_zyy_13 (h : R (tri x x y) (tri z y y)) :
    R (tri z z y)
      (tri z x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y y)
    (tie_trans tie_refl tie_meet (collapse_xxy_zyy_12 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `zyyxx ~ xxyxx` -/
theorem collapse_xxy_zyy_14 (h : R (tri x x y) (tri z y y)) :
    R (tri z y (tri y x x))
      (tri x x (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `xxxxxzz ~ xxxyzzz` -/
theorem collapse_xxy_zyy_15 (h : R (tri x x y) (tri z y y)) :
    R (tri x x (tri x x (tri x z z)))
      (tri x x (tri x y (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_14 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y h) (tie_refl x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri x x z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z z z)))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `xxxyy ~ xzyyy` -/
theorem collapse_xxy_zyy_16 (h : R (tri x x y) (tri z y y)) :
    R (tri x x (tri x y y))
      (tri x z (tri y y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_zyy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x x x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_y in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `xzy ~ xxx` -/
theorem collapse_xxy_zyy_17 (h : R (tri x x y) (tri z y y)) :
    R (tri x z y)
      (tri x x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)
    (tie_trans tie_refl tie_meet (collapse_xxy_zyy_16 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_xxy_zyy_18 (h : R (tri x x y) (tri z y y)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x y y)))
    (tie_trans tie_refl tie_meet (collapse_xxy_zyy_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z y y)))))))
    (tie_pbF_z (collapse_xxy_zyy_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_zyy_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_zxxx tie_pbB_y h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xxy_zyy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_zyy_11 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_11 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z z))))
    (tie_F_yzzz z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_zyy_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_zxxx tie_pbB_y h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xxy_zyy_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_y h) (tie_refl x))
    (tie_N23_x z z x x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz x))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xxy_zyy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_y h) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_zyy_11 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_zyy_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_y h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xxy_zyy_19 (h : R (tri x x y) (tri z y y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_xxy_zyy_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ zyy` of `nine_apart` ties `x` and `y` -/
theorem collapse_xxy_zyy (h : R (tri x x y) (tri z y y)) :
    R x
      y :=
  (tie_pbF_x (collapse_xxy_zyy_19 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `xxz ~ xxy` -/
theorem collapse_xxy_xxz_1 (h : R (tri x x y) (tri x x z)) :
    R (tri x x z)
      (tri x x y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N23_x in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `xxxzy ~ xxxyy` -/
theorem collapse_xxy_xxz_2 (h : R (tri x x y) (tri x x z)) :
    R (tri x x (tri x z y))
      (tri x x (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_xxz_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x x x y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `yyxxxyx ~ yyxxxyy` -/
theorem collapse_xxy_xxz_3 (h : R (tri x x y) (tri x x z)) :
    R (tri y y (tri x x (tri x y x)))
      (tri y y (tri x x (tri x y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_xxz_2 tie_refl tie_meet tie_cong tie_N23_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xxz_2 tie_refl tie_meet tie_cong tie_N23_x h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x)))))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_xxz_2 tie_refl tie_meet tie_cong tie_N23_x h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x y y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `yyxxxyx ~ yyyxzzz` -/
theorem collapse_xxy_xxz_4 (h : R (tri x x y) (tri x x z)) :
    R (tri y y (tri x x (tri x y x)))
      (tri y y (tri y x (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_xxz_2 tie_refl tie_meet tie_cong tie_N23_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xxz_2 tie_refl tie_meet tie_cong tie_N23_x h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xxz_2 tie_refl tie_meet tie_cong tie_N23_x h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y y)))))
    (tie_push tie_refl tie_cong (tie_F_xyyy y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z y y z y)))))
    (tie_trans tie_refl tie_meet (tie_F_xyyy (tri z z y))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri y x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) x z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) z z y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) z z (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z (tri z z (tri y x x))))))))))))))

include tie_refl tie_meet tie_pbF_x in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `z ~ y` -/
theorem collapse_xxy_xxz_5 (h : R (tri x x y) (tri x x z)) :
    R z
      y :=
  (tie_back tie_refl tie_meet (tie_pbF_x (tie_back tie_refl tie_meet (collapse_xxy_xxz_1 tie_refl tie_meet h))))

include tie_refl tie_meet tie_cong tie_pbF_x in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `zxy ~ yxy` -/
theorem collapse_xxy_xxz_6 (h : R (tri x x y) (tri x x z)) :
    R (tri z x y)
      (tri y x y) :=
  (tie_cong (collapse_xxy_xxz_5 (tri := tri) tie_refl tie_meet tie_pbF_x h) (tie_refl x) (tie_refl y))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `yyxxz ~ yyxxy` -/
theorem collapse_xxy_xxz_7 (h : R (tri x x y) (tri x x z)) :
    R (tri y y (tri x x z))
      (tri y y (tri x x y)) :=
  (tie_push tie_refl tie_cong (collapse_xxy_xxz_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `zzxxyyy ~ zzyxyyy` -/
theorem collapse_xxy_xxz_8 (h : R (tri x x y) (tri x x z)) :
    R (tri z z (tri x x (tri y y y)))
      (tri z z (tri y x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z z (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y (tri y y (tri z x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xyyy z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x y y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y z z))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x z z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x y x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_xxz_7 tie_refl tie_meet tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x y x y z)))))
    (tie_back tie_refl tie_meet (tie_F_zyyy (tri x y z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x y y y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y y z)))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z (tri y x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) x y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z y)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y y z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z z (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y y (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y y (tri z x x)))))))))))))

include tie_refl tie_meet tie_cong tie_pbF_x in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `zxx ~ yxx` -/
theorem collapse_xxy_xxz_9 (h : R (tri x x y) (tri x x z)) :
    R (tri z x x)
      (tri y x x) :=
  (tie_cong (collapse_xxy_xxz_5 (tri := tri) tie_refl tie_meet tie_pbF_x h) (tie_refl x) (tie_refl x))

include tie_refl tie_meet tie_cong tie_pbF_x in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `zyx ~ yyx` -/
theorem collapse_xxy_xxz_10 (h : R (tri x x y) (tri x x z)) :
    R (tri z y x)
      (tri y y x) :=
  (tie_cong (collapse_xxy_xxz_5 (tri := tri) tie_refl tie_meet tie_pbF_x h) (tie_refl y) (tie_refl x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_xxy_xxz_11 (h : R (tri x x y) (tri x x z)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_xxz_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x x z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_xxz_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_x x x y y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xxy_xxz_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_pbB_x h)))
    (tie_pbF_y (collapse_xxy_xxz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri y x x)))))))
    (tie_trans tie_refl tie_meet (tie_F_yzzz y)
    (tie_push tie_refl tie_cong (collapse_xxy_xxz_6 tie_refl tie_meet tie_cong tie_pbF_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_xxy_xxz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri y y y))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xxy_xxz_9 tie_refl tie_meet tie_cong tie_pbF_x h) (tie_refl y))
    (tie_N23_x z y x y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xxz_10 tie_refl tie_meet tie_cong tie_pbF_x h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xxy_xxz_12 (h : R (tri x x y) (tri x x z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_xxy_xxz_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xxy ~ xxz` of `nine_apart` ties `x` and `y` -/
theorem collapse_xxy_xxz (h : R (tri x x y) (tri x x z)) :
    R x
      y :=
  (tie_pbF_x (collapse_xxy_xxz_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xzz ~ xxy` -/
theorem collapse_xxy_xzz_1 (h : R (tri x x y) (tri x z z)) :
    R (tri x z z)
      (tri x x y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xzzxx ~ xxyxx` -/
theorem collapse_xxy_xzz_2 (h : R (tri x x y) (tri x z z)) :
    R (tri x z (tri z x x))
      (tri x x (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xzz_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xxzzz ~ xxxyz` -/
theorem collapse_xxy_xzz_3 (h : R (tri x x y) (tri x z z)) :
    R (tri x x (tri z z z))
      (tri x x (tri x y z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_xzz_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_x x x y z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xxxxxzz ~ xzxxzzz` -/
theorem collapse_xxy_xzz_4 (h : R (tri x x y) (tri x z z)) :
    R (tri x x (tri x x (tri x z z)))
      (tri x z (tri x x (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xzz_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z h) (tie_refl x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri x x z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_xzz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h)))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xxxzz ~ xxxxy` -/
theorem collapse_xxy_xzz_5 (h : R (tri x x y) (tri x z z)) :
    R (tri x x (tri x z z))
      (tri x x (tri x x y)) :=
  (tie_push tie_refl tie_cong (collapse_xxy_xzz_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xxxxxyz ~ xxxzxxz` -/
theorem collapse_xxy_xzz_6 (h : R (tri x x y) (tri x z z)) :
    R (tri x x (tri x x (tri x y z)))
      (tri x x (tri x z (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_xzz_5 tie_refl tie_meet tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_xzz_5 tie_refl tie_meet tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x z) x x (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x z)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri z z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x z) z x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri x x (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_xzz_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x y x x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) x x (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x x)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri x y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x x) y x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x x z))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xxxyzyy ~ xxxzxyy` -/
theorem collapse_xxy_xzz_7 (h : R (tri x x y) (tri x z z)) :
    R (tri x x (tri x y (tri z y y)))
      (tri x x (tri x z (tri x y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xzz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z y y))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_xzz_5 tie_refl tie_meet tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y)))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xxxzxxx ~ yyzyxxx` -/
theorem collapse_xxy_xzz_8 (h : R (tri x x y) (tri x z z)) :
    R (tri x x (tri x z (tri x x x)))
      (tri y y (tri z y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_xzz_5 tie_refl tie_meet tie_cong h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xzz_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z h) (tie_refl x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri x x z))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl y) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xzz_5 tie_refl tie_meet tie_cong h) (tie_refl y) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y z))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x x (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y z)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri z y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) y x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri x x (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xxxyz ~ xxyzy` -/
theorem collapse_xxy_xzz_9 (h : R (tri x x y) (tri x z z)) :
    R (tri x x (tri x y z))
      (tri x x (tri y z y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xxy_xzz_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_x x x y z))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xzz_1 tie_refl tie_meet h) (tie_refl z) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z y)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `yzy ~ xyz` -/
theorem collapse_xxy_xzz_10 (h : R (tri x x y) (tri x z z)) :
    R (tri y z y)
      (tri x y z) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xxy_xzz_9 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_x in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `zzz ~ xyz` -/
theorem collapse_xxy_xzz_11 (h : R (tri x x y) (tri x z z)) :
    R (tri z z z)
      (tri x y z) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (tie_back tie_refl tie_meet (collapse_xxy_xzz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h))))

include tie_refl tie_meet tie_cong tie_F_yxxx in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `yxxzz ~ xxxzy` -/
theorem collapse_xxy_xzz_12 (h : R (tri x x y) (tri x z z)) :
    R (tri y x (tri x z z))
      (tri x x (tri x z y)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_xzz_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xxxxyzz ~ yzyxxzz` -/
theorem collapse_xxy_xzz_13 (h : R (tri x x y) (tri x z z)) :
    R (tri x x (tri x x (tri y z z)))
      (tri y z (tri y x (tri x z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_xzz_5 tie_refl tie_meet tie_cong h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x x y))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl x) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z x y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z x y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xzz_5 tie_refl tie_meet tie_cong h) (tie_refl x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x x y))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_xzz_5 tie_refl tie_meet tie_cong h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri z z (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri z z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x z z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_xzz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x z y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xxy_xzz_12 tie_refl tie_meet tie_cong tie_F_yxxx h)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_xxy_xzz_14 (h : R (tri x x y) (tri x z z)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x z z)))
    (tie_trans tie_refl tie_meet (collapse_xxy_xzz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z z)))))))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xxy_xzz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z y y)))
    (tie_trans tie_refl tie_meet (collapse_xxy_xzz_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_xzzz h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x y y)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x x x)))
    (tie_trans tie_refl tie_meet (collapse_xxy_xzz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_xzz_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_x tie_pbB_x h) (tie_refl x))
    (tie_N23_y y x z x))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xxy_xzz_11 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_x h) (tie_refl x))
    (tie_N23_y y x z x))))
    (tie_F_yzzz x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xzz_11 tie_refl tie_meet tie_cong tie_N23_x tie_N23_z tie_pbF_x h) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xxy_xzz_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_pbF_x tie_pbB_x h) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y x x))))
    (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y z z)))
    (tie_trans tie_refl tie_meet (collapse_xxy_xzz_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri x z z))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xxy_xzz_15 (h : R (tri x x y) (tri x z z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_xxy_xzz_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xxy ~ xzz` of `nine_apart` ties `x` and `y` -/
theorem collapse_xxy_xzz (h : R (tri x x y) (tri x z z)) :
    R x
      y :=
  (tie_pbF_x (collapse_xxy_xzz_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart`: `yyx ~ xyx` -/
theorem collapse_xyx_yyx_1 (h : R (tri x y x) (tri y y x)) :
    R (tri y y x)
      (tri x y x) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart`: `xxxzz ~ xxxxz` -/
theorem collapse_xyx_yyx_2 (h : R (tri x y x) (tri y y x)) :
    R (tri x x (tri x z z))
      (tri x x (tri x x z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yyx_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart`: `xxxxxzz ~ xxxxzzz` -/
theorem collapse_xyx_yyx_3 (h : R (tri x y x) (tri y y x)) :
    R (tri x x (tri x x (tri x z z)))
      (tri x x (tri x x (tri z z z))) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_yyx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart`: `xzz ~ xxz` -/
theorem collapse_xyx_yyx_4 (h : R (tri x y x) (tri y y x)) :
    R (tri x z z)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (tie_back tie_refl tie_meet (collapse_xyx_yyx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart`: `xzyyy ~ yzyyy` -/
theorem collapse_xyx_yyx_5 (h : R (tri x y x) (tri y y x)) :
    R (tri x z (tri y y y))
      (tri y z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y x x))))))))
    (tie_push tie_refl tie_cong (collapse_xyx_yyx_1 tie_refl tie_meet h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yyx_1 tie_refl tie_meet h) (tie_refl y) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_yyx_1 tie_refl tie_meet h)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri y x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart`: `yzy ~ xzy` -/
theorem collapse_xyx_yyx_6 (h : R (tri x y x) (tri y y x)) :
    R (tri y z y)
      (tri x z y) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)
    (tie_trans tie_refl tie_meet (collapse_xyx_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y))))))

include tie_refl tie_meet tie_cong tie_N23_y in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart`: `xxyxx ~ xyyxx` -/
theorem collapse_xyx_yyx_7 (h : R (tri x y x) (tri y y x)) :
    R (tri x x (tri y x x))
      (tri x y (tri y x x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_yyx_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_y x x x x))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_x in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart`: `xyy ~ xxy` -/
theorem collapse_xyx_yyx_8 (h : R (tri x y x) (tri y y x)) :
    R (tri x y y)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)
    (tie_trans tie_refl tie_meet (collapse_xyx_yyx_7 tie_refl tie_meet tie_cong tie_N23_y h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_xyx_yyx_9 (h : R (tri x y x) (tri y y x)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x z z)))
    (tie_trans tie_refl tie_meet (collapse_xyx_yyx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yyx_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_yyx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h) (tie_refl z))
    (tie_N23_x x x z z)))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yyx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_yyx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h) (tie_refl y))
    (tie_N23_x x x z y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_yyx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x tie_pbB_y h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yyx_8 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_x h) (tie_refl z) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z y)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_yyx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x tie_pbB_y h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yyx_1 tie_refl tie_meet h) (tie_refl z) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_yyx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zyyy tie_pbB_x tie_pbB_y h)))
    (tie_back tie_refl tie_meet (tie_F_xyyy y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yyx_8 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_yyx_8 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_x h) (tie_refl y))
    (tie_N23_x x x y y)))
    (tie_push tie_refl tie_cong (collapse_xyx_yyx_8 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_x h)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xyx_yyx_10 (h : R (tri x y x) (tri y y x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_xyx_yyx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyx ~ yyx` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyx_yyx (h : R (tri x y x) (tri y y x)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyx_yyx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `yxx ~ xyx` -/
theorem collapse_xyx_yxx_1 (h : R (tri x y x) (tri y x x)) :
    R (tri y x x)
      (tri x y x) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `xxyxx ~ xyxxx` -/
theorem collapse_xyx_yxx_2 (h : R (tri x y x) (tri y x x)) :
    R (tri x x (tri y x x))
      (tri x y (tri x x x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_yxx_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_y x x x x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_x in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `xyx ~ xxy` -/
theorem collapse_xyx_yxx_3 (h : R (tri x y x) (tri y x x)) :
    R (tri x y x)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)
    (tie_trans tie_refl tie_meet (collapse_xyx_yxx_2 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `xxxzx ~ xxxxz` -/
theorem collapse_xyx_yxx_4 (h : R (tri x y x) (tri y x x)) :
    R (tri x x (tri x z x))
      (tri x x (tri x x z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yxx_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `yyxxxxz ~ yyxxxzy` -/
theorem collapse_xyx_yxx_5 (h : R (tri x y x) (tri y x x)) :
    R (tri y y (tri x x (tri x x z)))
      (tri y y (tri x x (tri x z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x x z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_yxx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x z z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yxx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `xxxyx ~ xxxxz` -/
theorem collapse_xyx_yxx_6 (h : R (tri x y x) (tri y x x)) :
    R (tri x x (tri x y x))
      (tri x x (tri x x z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_yxx_1 tie_refl tie_meet h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_yxx_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_y x x x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `yyxxxxz ~ yyyyzzz` -/
theorem collapse_xyx_yxx_7 (h : R (tri x y x) (tri y x x)) :
    R (tri y y (tri x x (tri x x z)))
      (tri y y (tri y y (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x x z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_yxx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yxx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yxx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z))))))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyx_yxx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x x z))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_yxx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y x))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri y y (tri z x x))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y z z)))))))))

include tie_refl tie_meet tie_cong tie_F_zxxx in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `xxyxx ~ zxxxx` -/
theorem collapse_xyx_yxx_8 (h : R (tri x y x) (tri y x x)) :
    R (tri x x (tri y x x))
      (tri z x (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_yxx_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_F_zxxx x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `zxx ~ xxy` -/
theorem collapse_xyx_yxx_9 (h : R (tri x y x) (tri y x x)) :
    R (tri z x x)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)
    (tie_trans tie_refl tie_meet (collapse_xyx_yxx_8 tie_refl tie_meet tie_cong tie_F_zxxx h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_xyx_yxx_10 (h : R (tri x y x) (tri y x x)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_yxx_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_y y x x x)))
    (tie_push tie_refl tie_cong (collapse_xyx_yxx_1 tie_refl tie_meet h)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yxx_1 tie_refl tie_meet h) (tie_refl y) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y x)))
    (tie_push tie_refl tie_cong (collapse_xyx_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yxx_1 tie_refl tie_meet h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xyx_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz tie_pbB_x h)))
    (tie_pbF_y (collapse_xyx_yxx_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))
    (tie_F_yzzz x))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_yxx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyx_yxx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h) (tie_refl y))
    (tie_N23_x z x y y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yxx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_yxx_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y x x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_x h) (tie_refl y))
    (tie_N23_x y x y y))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_yxx_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y y x x y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xyx_yxx_11 (h : R (tri x y x) (tri y x x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_xyx_yxx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_x h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyx ~ yxx` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyx_yxx (h : R (tri x y x) (tri y x x)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyx_yxx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbB_x h))

include tie_refl tie_meet in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `zzy ~ xyx` -/
theorem collapse_xyx_zzy_1 (h : R (tri x y x) (tri z z y)) :
    R (tri z z y)
      (tri x y x) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xxzzy ~ xxxyx` -/
theorem collapse_xyx_zzy_2 (h : R (tri x y x) (tri z z y)) :
    R (tri x x (tri z z y))
      (tri x x (tri x y x)) :=
  (tie_push tie_refl tie_cong (collapse_xyx_zzy_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xxzxxxx ~ xyyzxxx` -/
theorem collapse_xyx_zzy_3 (h : R (tri x y x) (tri z z y)) :
    R (tri x x (tri z x (tri x x x)))
      (tri x y (tri y z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx x))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_zzy_2 tie_refl tie_meet tie_cong h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) z x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri x x (tri x x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xyyzx ~ xxzxx` -/
theorem collapse_xyx_zzy_4 (h : R (tri x y x) (tri z z y)) :
    R (tri x y (tri y z x))
      (tri x x (tri z x x)) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x z) x x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri x x x)))
    (tie_trans tie_refl tie_meet (collapse_xyx_zzy_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri x x x))))))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `yyzzy ~ yyxyx` -/
theorem collapse_xyx_zzy_5 (h : R (tri x y x) (tri z z y)) :
    R (tri y y (tri z z y))
      (tri y y (tri x y x)) :=
  (tie_push tie_refl tie_cong (collapse_xyx_zzy_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xzzyy ~ xxyxy` -/
theorem collapse_xyx_zzy_6 (h : R (tri x y x) (tri z z y)) :
    R (tri x z (tri z y y))
      (tri x x (tri y x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_zzy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y x x x y)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `yyyxyxz ~ yyyzxxy` -/
theorem collapse_xyx_zzy_7 (h : R (tri x y x) (tri z z y)) :
    R (tri y y (tri y x (tri y x z)))
      (tri y y (tri y z (tri x x y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z y z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_zzy_5 tie_refl tie_meet tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y x x z))))))
    (tie_back tie_refl tie_meet (tie_F_xyyy (tri z y z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y y z))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri y x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) x y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x y)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y y z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y y (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y y (tri z x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) y y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_zzy_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri y y y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x y y x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y x y))))))
    (tie_F_xyyy (tri x x y)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `yzxxy ~ yxyxz` -/
theorem collapse_xyx_zzy_8 (h : R (tri x y x) (tri z z y)) :
    R (tri y z (tri x x y))
      (tri y x (tri y x z)) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xyx_zzy_7 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `zzyxx ~ xxxxz` -/
theorem collapse_xyx_zzy_9 (h : R (tri x y x) (tri z z y)) :
    R (tri z z (tri y x x))
      (tri x x (tri x x z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_zzy_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xxxyxzz ~ xyyzzzz` -/
theorem collapse_xyx_zzy_10 (h : R (tri x y x) (tri z z y)) :
    R (tri x x (tri x y (tri x z z)))
      (tri x y (tri y z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x z z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z z (tri y x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x z y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyx_zzy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri x x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z z z x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x z z x z))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xyyzz ~ xxxyx` -/
theorem collapse_xyx_zzy_11 (h : R (tri x y x) (tri z z y)) :
    R (tri x y (tri y z z))
      (tri x x (tri x y x)) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x z z)))
    (tie_trans tie_refl tie_meet (collapse_xyx_zzy_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) z z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri z z z))))))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `zyzzy ~ zyxyx` -/
theorem collapse_xyx_zzy_12 (h : R (tri x y x) (tri z z y)) :
    R (tri z y (tri z z y))
      (tri z y (tri x y x)) :=
  (tie_push tie_refl tie_cong (collapse_xyx_zzy_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xyxyzzz ~ xzzxzzz` -/
theorem collapse_xyx_zzy_13 (h : R (tri x y x) (tri z z y)) :
    R (tri x y (tri x y (tri z z z)))
      (tri x z (tri z x (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z y x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xzzz (tri x y x))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_zzy_12 tie_refl tie_meet tie_cong h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri z z y)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri z x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) x z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z z)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z z y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z z (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z z (tri y x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xzzxz ~ xyxyz` -/
theorem collapse_xyx_zzy_14 (h : R (tri x y x) (tri z z y)) :
    R (tri x z (tri z x z))
      (tri x y (tri x y z)) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_xyx_zzy_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri z z z))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xxxxxzx ~ xxxxyyz` -/
theorem collapse_xyx_zzy_15 (h : R (tri x y x) (tri z z y)) :
    R (tri x x (tri x x (tri x z x)))
      (tri x x (tri x x (tri y y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x z (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_zzy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) x x (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z z)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri z y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) y x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri x x (tri x x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xxyyz ~ xxxzx` -/
theorem collapse_xyx_zzy_16 (h : R (tri x y x) (tri z z y)) :
    R (tri x x (tri y y z))
      (tri x x (tri x z x)) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyx_zzy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xxxxzzz ~ xxyxyyx` -/
theorem collapse_xyx_zzy_17 (h : R (tri x y x) (tri z z y)) :
    R (tri x x (tri x x (tri z z z)))
      (tri x x (tri y x (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x (tri x x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) y y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_zzy_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) x y x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri y y x))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `zxyxy ~ xxzzz` -/
theorem collapse_xyx_zzy_18 (h : R (tri x y x) (tri z z y)) :
    R (tri z x (tri y x y))
      (tri x x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyx_zzy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y z x x y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz y))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x))))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `yzzyz ~ yxyxz` -/
theorem collapse_xyx_zzy_19 (h : R (tri x y x) (tri z z y)) :
    R (tri y z (tri z y z))
      (tri y x (tri y x z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_zzy_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_y y x x z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `zzxxzzz ~ zzzxzzx` -/
theorem collapse_xyx_zzy_20 (h : R (tri x y x) (tri z z y)) :
    R (tri z z (tri x x (tri z z z)))
      (tri z z (tri z x (tri z z x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_zzy_18 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_F_yzzz (tri y x y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y z z x y))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri y x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) x z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x y)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) z z y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) z z (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z (tri z z (tri y x x))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_zzy_19 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri z z z)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z (tri z y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) y z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z z)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) z z x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) z z (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri z z (tri x x x)))))))))
    (tie_F_yzzz (tri z z x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xxyyyxx ~ zxzzxxx` -/
theorem collapse_xyx_zzy_21 (h : R (tri x y x) (tri z z y)) :
    R (tri x x (tri y y (tri y x x)))
      (tri z x (tri z z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy x)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) y y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri z y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) y y (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x z)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri z z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) z y (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y (tri y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_zzy_2 tie_refl tie_meet tie_cong h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x y y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) x x (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x z)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x (tri z z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) z x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x x (tri x x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `yxyyx ~ xxyyy` -/
theorem collapse_xyx_zzy_22 (h : R (tri x y x) (tri z z y)) :
    R (tri y x (tri y y x))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyx_zzy_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_pbF_z (collapse_xyx_zzy_20 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (collapse_xyx_zzy_21 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x z (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xxxxxyy ~ xxxxyyy` -/
theorem collapse_xyx_zzy_23 (h : R (tri x y x) (tri z z y)) :
    R (tri x x (tri x x (tri x y y)))
      (tri x x (tri x x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) z x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_zzy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri x x y)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_zzy_8 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbF_y tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri z z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z y z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_zzy_5 tie_refl tie_meet tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri x y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y x x z))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z z)) (tie_refl y) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) z y z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_zzy_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h) (tie_refl y) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl y) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x y z)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_zzy_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z x z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri y y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y x y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_zzy_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x x z))))))
    (tie_push tie_refl tie_cong (collapse_xyx_zzy_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_zzy_2 tie_refl tie_meet tie_cong h)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) y y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_zzy_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) x y x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri y y x)))))
    (tie_push tie_refl tie_cong (collapse_xyx_zzy_22 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x h)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_xyx_zzy_24 (h : R (tri x y x) (tri z z y)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x y y)))
    (tie_trans tie_refl tie_meet (collapse_xyx_zzy_23 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xyx_zzy_25 (h : R (tri x y x) (tri z z y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_xyx_zzy_24 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyx ~ zzy` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyx_zzy (h : R (tri x y x) (tri z z y)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyx_zzy_25 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `xzx ~ xyx` -/
theorem collapse_xyx_xzx_1 (h : R (tri x y x) (tri x z x)) :
    R (tri x z x)
      (tri x y x) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_F_yxxx tie_F_zxxx in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yxxxx ~ zxxxx` -/
theorem collapse_xyx_xzx_2 (h : R (tri x y x) (tri x z x)) :
    R (tri y x (tri x x x))
      (tri z x (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_xzx_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_F_zxxx x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yxx ~ zxx` -/
theorem collapse_xyx_xzx_3 (h : R (tri x y x) (tri x z x)) :
    R (tri y x x)
      (tri z x x) :=
  (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)
    (tie_trans tie_refl tie_meet (collapse_xyx_xzx_2 tie_refl tie_meet tie_cong tie_F_yxxx tie_F_zxxx h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `z ~ y` -/
theorem collapse_xyx_xzx_4 (h : R (tri x y x) (tri x z x)) :
    R z
      y :=
  (tie_back tie_refl tie_meet (tie_pbB_x (collapse_xyx_xzx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `xxyxz ~ xxzxz` -/
theorem collapse_xyx_xzx_5 (h : R (tri x y x) (tri x z x)) :
    R (tri x x (tri y x z))
      (tri x x (tri z x z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_xzx_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_y x x x z))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yxyxx ~ yxzxx` -/
theorem collapse_xyx_xzx_6 (h : R (tri x y x) (tri x z x)) :
    R (tri y x (tri y x x))
      (tri y x (tri z x x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y x x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_xzx_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_y y x x x))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `zxz ~ yxy` -/
theorem collapse_xyx_xzx_7 (h : R (tri x y x) (tri x z x)) :
    R (tri z x z)
      (tri y x y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyx_xzx_5 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)
    (tie_trans tie_refl tie_meet (collapse_xyx_xzx_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x x)))))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yyxzx ~ yyxyx` -/
theorem collapse_xyx_xzx_8 (h : R (tri x y x) (tri x z x)) :
    R (tri y y (tri x z x))
      (tri y y (tri x y x)) :=
  (tie_push tie_refl tie_cong (collapse_xyx_xzx_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `zxzyyyy ~ zyzyyyy` -/
theorem collapse_xyx_xzx_9 (h : R (tri x y x) (tri x z x)) :
    R (tri z x (tri z y (tri y y y)))
      (tri z y (tri z y (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy y))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z y y x y)))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri z x y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z y x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_xzx_8 tie_refl tie_meet tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y y x x y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri y x y)))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `xzxxz ~ xyxxz` -/
theorem collapse_xyx_xzx_10 (h : R (tri x y x) (tri x z x)) :
    R (tri x z (tri x x z))
      (tri x y (tri x x z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzx_1 tie_refl tie_meet h) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `zzzyxyy ~ zzzyzyy` -/
theorem collapse_xyx_xzx_11 (h : R (tri x y x) (tri x z x)) :
    R (tri z z (tri z y (tri x y y)))
      (tri z z (tri z y (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri x y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x z z y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz y)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z (tri y x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri z z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz y))
    (tie_F_xzzz (tri z y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yxyyy ~ zyxyy` -/
theorem collapse_xyx_xzx_12 (h : R (tri x y x) (tri x z x)) :
    R (tri y x (tri y y y))
      (tri z y (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzx_7 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbF_x tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y))))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) y y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_xyx_xzx_9 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y z) y y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y (tri y y y)))))))
    (tie_back tie_refl tie_meet (tie_pbF_z (collapse_xyx_xzx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `zxxzx ~ zxxyx` -/
theorem collapse_xyx_xzx_13 (h : R (tri x y x) (tri x z x)) :
    R (tri z x (tri x z x))
      (tri z x (tri x y x)) :=
  (tie_push tie_refl tie_cong (collapse_xyx_xzx_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yyxyzzz ~ yyzyzzz` -/
theorem collapse_xyx_xzx_14 (h : R (tri x y x) (tri x z x)) :
    R (tri y y (tri x y (tri z z z)))
      (tri y y (tri z y (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z (tri x x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xzzz x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z y x)))))
    (tie_F_yzzz (tri x y x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_xzx_13 tie_refl tie_meet tie_cong h)))
    (tie_back tie_refl tie_meet (tie_F_yzzz (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z z x))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri z y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) y z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y z)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z z x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z z (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z z (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N23_x in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `xzxyy ~ xyxyy` -/
theorem collapse_xyx_xzx_15 (h : R (tri x y x) (tri x z x)) :
    R (tri x z (tri x y y))
      (tri x y (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzx_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yyyyzxz ~ yyyyzyz` -/
theorem collapse_xyx_xzx_16 (h : R (tri x y x) (tri x z x)) :
    R (tri y y (tri y y (tri z x z)))
      (tri y y (tri y y (tri z y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y x z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy z)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x z) x y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri z x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x z) x y (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x z)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x z) y y z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri z y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x z) y y (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x y (tri y y (tri z x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y z x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_xzx_15 tie_refl tie_meet tie_cong tie_N12_x tie_N23_x h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y y x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y y x y y)))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri y x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) x y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x y)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y y z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y y (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y y (tri z x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy y) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y y z))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yyxyz ~ yyyxy` -/
theorem collapse_xyx_xzx_17 (h : R (tri x y x) (tri x z x)) :
    R (tri y y (tri x y z))
      (tri y y (tri y x y)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_xyx_xzx_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri z z z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xyx_xzx_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))
    (tie_push tie_refl tie_cong (collapse_xyx_xzx_7 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbF_x tie_pbB_x h))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yxz ~ yxy` -/
theorem collapse_xyx_xzx_18 (h : R (tri x y x) (tri x z x)) :
    R (tri y x z)
      (tri y x y) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)
    (tie_trans tie_refl tie_meet (collapse_xyx_xzx_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x x))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `xxyxy ~ xxzxy` -/
theorem collapse_xyx_xzx_19 (h : R (tri x y x) (tri x z x)) :
    R (tri x x (tri y x y))
      (tri x x (tri z x y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_xzx_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y x x x y))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `zxy ~ yxy` -/
theorem collapse_xyx_xzx_20 (h : R (tri x y x) (tri x z x)) :
    R (tri z x y)
      (tri y x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyx_xzx_19 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yyxyz ~ yyyyz` -/
theorem collapse_xyx_xzx_21 (h : R (tri x y x) (tri x z x)) :
    R (tri y y (tri x y z))
      (tri y y (tri y y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_xyx_xzx_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri z z z)))))))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xyx_xzx_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_xzx_7 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbF_x tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_xzx_18 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy z))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri z x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzx_20 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart`: `yyx ~ yyy` -/
theorem collapse_xyx_xzx_22 (h : R (tri x y x) (tri x z x)) :
    R (tri y y x)
      (tri y y y) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_cong (collapse_xyx_xzx_4 (tri := tri) tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl y) (tie_refl x)))
    (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)
    (tie_trans tie_refl tie_meet (collapse_xyx_xzx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_z tie_pbB_x tie_pbB_y h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xyx_xzx_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_z h)))
    (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_xyx_xzx_21 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_z h))
    (tie_push tie_refl tie_cong (collapse_xyx_xzx_4 (tri := tri) tie_refl tie_meet tie_cong tie_N12_x tie_N23_x tie_F_yxxx tie_F_zxxx tie_pbB_x h)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyx ~ xzx` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyx_xzx (h : R (tri x y x) (tri x z x)) :
    R x
      y :=
  (tie_pbF_y (collapse_xyx_xzx_22 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `xzz ~ xyx` -/
theorem collapse_xyx_xzz_1 (h : R (tri x y x) (tri x z z)) :
    R (tri x z z)
      (tri x y x) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `xxyxx ~ xxzzx` -/
theorem collapse_xyx_xzz_2 (h : R (tri x y x) (tri x z z)) :
    R (tri x x (tri y x x))
      (tri x x (tri z z x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_xzz_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_y x x x x))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `zzx ~ yxx` -/
theorem collapse_xyx_xzz_3 (h : R (tri x y x) (tri x z z)) :
    R (tri z z x)
      (tri y x x) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyx_xzz_2 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `xxzzy ~ xxyxy` -/
theorem collapse_xyx_xzz_4 (h : R (tri x y x) (tri x z z)) :
    R (tri x x (tri z z y))
      (tri x x (tri y x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_xzz_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y x x x y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `yyyzzxx ~ yyyzzyz` -/
theorem collapse_xyx_xzz_5 (h : R (tri x y x) (tri x z z)) :
    R (tri y y (tri y z (tri z x x)))
      (tri y y (tri y z (tri z y z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri z x x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) y y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri z y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) y y (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x z)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri z z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) z y (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzz_4 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri y y y)))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri y x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) x y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x y)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y y z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y y (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y y (tri z x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy y) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y y z)))))
    (tie_F_xyyy (tri z y z)))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `zzy ~ yxy` -/
theorem collapse_xyx_xzz_6 (h : R (tri x y x) (tri x z z)) :
    R (tri z z y)
      (tri y x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (tie_back tie_refl tie_meet (collapse_xyx_xzz_4 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `zxxzz ~ zxxyx` -/
theorem collapse_xyx_xzz_7 (h : R (tri x y x) (tri x z z)) :
    R (tri z x (tri x z z))
      (tri z x (tri x y x)) :=
  (tie_push tie_refl tie_cong (collapse_xyx_xzz_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `yyxyzzz ~ yyzzzzz` -/
theorem collapse_xyx_xzz_8 (h : R (tri x y x) (tri x z z)) :
    R (tri y y (tri x y (tri z z z)))
      (tri y y (tri z z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z y x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yzzz (tri x y x))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_xzz_7 tie_refl tie_meet tie_cong h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri x z z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z z z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x z z z z)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `yyxxx ~ zxxxx` -/
theorem collapse_xyx_xzz_9 (h : R (tri x y x) (tri x z z)) :
    R (tri y y (tri x x x))
      (tri z x (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_xzz_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_F_zxxx x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `zxx ~ yyx` -/
theorem collapse_xyx_xzz_10 (h : R (tri x y x) (tri x z z)) :
    R (tri z x x)
      (tri y y x) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)
    (tie_trans tie_refl tie_meet (collapse_xyx_xzz_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `zxzzy ~ zxyxy` -/
theorem collapse_xyx_xzz_11 (h : R (tri x y x) (tri x z z)) :
    R (tri z x (tri z z y))
      (tri z x (tri y x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z x z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyx_xzz_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y z x x y)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `yxyxzzz ~ yzzxzzz` -/
theorem collapse_xyx_xzz_12 (h : R (tri x y x) (tri x z z)) :
    R (tri y x (tri y x (tri z z z)))
      (tri y z (tri z x (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri y x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) x z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x y)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) z z y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) z z (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z (tri z z (tri y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y z z x y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yzzz (tri y x y))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_xzz_11 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri z z y)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z (tri z x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) x z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z z)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) z z y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) z z (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri z z (tri y x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `xxyxz ~ xxzzz` -/
theorem collapse_xyx_xzz_13 (h : R (tri x y x) (tri x z z)) :
    R (tri x x (tri y x z))
      (tri x x (tri z z z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyx_xzz_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_y x x x z))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `zzz ~ yxz` -/
theorem collapse_xyx_xzz_14 (h : R (tri x y x) (tri x z z)) :
    R (tri z z z)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyx_xzz_13 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `xzzyz ~ xyxyz` -/
theorem collapse_xyx_xzz_15 (h : R (tri x y x) (tri x z z)) :
    R (tri x z (tri z y z))
      (tri x y (tri x y z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzz_1 tie_refl tie_meet h) (tie_refl y) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `zzzyxyx ~ zzzyzzx` -/
theorem collapse_xyx_xzz_16 (h : R (tri x y x) (tri x z z)) :
    R (tri z z (tri z y (tri x y x)))
      (tri z z (tri z y (tri z z x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri x y x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z y) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z y x))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) z z (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z (tri z z (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzz_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri z z z)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri z y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) y z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z z)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z z x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z z) z z (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri z z (tri x x x)))))))))
    (tie_F_xzzz (tri z z x)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_xyx_xzz_17 (h : R (tri x y x) (tri x z z)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_xzz_3 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl x))
    (tie_N23_x y y x x))))
    (tie_pbF_y (collapse_xyx_xzz_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_xzz_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl z))
    (tie_N23_x y y y z)))
    (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_xyx_xzz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z z z)))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_yzzz x)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyx_xzz_3 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl x))
    (tie_N23_x z y x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzz_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyx_xzz_3 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl z))
    (tie_N23_x y y x z))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_xyx_xzz_12 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x (tri z z z))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzz_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl x) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyx_xzz_14 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyx_xzz_14 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl z))
    (tie_N23_x z y z z)))
    (tie_push tie_refl tie_cong (collapse_xyx_xzz_1 tie_refl tie_meet h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_z (collapse_xyx_xzz_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h))
    (tie_push tie_refl tie_cong (collapse_xyx_xzz_3 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyx_xzz_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x))
    (tie_N23_y z y x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyx_xzz_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xyx_xzz_18 (h : R (tri x y x) (tri x z z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_xyx_xzz_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `xyx ~ xzz` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyx_xzz (h : R (tri x y x) (tri x z z)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyx_xzz_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `xyy ~ yxy` of `nine_apart`: `yxy ~ xyy` -/
theorem collapse_xyy_yxy_1 (h : R (tri x y y) (tri y x y)) :
    R (tri y x y)
      (tri x y y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_y in
/-- the cube law with the pair `xyy ~ yxy` of `nine_apart`: `xyyyy ~ yyxyy` -/
theorem collapse_xyy_yxy_2 (h : R (tri x y y) (tri y x y)) :
    R (tri x y (tri y y y))
      (tri y y (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_yxy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_yxy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y y x y y)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `xyy ~ yxy` of `nine_apart`: `yyxyy ~ yyyyz` -/
theorem collapse_xyy_yxy_3 (h : R (tri x y y) (tri y x y)) :
    R (tri y y (tri x y y))
      (tri y y (tri y y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_yxy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y y x y y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ yxy` of `nine_apart`: `yyx ~ yyz` -/
theorem collapse_xyy_yxy_4 (h : R (tri x y y) (tri y x y)) :
    R (tri y y x)
      (tri y y z) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)
    (tie_trans tie_refl tie_meet (collapse_xyy_yxy_2 tie_refl tie_meet tie_cong tie_N12_y tie_N23_x tie_N23_y h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y))))))
    (tie_pbF_y (collapse_xyy_yxy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ yxy` of `nine_apart`: `z ~ x` -/
theorem collapse_xyy_yxy_5 (h : R (tri x y y) (tri y x y)) :
    R z
      x :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xyy_yxy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x tie_pbB_y h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `xyy ~ yxy` of `nine_apart`: `xxyyy ~ xyxyy` -/
theorem collapse_xyy_yxy_6 (h : R (tri x y y) (tri y x y)) :
    R (tri x x (tri y y y))
      (tri x y (tri x y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x y y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_yxy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y x x y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_y in
/-- the cube law with the pair `xyy ~ yxy` of `nine_apart`: `xyx ~ xxy` -/
theorem collapse_xyy_yxy_7 (h : R (tri x y y) (tri y x y)) :
    R (tri x y x)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)
    (tie_trans tie_refl tie_meet (collapse_xyy_yxy_6 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ yxy` of `nine_apart`: `xxxxy ~ xxxxz` -/
theorem collapse_xyy_yxy_8 (h : R (tri x y y) (tri y x y)) :
    R (tri x x (tri x x y))
      (tri x x (tri x x z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_y h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_yxy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_y h) (tie_refl x))
    (tie_N23_x x x y x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_yxy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_pbB_y h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ yxy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xyy_yxy_9 (h : R (tri x y y) (tri y x y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxy_5 (tri := tri) tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x tie_pbB_y h)))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyy_yxy_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x tie_pbB_y h))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ yxy` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyy_yxy (h : R (tri x y y) (tri y x y)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyy_yxy_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `yxx ~ xyy` -/
theorem collapse_xyy_yxx_1 (h : R (tri x y y) (tri y x x)) :
    R (tri y x x)
      (tri x y y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `yyxxy ~ yyyyz` -/
theorem collapse_xyy_yxx_2 (h : R (tri x y y) (tri y x x)) :
    R (tri y y (tri x x y))
      (tri y y (tri y y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y y x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_yxx_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y y x y y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `yyz ~ xxy` -/
theorem collapse_xyy_yxx_3 (h : R (tri x y y) (tri y x x)) :
    R (tri y y z)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xyy_yxx_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `xxxxz ~ xxyyx` -/
theorem collapse_xyy_yxx_4 (h : R (tri x y y) (tri y x x)) :
    R (tri x x (tri x x z))
      (tri x x (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_yxx_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_y x x y x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `yyx ~ xxz` -/
theorem collapse_xyy_yxx_5 (h : R (tri x y y) (tri y x x)) :
    R (tri y y x)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyy_yxx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `xxxyy ~ zyyyy` -/
theorem collapse_xyy_yxx_6 (h : R (tri x y y) (tri y x x)) :
    R (tri x x (tri x y y))
      (tri z y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_yxx_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x h) (tie_refl y))
    (tie_N23_x x x y y))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_yxx_1 tie_refl tie_meet h) (tie_refl z) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h) (tie_refl y))
    (tie_N23_x y x z y))))
    (tie_back tie_refl tie_meet (tie_F_zyyy y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `xxxyx ~ xxzyy` -/
theorem collapse_xyy_yxx_7 (h : R (tri x y y) (tri y x x)) :
    R (tri x x (tri x y x))
      (tri x x (tri z y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_yxx_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x h) (tie_refl x))
    (tie_N23_x x x y x))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_yxx_1 tie_refl tie_meet h) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h) (tie_refl x))
    (tie_N23_x y x z x))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxx_1 tie_refl tie_meet h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `xxxyx ~ xxxyy` -/
theorem collapse_xyy_yxx_8 (h : R (tri x y y) (tri y x x)) :
    R (tri x x (tri x y x))
      (tri x x (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_yxx_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x h) (tie_refl x))
    (tie_N23_x x x y x))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_yxx_1 tie_refl tie_meet h) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h) (tie_refl x))
    (tie_N23_x y x z x))))
    (tie_back tie_refl tie_meet (tie_F_zyyy x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_yxx_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_y z x y z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxx_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `yyxyy ~ yyzxx` -/
theorem collapse_xyy_yxx_9 (h : R (tri x y y) (tri y x x)) :
    R (tri y y (tri x y y))
      (tri y y (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxx_1 tie_refl tie_meet h)))
    (tie_back tie_refl tie_meet (tie_F_zyyy x)))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_yxx_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_y z x y z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxx_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxx_1 tie_refl tie_meet h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_yxx_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x h) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `xxyxx ~ zxxxx` -/
theorem collapse_xyy_yxx_10 (h : R (tri x y y) (tri y x x)) :
    R (tri x x (tri y x x))
      (tri z x (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxx_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_F_zxxx y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxx_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_yxx_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_y z x y z))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_pbF_x tie_pbB_x h) (tie_refl x))
    (tie_N23_x y x z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_yxx_1 tie_refl tie_meet h) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_yxx_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_y tie_pbB_x h) (tie_refl x))
    (tie_N23_x x x y x)))
    (tie_back tie_refl tie_meet (tie_F_zxxx x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xyy_yxx_11 (h : R (tri x y y) (tri y x x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)
    (tie_trans tie_refl tie_meet (collapse_xyy_yxx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y)))))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyy_yxx_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_pbF_x tie_pbF_y tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_pbF_x (collapse_xyy_yxx_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_xyy_yxx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)
    (tie_trans tie_refl tie_meet (collapse_xyy_yxx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ yxx` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyy_yxx (h : R (tri x y y) (tri y x x)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyy_yxx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `zzy ~ xyy` -/
theorem collapse_xyy_zzy_1 (h : R (tri x y y) (tri z z y)) :
    R (tri z z y)
      (tri x y y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `xxyyy ~ xzzyy` -/
theorem collapse_xyy_zzy_2 (h : R (tri x y y) (tri z z y)) :
    R (tri x x (tri y y y))
      (tri x z (tri z y y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_zzy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y x x y y))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_y in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `xzz ~ xxy` -/
theorem collapse_xyy_zzy_3 (h : R (tri x y y) (tri z z y)) :
    R (tri x z z)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)
    (tie_trans tie_refl tie_meet (collapse_xyy_zzy_2 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y))))))

include tie_refl tie_meet tie_cong tie_F_xzzz in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `xzxyy ~ zzzyy` -/
theorem collapse_xyy_zzy_4 (h : R (tri x y y) (tri z z y)) :
    R (tri x z (tri x y y))
      (tri z z (tri z y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_zzy_1 tie_refl tie_meet h)))
    (tie_F_xzzz y))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_pbB_y in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `zzz ~ xzx` -/
theorem collapse_xyy_zzy_5 (h : R (tri x y y) (tri z z y)) :
    R (tri z z z)
      (tri x z x) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)
    (tie_trans tie_refl tie_meet (collapse_xyy_zzy_4 tie_refl tie_meet tie_cong tie_F_xzzz h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z y y))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `zzyyz ~ xxyyy` -/
theorem collapse_xyy_zzy_6 (h : R (tri x y y) (tri z z y)) :
    R (tri z z (tri y y z))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_zzy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `zzxxxyz ~ zzyyzzz` -/
theorem collapse_xyy_zzy_7 (h : R (tri x y y) (tri z z y)) :
    R (tri z z (tri x x (tri x y z)))
      (tri z z (tri y y (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy z))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z z y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_zzy_6 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y z z))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `yyyxz ~ xxzzz` -/
theorem collapse_xyy_zzy_8 (h : R (tri x y y) (tri z z y)) :
    R (tri y y (tri y x z))
      (tri x x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy z))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri z x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_zzy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y z x y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz y))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x)))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `xzxyy ~ xxzzz` -/
theorem collapse_xyy_zzy_9 (h : R (tri x y y) (tri z z y)) :
    R (tri x z (tri x y y))
      (tri x x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_zzy_1 tie_refl tie_meet h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `zzyyx ~ xyyyx` -/
theorem collapse_xyy_zzy_10 (h : R (tri x y y) (tri z z y)) :
    R (tri z z (tri y y x))
      (tri x y (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_zzy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `zzxxzzz ~ zzyyxzz` -/
theorem collapse_xyy_zzy_11 (h : R (tri x y y) (tri z z y)) :
    R (tri z z (tri x x (tri z z z)))
      (tri z z (tri y y (tri x z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_zzy_8 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz z))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_zzy_9 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h) (tie_refl y) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl y) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z y z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z y z))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x y y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y z z))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_zzy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x z z))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_xyy_zzy_12 (h : R (tri x y y) (tri z z y)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_zzy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_y h))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_zzy_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_pbB_y h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_pbF_z (collapse_xyy_zzy_7 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_zzy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_y h) (tie_refl z))
    (tie_N23_x x x y z))))
    (tie_trans tie_refl tie_meet (tie_pbF_z (collapse_xyy_zzy_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbB_x h))
    (tie_push tie_refl tie_cong (collapse_xyy_zzy_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_y h))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xyy_zzy_13 (h : R (tri x y y) (tri z z y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_xyy_zzy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ zzy` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyy_zzy (h : R (tri x y y) (tri z z y)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyy_zzy_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

/-- the cube law with the pair `xyy ~ zyy` of `nine_apart`: `xyy ~ zyy` -/
theorem collapse_xyy_zyy_1 (h : R (tri x y y) (tri z y y)) :
    R (tri x y y)
      (tri z y y) :=
  h

include tie_refl tie_meet tie_pbB_y in
/-- the cube law with the pair `xyy ~ zyy` of `nine_apart`: `z ~ x` -/
theorem collapse_xyy_zyy_2 (h : R (tri x y y) (tri z y y)) :
    R z
      x :=
  (tie_back tie_refl tie_meet (tie_pbB_y (collapse_xyy_zyy_1 h)))

include tie_refl tie_meet tie_cong tie_pbB_y in
/-- the cube law with the pair `xyy ~ zyy` of `nine_apart`: `zxx ~ xxx` -/
theorem collapse_xyy_zyy_3 (h : R (tri x y y) (tri z y y)) :
    R (tri z x x)
      (tri x x x) :=
  (tie_cong (collapse_xyy_zyy_2 (tri := tri) tie_refl tie_meet tie_pbB_y h) (tie_refl x) (tie_refl x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ zyy` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_xyy_zyy_4 (h : R (tri x y y) (tri z y y)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_zyy_3 tie_refl tie_meet tie_cong tie_pbB_y h) (tie_refl x))
    (tie_N23_x x x x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ zyy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xyy_zyy_5 (h : R (tri x y y) (tri z y y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_xyy_zyy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ zyy` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyy_zyy (h : R (tri x y y) (tri z y y)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyy_zyy_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbB_x tie_pbB_y h))

/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xyy ~ xxz` -/
theorem collapse_xyy_xxz_1 (h : R (tri x y y) (tri x x z)) :
    R (tri x y y)
      (tri x x z) :=
  h

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xyyxx ~ xxzxx` -/
theorem collapse_xyy_xxz_2 (h : R (tri x y y) (tri x x z)) :
    R (tri x y (tri y x x))
      (tri x x (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xxz_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxyyy ~ xxxzy` -/
theorem collapse_xyy_xxz_3 (h : R (tri x y y) (tri x x z)) :
    R (tri x x (tri y y y))
      (tri x x (tri x z y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_xxz_1 h) (tie_refl y))
    (tie_N23_x x x z y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxxxxyy ~ xyxxyyy` -/
theorem collapse_xyy_xxz_4 (h : R (tri x y y) (tri x x z)) :
    R (tri x x (tri x x (tri x y y)))
      (tri x y (tri x x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xxz_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z h) (tie_refl x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri x x y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_xxz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))))

include tie_refl tie_cong in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxxyy ~ xxxxz` -/
theorem collapse_xyy_xxz_5 (h : R (tri x y y) (tri x x z)) :
    R (tri x x (tri x y y))
      (tri x x (tri x x z)) :=
  (tie_push tie_refl tie_cong (collapse_xyy_xxz_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxxxxzy ~ xxxyxxy` -/
theorem collapse_xyy_xxz_6 (h : R (tri x y y) (tri x x z)) :
    R (tri x x (tri x x (tri x z y)))
      (tri x x (tri x y (tri x x y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_xxz_5 tie_refl tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri z x x))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_xxz_5 tie_refl tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y (tri x x (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_xxz_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x z x x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) x x (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x x)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) z x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x (tri x z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z x x) z x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x z (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x x y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxxyxzz ~ xxxzyzz` -/
theorem collapse_xyy_xxz_7 (h : R (tri x y y) (tri x x z)) :
    R (tri x x (tri x y (tri x z z)))
      (tri x x (tri x z (tri y z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri x z z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_xxz_5 tie_refl tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xxz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y z z))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxxyxxx ~ zzyzxxx` -/
theorem collapse_xyy_xxz_8 (h : R (tri x y y) (tri x x z)) :
    R (tri x x (tri x y (tri x x x)))
      (tri z z (tri y z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x x (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y x (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_xxz_5 tie_refl tie_cong h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xxz_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z h) (tie_refl x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri x x y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl z) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y z y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xxz_5 tie_refl tie_cong h) (tie_refl z) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z y))))))
    (tie_back tie_refl tie_meet (tie_F_zxxx (tri y z y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) x x (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z y)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z (tri y z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) z x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x x (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxxzy ~ xxzyz` -/
theorem collapse_xyy_xxz_9 (h : R (tri x y y) (tri x x z)) :
    R (tri x x (tri x z y))
      (tri x x (tri z y z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_xxz_1 h) (tie_refl y))
    (tie_N23_x x x z y))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xxz_1 h) (tie_refl y) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y z)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `zyz ~ xzy` -/
theorem collapse_xyy_xxz_10 (h : R (tri x y y) (tri x x z)) :
    R (tri z y z)
      (tri x z y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyy_xxz_9 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_x in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `yyy ~ xzy` -/
theorem collapse_xyy_xxz_11 (h : R (tri x y y) (tri x x z)) :
    R (tri y y y)
      (tri x z y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (tie_back tie_refl tie_meet (collapse_xyy_xxz_3 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxxzz ~ xxyyz` -/
theorem collapse_xyy_xxz_12 (h : R (tri x y y) (tri x x z)) :
    R (tri x x (tri x z z))
      (tri x x (tri y y z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_xxz_1 h) (tie_refl z))
    (tie_N23_x x x z z))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_x in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `yyz ~ xzz` -/
theorem collapse_xyy_xxz_13 (h : R (tri x y y) (tri x x z)) :
    R (tri y y z)
      (tri x z z) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyy_xxz_12 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))

include tie_refl tie_meet tie_cong tie_F_zxxx in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `zxxyy ~ xxxyz` -/
theorem collapse_xyy_xxz_14 (h : R (tri x y y) (tri x x z)) :
    R (tri z x (tri x y y))
      (tri x x (tri x y z)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_xxz_1 h))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxxxyyy ~ yyzzzyy` -/
theorem collapse_xyy_xxz_15 (h : R (tri x y y) (tri x x z)) :
    R (tri x x (tri x x (tri y y y)))
      (tri y y (tri z z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri z x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_xxz_14 tie_refl tie_meet tie_cong tie_F_zxxx h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri x y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x z z y y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_xyy_xxz_16 (h : R (tri x y y) (tri x x z)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x y y)))
    (tie_trans tie_refl tie_meet (collapse_xyy_xxz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyy_xxz_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x z z)))
    (tie_trans tie_refl tie_meet (collapse_xyy_xxz_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_F_xyyy h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y z z))))))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) y x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri x x x)))
    (tie_trans tie_refl tie_meet (collapse_xyy_xxz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_xxz_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_x tie_pbB_x h) (tie_refl x))
    (tie_N23_z z x y x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_xxz_11 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_x h) (tie_refl x))
    (tie_N23_z z x y x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x)))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_xxz_11 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_x h))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_xxz_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbF_x tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz z))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xxz_13 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_x h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z))))
    (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_xyy_xxz_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z y y))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xyy_xxz_17 (h : R (tri x y y) (tri x x z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_xyy_xxz_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `xyy ~ xxz` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyy_xxz (h : R (tri x y y) (tri x x z)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyy_xxz_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `xzx ~ xyy` -/
theorem collapse_xyy_xzx_1 (h : R (tri x y y) (tri x z x)) :
    R (tri x z x)
      (tri x y y) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `yxxxx ~ zzxxx` -/
theorem collapse_xyy_xzx_2 (h : R (tri x y y) (tri x z x)) :
    R (tri y x (tri x x x))
      (tri z z (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x)))
    (tie_push tie_refl tie_cong (collapse_xyy_xzx_1 tie_refl tie_meet h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx y))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `zzx ~ yxx` -/
theorem collapse_xyy_xzx_3 (h : R (tri x y y) (tri x z x)) :
    R (tri z z x)
      (tri y x x) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)
    (tie_trans tie_refl tie_meet (collapse_xyy_xzx_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `xxyyx ~ xxzxx` -/
theorem collapse_xyy_xzx_4 (h : R (tri x y y) (tri x z x)) :
    R (tri x x (tri y y x))
      (tri x x (tri z x x)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_xzx_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_y x x y x))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `zxx ~ yyx` -/
theorem collapse_xyy_xzx_5 (h : R (tri x y y) (tri x z x)) :
    R (tri z x x)
      (tri y y x) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyy_xzx_4 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `xzxyx ~ xyyyx` -/
theorem collapse_xyy_xzx_6 (h : R (tri x y y) (tri x z x)) :
    R (tri x z (tri x y x))
      (tri x y (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xzx_1 tie_refl tie_meet h) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `xyxzx ~ xyxyy` -/
theorem collapse_xyy_xzx_7 (h : R (tri x y y) (tri x z x)) :
    R (tri x y (tri x z x))
      (tri x y (tri x y y)) :=
  (tie_push tie_refl tie_cong (collapse_xyy_xzx_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `xzxzx ~ xyyyy` -/
theorem collapse_xyy_xzx_8 (h : R (tri x y y) (tri x z x)) :
    R (tri x z (tri x z x))
      (tri x y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_xzx_1 tie_refl tie_meet h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xzx_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `yyyzxyy ~ yyyzyyx` -/
theorem collapse_xyy_xzx_9 (h : R (tri x y y) (tri x z x)) :
    R (tri y y (tri y z (tri x y y)))
      (tri y y (tri y z (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri x y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xzx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_xzx_7 tie_refl tie_meet tie_cong h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y x)) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) y z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xzx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y h) (tie_refl z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x z x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y z x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_xzx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y h)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z x)) (tie_refl y) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) z y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri x y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xzx_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y x)))))
    (tie_F_xyyy (tri y y x))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `xxyyy ~ xxzxy` -/
theorem collapse_xyy_xzx_10 (h : R (tri x y y) (tri x z x)) :
    R (tri x x (tri y y y))
      (tri x x (tri z x y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_xzx_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y x x y y))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `zxy ~ yyy` -/
theorem collapse_xyy_xzx_11 (h : R (tri x y y) (tri x z x)) :
    R (tri z x y)
      (tri y y y) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyy_xzx_10 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `xzxyy ~ xyyyy` -/
theorem collapse_xyy_xzx_12 (h : R (tri x y y) (tri x z x)) :
    R (tri x z (tri x y y))
      (tri x y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xzx_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `yyxzx ~ yyxyy` -/
theorem collapse_xyy_xzx_13 (h : R (tri x y y) (tri x z x)) :
    R (tri y y (tri x z x))
      (tri y y (tri x y y)) :=
  (tie_push tie_refl tie_cong (collapse_xyy_xzx_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `yyyxzyy ~ zyyxyyy` -/
theorem collapse_xyy_xzx_14 (h : R (tri x y y) (tri x z x)) :
    R (tri y y (tri y x (tri z y y)))
      (tri z y (tri y x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri z y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z y y y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y z x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_xzx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y y y))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) x y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x (tri z x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) x y (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x z)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) y y z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x (tri z y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) y y (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri y y (tri z x x)))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y x z)))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri z x z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z y x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_xzx_13 tie_refl tie_meet tie_cong h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y y x y z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri y y z)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y (tri y x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) x y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y y)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y (tri z x x))))))))))))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `yxxzx ~ yxxyy` -/
theorem collapse_xyy_xzx_15 (h : R (tri x y y) (tri x z x)) :
    R (tri y x (tri x z x))
      (tri y x (tri x y y)) :=
  (tie_push tie_refl tie_cong (collapse_xyy_xzx_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `yyyxxyy ~ zzxzyyy` -/
theorem collapse_xyy_xzx_16 (h : R (tri x y y) (tri x z x)) :
    R (tri y y (tri y x (tri x y y)))
      (tri z z (tri x z (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_xyy_xzx_15 tie_refl tie_meet tie_cong h)))
    (tie_back tie_refl tie_meet (tie_F_zyyy (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y z x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z (tri y y (tri y x x))))))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `xxyyz ~ xxzxz` -/
theorem collapse_xyy_xzx_17 (h : R (tri x y y) (tri x z x)) :
    R (tri x x (tri y y z))
      (tri x x (tri z x z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x x x z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_xyy_xzx_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_y x x y z))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `zxz ~ yyz` -/
theorem collapse_xyy_xzx_18 (h : R (tri x y y) (tri x z x)) :
    R (tri z x z)
      (tri y y z) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_xyy_xzx_17 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `zzzyyxx ~ zzzyyzy` -/
theorem collapse_xyy_xzx_19 (h : R (tri x y y) (tri x z x)) :
    R (tri z z (tri z y (tri y x x)))
      (tri z z (tri z y (tri y z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xzzz (tri y x x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri y y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x y)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z (tri x x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (collapse_xyy_xzx_17 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri z x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x z)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z z y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z z (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y z z z y)))))
    (tie_F_xzzz (tri y z y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_xyy_xzx_20 (h : R (tri x y y) (tri x z x)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_xzx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x))
    (tie_N23_x y y x x))))
    (tie_push tie_refl tie_cong (collapse_xyy_xzx_5 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_xyy_xzx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_xzx_11 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl y))
    (tie_N23_y y y y y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xzx_11 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y y))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri z x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy z)))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri z y y)))
    (tie_trans tie_refl tie_meet (collapse_xyy_xzx_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri y y y)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_xzx_5 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl y))
    (tie_N23_y z y x y))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xzx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_xyy_xzx_5 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl x))
    (tie_N23_y y y x x)))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x y y)))
    (tie_trans tie_refl tie_meet (collapse_xyy_xzx_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z z (tri y y y)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_xzx_18 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl y))
    (tie_N23_y z y z y)))
    (tie_back tie_refl tie_meet (tie_pbF_z (collapse_xyy_xzx_19 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_xyy_xzx_5 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl x))
    (tie_N23_y z y x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z z x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_xyy_xzx_5 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_pbF_x h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_xyy_xzx_21 (h : R (tri x y y) (tri x z x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_xyy_xzx_20 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `xyy ~ xzx` of `nine_apart` ties `x` and `y` -/
theorem collapse_xyy_xzx (h : R (tri x y y) (tri x z x)) :
    R x
      y :=
  (tie_pbF_x (collapse_xyy_xzx_21 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))

include tie_refl tie_meet in
/-- the cube law with the pair `yyz ~ yyx` of `nine_apart`: `yyx ~ yyz` -/
theorem collapse_yyz_yyx_1 (h : R (tri y y z) (tri y y x)) :
    R (tri y y x)
      (tri y y z) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_pbF_y in
/-- the cube law with the pair `yyz ~ yyx` of `nine_apart`: `z ~ x` -/
theorem collapse_yyz_yyx_2 (h : R (tri y y z) (tri y y x)) :
    R z
      x :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yyz_yyx_1 tie_refl tie_meet h)))

include tie_refl tie_meet tie_cong tie_pbF_y in
/-- the cube law with the pair `yyz ~ yyx` of `nine_apart`: `zxx ~ xxx` -/
theorem collapse_yyz_yyx_3 (h : R (tri y y z) (tri y y x)) :
    R (tri z x x)
      (tri x x x) :=
  (tie_cong (collapse_yyz_yyx_2 (tri := tri) tie_refl tie_meet tie_pbF_y h) (tie_refl x) (tie_refl x))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `yyz ~ yyx` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_yyz_yyx_4 (h : R (tri y y z) (tri y y x)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_yyx_3 tie_refl tie_meet tie_cong tie_pbF_y h) (tie_refl x))
    (tie_N23_x x x x x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `yyz ~ yyx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yyz_yyx_5 (h : R (tri y y z) (tri y y x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_yyz_yyx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_y tie_pbB_x h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `yyz ~ yyx` of `nine_apart` ties `x` and `y` -/
theorem collapse_yyz_yyx (h : R (tri y y z) (tri y y x)) :
    R x
      y :=
  (tie_pbF_x (collapse_yyz_yyx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_zxxx tie_pbF_x tie_pbF_y tie_pbB_x h))

/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyz ~ yxx` -/
theorem collapse_yyz_yxx_1 (h : R (tri y y z) (tri y x x)) :
    R (tri y y z)
      (tri y x x) :=
  h

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `xyyxx ~ xxyyy` -/
theorem collapse_yyz_yxx_2 (h : R (tri y y z) (tri y x x)) :
    R (tri x y (tri y x x))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_yxx_1 h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `xxxxxzz ~ yxyyyzz` -/
theorem collapse_yyz_yxx_3 (h : R (tri y y z) (tri y x x)) :
    R (tri x x (tri x x (tri x z z)))
      (tri y x (tri y y (tri y z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri x x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_yxx_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x y y x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x)))))))))
    (tie_back tie_refl tie_meet (tie_F_yxxx (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri y y (tri z x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xyyy z)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyyxx ~ yxyyy` -/
theorem collapse_yyz_yxx_4 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri y x x))
      (tri y x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_yxx_1 h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyzyy ~ yxxyy` -/
theorem collapse_yyz_yxx_5 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri z y y))
      (tri y x (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_1 h) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyyxxzx ~ yyyxyyy` -/
theorem collapse_yyz_yxx_6 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri y x (tri x z x)))
      (tri y y (tri y x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_4 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y z x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y z) y y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y (tri y y x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy x))))
    (tie_push tie_refl tie_cong (collapse_yyz_yxx_4 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyzxx ~ xxxzx` -/
theorem collapse_yyz_yxx_7 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri z x x))
      (tri x x (tri x z x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x x)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyyxxzx ~ yyzxxzz` -/
theorem collapse_yyz_yxx_8 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri y x (tri x z x)))
      (tri y y (tri z x (tri x z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl z) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_4 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y z x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_yxx_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri y y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y x y y x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x z z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x z z)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyxxz ~ yyyzz` -/
theorem collapse_yyz_yxx_9 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri x x z))
      (tri y y (tri y z z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_yxx_1 h) (tie_refl z))
    (tie_N23_x y y x z))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_y in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yzz ~ xxz` -/
theorem collapse_yyz_yxx_10 (h : R (tri y y z) (tri y x x)) :
    R (tri y z z)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yyz_yxx_9 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `zyyzx ~ xxxyz` -/
theorem collapse_yyz_yxx_11 (h : R (tri y y z) (tri y x x)) :
    R (tri z y (tri y z x))
      (tri x x (tri x y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_yxx_1 h) (tie_refl x))
    (tie_N23_x z y x x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx z)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `xxxxyyy ~ xxzyzzz` -/
theorem collapse_yyz_yxx_12 (h : R (tri y y z) (tri y x x)) :
    R (tri x x (tri x x (tri y y y)))
      (tri x x (tri z y (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri z x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_yxx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z z x))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri z y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) y z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x z)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z z x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z z (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z z (tri x x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyxxy ~ yyyzy` -/
theorem collapse_yyz_yxx_13 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri x x y))
      (tri y y (tri y z y)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_yxx_1 h) (tie_refl y))
    (tie_N23_x y y x y))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_y in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yzy ~ xxy` -/
theorem collapse_yyz_yxx_14 (h : R (tri y y z) (tri y x x)) :
    R (tri y z y)
      (tri x x y) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yyz_yxx_13 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y h)))

include tie_refl tie_meet tie_cong tie_F_zyyy in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `zyyxx ~ yyyxz` -/
theorem collapse_yyz_yxx_15 (h : R (tri y y z) (tri y x x)) :
    R (tri z y (tri y x x))
      (tri y y (tri y x z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_yxx_1 h)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `xxzzzxx ~ yyyyxxx` -/
theorem collapse_yyz_yxx_16 (h : R (tri y y z) (tri y x x)) :
    R (tri x x (tri z z (tri z x x)))
      (tri y y (tri y y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_trans tie_refl tie_meet (tie_F_xzzz (tri y x x))
    (tie_push tie_refl tie_cong (collapse_yyz_yxx_15 tie_refl tie_meet tie_cong tie_F_zyyy h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri x x z))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x (tri x x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `xxxxzzz ~ xxyyyxz` -/
theorem collapse_yyz_yxx_17 (h : R (tri y y z) (tri y x x)) :
    R (tri x x (tri x x (tri z z z)))
      (tri x x (tri y y (tri y x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_2 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x z)))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyxxz ~ xxyyy` -/
theorem collapse_yyz_yxx_18 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri x x z))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_yxx_1 h) (tie_refl z))
    (tie_N23_x y y x z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy z))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyzxy ~ xxxzy` -/
theorem collapse_yyz_yxx_19 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri z x y))
      (tri x x (tri x z y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_1 h) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx y))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyxxzzx ~ yyyyyxz` -/
theorem collapse_yyz_yxx_20 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri x x (tri z z x)))
      (tri y y (tri y y (tri y x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) x z x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_18 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y z x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y z) x y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_19 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri y y y))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y z) x y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri z x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y z) x y (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y z)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y z) y y z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri z y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y z) y y (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri y y (tri z x x)))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `yyzzz ~ yxxzz` -/
theorem collapse_yyz_yxx_21 (h : R (tri y y z) (tri y x x)) :
    R (tri y y (tri z z z))
      (tri y x (tri x z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_1 h) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `xxxxyyy ~ yxxzzyy` -/
theorem collapse_yyz_yxx_22 (h : R (tri y y z) (tri y x x)) :
    R (tri x x (tri x x (tri y y y)))
      (tri y x (tri x z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri z x x)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy z))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_18 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y z z))))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y z (tri z z (tri y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz y))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_21 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri z y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_yyz_yxx_23 (h : R (tri y y z) (tri y x x)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x z z)))
    (tie_trans tie_refl tie_meet (collapse_yyz_yxx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y z z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yyz_yxx_6 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))
    (tie_pbF_y (collapse_yyz_yxx_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_yxx_10 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_y h) (tie_refl z))
    (tie_N23_x z x z z))))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_yyz_yxx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_14 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_y h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y (tri y x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (collapse_yyz_yxx_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_pbF_x (collapse_yyz_yxx_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yyz_yxx_20 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_10 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_pbF_y h) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_yxx_1 h) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)))
    (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yyz_yxx_22 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri z y y))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yyz_yxx_24 (h : R (tri y y z) (tri y x x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_yyz_yxx_23 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ yxx` of `nine_apart` ties `x` and `y` -/
theorem collapse_yyz_yxx (h : R (tri y y z) (tri y x x)) :
    R x
      y :=
  (tie_pbF_x (collapse_yyz_yxx_24 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `zzy ~ yyz` -/
theorem collapse_yyz_zzy_1 (h : R (tri y y z) (tri z z y)) :
    R (tri z z y)
      (tri y y z) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `yyzyy ~ yyyxx` -/
theorem collapse_yyz_zzy_2 (h : R (tri y y z) (tri z z y)) :
    R (tri y y (tri z y y))
      (tri y y (tri y x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy x)))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `xzzyy ~ xyyzy` -/
theorem collapse_yyz_zzy_3 (h : R (tri y y z) (tri z z y)) :
    R (tri x z (tri z y y))
      (tri x y (tri y z y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_zzy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y x y z y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `yyxxxzz ~ yyyzxxy` -/
theorem collapse_yyz_zzy_4 (h : R (tri y y z) (tri z z y)) :
    R (tri y y (tri x x (tri x z z)))
      (tri y y (tri y z (tri x x y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri x x (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z y y) x)
    (tie_push tie_refl tie_cong (tie_N23_y y z y x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zzy_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_back tie_refl tie_meet (tie_F_xyyy (tri y y x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y y (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri y z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) z y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri y y (tri y x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) y y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri y y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_3 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri y y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x y y x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y x y))))))
    (tie_F_xyyy (tri x x y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `zzyzz ~ zzzxx` -/
theorem collapse_yyz_zzy_5 (h : R (tri y y z) (tri z z y)) :
    R (tri z z (tri y z z))
      (tri z z (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_1 tie_refl tie_meet h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))
    (tie_F_yzzz x)))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `xyyyy ~ yzzyy` -/
theorem collapse_yyz_zzy_6 (h : R (tri y y z) (tri z z y)) :
    R (tri x y (tri y y y))
      (tri y z (tri z y y)) :=
  (tie_trans tie_refl tie_meet (tie_F_xyyy y)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zzy_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y y y z y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `zxx ~ xyy` -/
theorem collapse_yyz_zzy_7 (h : R (tri y y z) (tri z z y)) :
    R (tri z x x)
      (tri x y y) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yyz_zzy_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yzzz tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y y)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `yyxxx ~ yyyyz` -/
theorem collapse_yyz_zzy_8 (h : R (tri y y z) (tri z z y)) :
    R (tri y y (tri x x x))
      (tri y y (tri y y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))))
    (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_yyz_zzy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zzy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h) (tie_refl y))
    (tie_N23_y y x y y)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x))))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `xzzzz ~ zyyzz` -/
theorem collapse_yyz_zzy_9 (h : R (tri y y z) (tri z z y)) :
    R (tri x z (tri z z z))
      (tri z y (tri y z z)) :=
  (tie_trans tie_refl tie_meet (tie_F_xzzz z)
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z z y z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_zzy_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_y z y z z))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `zyy ~ xzz` -/
theorem collapse_yyz_zzy_10 (h : R (tri y y z) (tri z z y)) :
    R (tri z y y)
      (tri x z z) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_9 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z z))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_y in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `yzz ~ xyy` -/
theorem collapse_yyz_zzy_11 (h : R (tri y y z) (tri z z y)) :
    R (tri y z z)
      (tri x y y) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `yyzyy ~ yzyyy` -/
theorem collapse_yyz_zzy_12 (h : R (tri y y z) (tri z z y)) :
    R (tri y y (tri z y y))
      (tri y z (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z y (tri y x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_z h) (tie_refl y) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z x z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_zzy_1 tie_refl tie_meet h) (tie_refl x))
    (tie_N23_y x y z x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_11 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_y h) (tie_refl z) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z x))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zzy_11 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_y h) (tie_refl z))
    (tie_N23_y y x y z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zzy_1 tie_refl tie_meet h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zzy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_z h) (tie_refl y))
    (tie_N23_z y x z y))))))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `yxzzy ~ yxyyz` -/
theorem collapse_yyz_zzy_13 (h : R (tri y y z) (tri z z y)) :
    R (tri y x (tri z z y))
      (tri y x (tri y y z)) :=
  (tie_push tie_refl tie_cong (collapse_yyz_zzy_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `zxxyyyy ~ zyyxyyy` -/
theorem collapse_yyz_zzy_14 (h : R (tri y y z) (tri z z y)) :
    R (tri z x (tri x y (tri y y y)))
      (tri z y (tri y x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy z) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z y y z y)))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri z z y))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zzy_13 tie_refl tie_meet tie_cong h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri y y z)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y (tri y x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) x y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y y)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y (tri z x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `yxx ~ xzz` -/
theorem collapse_yyz_zzy_15 (h : R (tri y y z) (tri z z y)) :
    R (tri y x x)
      (tri x z z) :=
  (tie_trans tie_refl tie_meet (tie_pbF_y (tie_back tie_refl tie_meet (collapse_yyz_zzy_2 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_9 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xzzz h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `yyyzy ~ yyzzx` -/
theorem collapse_yyz_zzy_16 (h : R (tri y y z) (tri z z y)) :
    R (tri y y (tri y z y))
      (tri y y (tri z z x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy y))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)))))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x y (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_14 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x (tri y y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_z h) (tie_refl x) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h) (tie_refl x) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x y))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zzy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h) (tie_refl x))
    (tie_N23_y y x y x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zzy_11 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_y h) (tie_refl x))
    (tie_N23_y y x y x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `xxxxz ~ xxzzx` -/
theorem collapse_yyz_zzy_17 (h : R (tri y y z) (tri z z y)) :
    R (tri x x (tri x x z))
      (tri x x (tri z z x)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x x y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_zzy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h) (tie_refl x))
    (tie_N23_z x x z x))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `xxzyy ~ yxyyy` -/
theorem collapse_yyz_zzy_18 (h : R (tri y y z) (tri z z y)) :
    R (tri x x (tri z y y))
      (tri y x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zzy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_z h))
    (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_yyz_zzy_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x y z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zzy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h) (tie_refl y))
    (tie_N23_y y x y y)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `xzxzz ~ yxyzz` -/
theorem collapse_yyz_zzy_19 (h : R (tri y y z) (tri z z y)) :
    R (tri x z (tri x z z))
      (tri y x (tri y z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zzy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_z h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zzy_11 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_y h)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `xzxyy ~ zyzyy` -/
theorem collapse_yyz_zzy_20 (h : R (tri y y z) (tri z z y)) :
    R (tri x z (tri x y y))
      (tri z y (tri z y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zzy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_z h) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x x)))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zzy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zzy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_z h)))))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `zxzzy ~ zxyyz` -/
theorem collapse_yyz_zzy_21 (h : R (tri y y z) (tri z z y)) :
    R (tri z x (tri z z y))
      (tri z x (tri y y z)) :=
  (tie_push tie_refl tie_cong (collapse_yyz_zzy_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `yxxzzzz ~ yzzxzzz` -/
theorem collapse_yyz_zzy_22 (h : R (tri y y z) (tri z z y)) :
    R (tri y x (tri x z (tri z z z)))
      (tri y z (tri z x (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z z z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz y) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y z z y z)))))
    (tie_F_yzzz (tri y y z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zzy_21 tie_refl tie_meet tie_cong h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz (tri z z y)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z (tri z x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) x z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z z)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) z z y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) z z (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri z z (tri y x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `zzyyx ~ zzzyz` -/
theorem collapse_yyz_zzy_23 (h : R (tri y y z) (tri z z y)) :
    R (tri z z (tri y y x))
      (tri z z (tri z y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z z y x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_zzy_10 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_z h) (tie_refl x))
    (tie_N23_z z x z x)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_x z y x x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_zzy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h) (tie_refl x))
    (tie_N23_z z x z x)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x z x x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_7 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h) (tie_refl x) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x z)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_11 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_y h) (tie_refl x) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x z))))
    (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_22 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y z z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z x (tri z z z)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zzy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)))
    (tie_F_xzzz z))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `xxyxx ~ yyxxx` -/
theorem collapse_yyz_zzy_24 (h : R (tri y y z) (tri z z y)) :
    R (tri x x (tri y x x))
      (tri y y (tri x x x)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zzy_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yyz_zzy_25 (h : R (tri y y z) (tri z z y)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_yyz_zzy_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y h))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y)
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_y tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z y y))))))
    (tie_trans tie_refl tie_meet (tie_pbF_y (collapse_yyz_zzy_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))
    (tie_back tie_refl tie_meet (tie_pbF_x (collapse_yyz_zzy_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y y)
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)))))
    (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z z)
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_19 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_y tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x z z)))))))
    (tie_trans tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_20 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yyz_zzy_23 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)
    (tie_trans tie_refl tie_meet (collapse_yyz_zzy_24 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbF_y tie_pbB_x tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zzy` of `nine_apart` ties `x` and `y` -/
theorem collapse_yyz_zzy (h : R (tri y y z) (tri z z y)) :
    R x
      y :=
  (tie_pbF_x (collapse_yyz_zzy_25 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `zyz ~ yyz` -/
theorem collapse_yyz_zyz_1 (h : R (tri y y z) (tri z y z)) :
    R (tri z y z)
      (tri y y z) :=
  (tie_back tie_refl tie_meet h)

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `zyzxx ~ yyzxx` -/
theorem collapse_yyz_zyz_2 (h : R (tri y y z) (tri z y z)) :
    R (tri z y (tri z x x))
      (tri y y (tri z x x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `xxxyzyy ~ xxxzzyy` -/
theorem collapse_yyz_zyz_3 (h : R (tri y y z) (tri z y z)) :
    R (tri x x (tri x y (tri z y y)))
      (tri x x (tri x z (tri z y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri z y y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y x (tri x x y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zyz_2 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z h) (tie_refl x) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y z) x x y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x (tri x x y)))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx y)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z y y)))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `xyzyz ~ xxyyy` -/
theorem collapse_yyz_zyz_4 (h : R (tri y y z) (tri z y z)) :
    R (tri x y (tri z y z))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `zzxxxyz ~ zzzyxzx` -/
theorem collapse_yyz_zyz_5 (h : R (tri y y z) (tri z y z)) :
    R (tri z z (tri x x (tri x y z)))
      (tri z z (tri z y (tri x z x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z))))
    (tie_push tie_refl tie_cong (tie_F_xyyy z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zyz_4 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri z y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) y z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y z)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z z x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y z) z z (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x y z (tri z z (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z z x)))))
    (tie_F_xzzz (tri x z x)))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_F_zyyy in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `yyyxz ~ yyyyz` -/
theorem collapse_yyz_zyz_6 (h : R (tri y y z) (tri z y z)) :
    R (tri y y (tri y x z))
      (tri y y (tri y y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy z))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h) (tie_refl y) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y z)))
    (tie_push tie_refl tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h))))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_F_zyyy tie_pbF_y in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `yyz ~ yxz` -/
theorem collapse_yyz_zyz_7 (h : R (tri y y z) (tri z y z)) :
    R (tri y y z)
      (tri y x z) :=
  (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yyz_zyz_6 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_F_zyyy h)))

include tie_refl tie_meet tie_cong in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `xxzyz ~ xxyyz` -/
theorem collapse_yyz_zyz_8 (h : R (tri y y z) (tri z y z)) :
    R (tri x x (tri z y z))
      (tri x x (tri y y z)) :=
  (tie_push tie_refl tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `xyyyxxx ~ zyyzxxx` -/
theorem collapse_yyz_zyz_9 (h : R (tri y y z) (tri z y z)) :
    R (tri x y (tri y y (tri x x x)))
      (tri z y (tri y z (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy (tri x x x))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zyz_2 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y z x x))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) x x (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y z y)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z (tri y z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z y) z x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri x x (tri x x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y z y)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri z y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x z z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_zyz_8 tie_refl tie_meet tie_cong h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x y z y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y z y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z z (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) x x (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z z y)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z (tri y z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) z x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z z (tri x x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_zyz_2 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y z x x)))))))))

include tie_refl tie_meet tie_cong tie_N23_y in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `yyyzz ~ yzyzz` -/
theorem collapse_yyz_zyz_10 (h : R (tri y y z) (tri z y z)) :
    R (tri y y (tri y z z))
      (tri y z (tri y z z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zyz_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_y y y z z))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `yzy ~ yyy` -/
theorem collapse_yyz_zyz_11 (h : R (tri y y z) (tri z y z)) :
    R (tri y z y)
      (tri y y y) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z z)
    (tie_trans tie_refl tie_meet (collapse_yyz_zyz_10 tie_refl tie_meet tie_cong tie_N23_y h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z z))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `yxyyy ~ zxyyy` -/
theorem collapse_yyz_zyz_12 (h : R (tri y y z) (tri z y z)) :
    R (tri y x (tri y y y))
      (tri z x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x)))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h) (tie_refl y) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y z))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri z x x)))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `zxy ~ yxy` -/
theorem collapse_yyz_zyz_13 (h : R (tri y y z) (tri z y z)) :
    R (tri z x y)
      (tri y x y) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)
    (tie_trans tie_refl tie_meet (collapse_yyz_zyz_12 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z x y y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `zzzxx ~ zzzzx` -/
theorem collapse_yyz_zyz_14 (h : R (tri y y z) (tri z y z)) :
    R (tri z z (tri z x x))
      (tri z z (tri z z x)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z z z (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `zzx ~ zxx` -/
theorem collapse_yyz_zyz_15 (h : R (tri y y z) (tri z y z)) :
    R (tri z z x)
      (tri z x x) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yyz_zyz_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N23_y tie_F_xyyy in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `yzyzy ~ xyyyy` -/
theorem collapse_yyz_zyz_16 (h : R (tri y y z) (tri z y z)) :
    R (tri y z (tri y z y))
      (tri x y (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zyz_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y y y z y)))
    (tie_back tie_refl tie_meet (tie_F_xyyy y)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `yzyzz ~ xxyyy` -/
theorem collapse_yyz_zyz_17 (h : R (tri y y z) (tri z y z)) :
    R (tri y z (tri y z z))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y z z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zyz_1 tie_refl tie_meet h) (tie_refl z))
    (tie_N23_y y y z z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy z))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `xyxxyyy ~ yzxxyyy` -/
theorem collapse_yyz_zyz_18 (h : R (tri y y z) (tri z y z)) :
    R (tri x y (tri x x (tri y y y)))
      (tri y z (tri x x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri y y (tri z x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xyyy z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z y) z z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z z (tri y z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zyz_16 tie_refl tie_meet tie_cong tie_N23_y tie_F_xyyy h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri y z z))))))
    (tie_push tie_refl tie_cong (collapse_yyz_zyz_17 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `yyzyz ~ yxyyy` -/
theorem collapse_yyz_zyz_19 (h : R (tri y y z) (tri z y z)) :
    R (tri y y (tri z y z))
      (tri y x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `xyxxyyy ~ yyxxyyy` -/
theorem collapse_yyz_zyz_20 (h : R (tri y y z) (tri z y z)) :
    R (tri x y (tri x x (tri y y y)))
      (tri y y (tri x x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y y (tri y y (tri z x x)))))))))
    (tie_push tie_refl tie_cong (tie_F_xyyy z)))
    (tie_trans tie_refl tie_meet (tie_F_xyyy (tri y z z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y y z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zyz_19 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri y y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x y y z)))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri y y (tri z x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_yyz_zyz_21 (h : R (tri y y z) (tri z y z)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri z y y)))
    (tie_trans tie_refl tie_meet (collapse_yyz_zyz_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yxxx tie_F_zxxx h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z y y))))))))
    (tie_trans tie_refl tie_meet (tie_pbF_z (collapse_yyz_zyz_5 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_zyz_7 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z tie_F_zyyy tie_pbF_y h) (tie_refl x))
    (tie_N23_x z y z x)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))
    (tie_trans tie_refl tie_meet (collapse_yyz_zyz_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z (tri x x x))))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z y (tri y x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zyz_11 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_z h)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x z z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_zyz_1 tie_refl tie_meet h) (tie_refl y))
    (tie_N23_y x y z y)))
    (tie_push tie_refl tie_cong (collapse_yyz_zyz_11 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_z h))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_F_xyyy y)
    (tie_push tie_refl tie_cong (collapse_yyz_zyz_11 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_z h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y y y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zyz_11 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_z h) (tie_refl y))
    (tie_N23_y y y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zyz_1 tie_refl tie_meet h) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z z y y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_zyz_11 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_z h) (tie_refl y))
    (tie_N23_y z y y y))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y z x y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_zyz_11 tie_refl tie_meet tie_cong tie_N12_y tie_N23_y tie_pbB_z h) (tie_refl x) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x y))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_zyz_13 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x tie_pbB_y h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_z y z x y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_zyz_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_yzzz tie_pbF_z tie_pbB_x h) (tie_refl y))
    (tie_N23_x y z x y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yyz_zyz_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y z x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y z x (tri y y y))))))))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yyz_zyz_20 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y y))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yyz_zyz_22 (h : R (tri y y z) (tri z y z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_yyz_zyz_21 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ zyz` of `nine_apart` ties `x` and `y` -/
theorem collapse_yyz_zyz (h : R (tri y y z) (tri z y z)) :
    R x
      y :=
  (tie_pbF_x (collapse_yyz_zyz_22 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yyz ~ xzx` -/
theorem collapse_yyz_xzx_1 (h : R (tri y y z) (tri x z x)) :
    R (tri y y z)
      (tri x z x) :=
  h

include tie_refl tie_cong in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxyyz ~ xxxzx` -/
theorem collapse_yyz_xzx_2 (h : R (tri y y z) (tri x z x)) :
    R (tri x x (tri y y z))
      (tri x x (tri x z x)) :=
  (tie_push tie_refl tie_cong (collapse_yyz_xzx_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxyxxxx ~ xzzyxxx` -/
theorem collapse_yyz_xzx_3 (h : R (tri y y z) (tri x z x)) :
    R (tri x x (tri y x (tri x x x)))
      (tri x z (tri z y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx x))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzx_2 tie_refl tie_cong h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) x x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z (tri z x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) x x (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z z)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x z y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri z y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) y x (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri x x (tri x x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xzzyx ~ xxyxx` -/
theorem collapse_yyz_xzx_4 (h : R (tri y y z) (tri x z x)) :
    R (tri x z (tri z y x))
      (tri x x (tri y x x)) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) x x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri x x x)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzx_3 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) y x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri x x x))))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `zyyzy ~ zxzxy` -/
theorem collapse_yyz_xzx_5 (h : R (tri y y z) (tri x z x)) :
    R (tri z y (tri y z y))
      (tri z x (tri z x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y z y z y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_xzx_1 h) (tie_refl y))
    (tie_N23_z z x x y)))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xyyzz ~ xxzxz` -/
theorem collapse_yyz_xzx_6 (h : R (tri y y z) (tri x z x)) :
    R (tri x y (tri y z z))
      (tri x x (tri z x z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_xzx_1 h) (tie_refl z))
    (tie_N23_z x x x z)))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `zzzxzxy ~ zzzyxxz` -/
theorem collapse_yyz_xzx_7 (h : R (tri y y z) (tri x z x)) :
    R (tri z z (tri z x (tri z x y)))
      (tri z z (tri z y (tri x x z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzx_5 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)))
    (tie_back tie_refl tie_meet (tie_F_xzzz (tri y z y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz z) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y z z z y))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri z x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x z)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z z y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z z (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z z (tri y x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) z z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x (tri z z z))))))
    (tie_push tie_refl tie_cong (tie_F_yzzz z)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x y (tri z z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z z z x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_yzzz x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z x x) z)
    (tie_push tie_refl tie_cong (tie_N23_x z z x z)))))
    (tie_F_xzzz (tri x x z)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yyxzx ~ yxyyy` -/
theorem collapse_yyz_xzx_8 (h : R (tri y y z) (tri x z x)) :
    R (tri y y (tri x z x))
      (tri y x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzx_1 h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yyxxyyy ~ zxzxyyy` -/
theorem collapse_yyz_xzx_9 (h : R (tri y y z) (tri x z x)) :
    R (tri y y (tri x x (tri y y y)))
      (tri z x (tri z x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri y y (tri z x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z y x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_xzx_8 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri y y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x y y z))))))
    (tie_back tie_refl tie_meet (tie_F_zyyy (tri z x z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y x z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy z)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) x y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x (tri z x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) x y (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x z)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) y y z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x (tri z y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) y y (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri y y (tri z x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `zyxxz ~ yyxxy` -/
theorem collapse_yyz_xzx_10 (h : R (tri y y z) (tri x z x)) :
    R (tri z y (tri x x z))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yyz_xzx_7 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) x y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri y y y)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `zxzxy ~ yyxxy` -/
theorem collapse_yyz_xzx_11 (h : R (tri y y z) (tri x z x)) :
    R (tri z x (tri z x y))
      (tri y y (tri x x y)) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzx_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) x y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri y y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yyzxx ~ xxxxy` -/
theorem collapse_yyz_xzx_12 (h : R (tri y y z) (tri x z x)) :
    R (tri y y (tri z x x))
      (tri x x (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_1 h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z x (tri x x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxxzxyy ~ xzzyyyy` -/
theorem collapse_yyz_xzx_13 (h : R (tri y y z) (tri x z x)) :
    R (tri x x (tri x z (tri x y y)))
      (tri x z (tri z y (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x y y)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x y z x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_xzx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x y) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x y y)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x y)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) y)
    (tie_push tie_refl tie_cong (tie_N23_x y y x y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y x y)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy y))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xzzyy ~ xxxzx` -/
theorem collapse_yyz_xzx_14 (h : R (tri y y z) (tri x z x)) :
    R (tri x z (tri z y y))
      (tri x x (tri x z x)) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x y y)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzx_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) y y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri y y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xyyxyyy ~ xzxzyyy` -/
theorem collapse_yyz_xzx_15 (h : R (tri y y z) (tri x z x)) :
    R (tri x y (tri y x (tri y y y)))
      (tri x z (tri x z (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzx_8 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y z x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy x)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x z x)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z (tri x z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) z y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri y y (tri y x x)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xzxzy ~ xyyxy` -/
theorem collapse_yyz_xzx_16 (h : R (tri y y z) (tri x z x)) :
    R (tri x z (tri x z y))
      (tri x y (tri y x y)) :=
  (tie_back tie_refl tie_meet (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y y) x y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzx_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) z y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z z (tri y y y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxxxxyx ~ xxxxzzy` -/
theorem collapse_yyz_xzx_17 (h : R (tri y y z) (tri x z x)) :
    R (tri x x (tri x x (tri x y x)))
      (tri x x (tri x x (tri z z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_xzx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x))))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri x x (tri x y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_zxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri z x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y z (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) z x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y z x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) z x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z (tri x x (tri x x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx y))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxzzy ~ xxxyx` -/
theorem collapse_yyz_xzx_18 (h : R (tri y y z) (tri x z x)) :
    R (tri x x (tri z z y))
      (tri x x (tri x y x)) :=
  (tie_back tie_refl tie_meet (tie_pbF_x (collapse_yyz_xzx_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxxxzzz ~ xxxzxyx` -/
theorem collapse_yyz_xzx_19 (h : R (tri y y z) (tri x z x)) :
    R (tri x x (tri x x (tri z z z)))
      (tri x x (tri x z (tri x y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x (tri x x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_F_xyyy (tri x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_xzx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x)))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x y x)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxzzzxx ~ yxyyxxx` -/
theorem collapse_yyz_xzx_20 (h : R (tri y y z) (tri x z x)) :
    R (tri x x (tri z z (tri z x x)))
      (tri y x (tri y y (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri y y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x y)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_2 tie_refl tie_cong h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x z z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x z z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri x x (tri x x x))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yyzyy ~ xzxyy` -/
theorem collapse_yyz_xzx_21 (h : R (tri y y z) (tri x z x)) :
    R (tri y y (tri z y y))
      (tri x z (tri x y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_1 h) (tie_refl y) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yyxxyyy ~ yyyxyyx` -/
theorem collapse_yyz_xzx_22 (h : R (tri y y z) (tri x z x)) :
    R (tri y y (tri x x (tri y y y)))
      (tri y y (tri y x (tri y y x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri y y (tri z x x)))))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z y x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_xzx_8 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri y y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x y y z)))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri z x z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y y y x z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_F_xyyy x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) z)
    (tie_push tie_refl tie_cong (tie_N23_z y y x z))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy z)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) x y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x (tri z x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) x y (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z x z)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y z y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) y y z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri z x (tri z y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z x z) y y (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z z x y (tri y y (tri z x x)))))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y z y (tri z y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y y z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_xzx_21 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z z x (tri x y y) y)
    (tie_push tie_refl tie_cong (tie_N23_y z x y y))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z y (tri y y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y y)) (tie_refl y) (tie_refl (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) y y (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y y (tri y y (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y (tri y y (tri y x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri z y y)) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y (tri z y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y y z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) z y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y (tri y z y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri z y y) z y (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z y z (tri y y (tri y x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zyyy (tri y y x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xzxyx ~ xxyyy` -/
theorem collapse_yyz_xzx_23 (h : R (tri y y z) (tri x z x)) :
    R (tri x z (tri x y x))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbF_x (collapse_yyz_xzx_19 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_pbB_x h)))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzx_20 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yyz_xzx_22 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h)))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxzzz ~ xxyyy` -/
theorem collapse_yyz_xzx_24 (h : R (tri y y z) (tri x z x)) :
    R (tri x x (tri z z z))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzx_20 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri x x x)))))))
    (tie_back tie_refl tie_meet (tie_pbF_y (collapse_yyz_xzx_22 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yxzxx ~ xyyyx` -/
theorem collapse_yyz_xzx_25 (h : R (tri y y z) (tri x z x)) :
    R (tri y x (tri z x x))
      (tri x y (tri y y x)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z x))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_xzx_1 h) (tie_refl x))
    (tie_N23_z y x x x))))
    (tie_back tie_refl tie_meet (tie_F_xyyy x)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xzyxzxx ~ yyyyyxx` -/
theorem collapse_yyz_xzx_26 (h : R (tri y y z) (tri x z x)) :
    R (tri x z (tri y x (tri z x x)))
      (tri y y (tri y y (tri y x x))) :=
  (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzx_25 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z tie_F_xyyy h))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y z) y y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_21 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z x) y y x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri y y x))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy x))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yyyyy ~ xzyxz` -/
theorem collapse_yyz_xzx_27 (h : R (tri y y z) (tri x z x)) :
    R (tri y y (tri y y y))
      (tri x z (tri y x z)) :=
  (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z y) x x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x z x (tri z x x)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzx_26 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri y x x))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yyzyz ~ xzxyz` -/
theorem collapse_yyz_xzx_28 (h : R (tri y y z) (tri x z x)) :
    R (tri y y (tri z y z))
      (tri x z (tri x y z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_1 h) (tie_refl y) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y z)))

include tie_refl tie_cong in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `zxyyz ~ zxxzx` -/
theorem collapse_yyz_xzx_29 (h : R (tri y y z) (tri x z x)) :
    R (tri z x (tri y y z))
      (tri z x (tri x z x)) :=
  (tie_push tie_refl tie_cong (collapse_yyz_xzx_1 h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xzxyzzz ~ yxxzzzz` -/
theorem collapse_yyz_xzx_30 (h : R (tri y y z) (tri x z x)) :
    R (tri x z (tri x y (tri z z z)))
      (tri y x (tri x z (tri z z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_28 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri z z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) y z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri z y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) y z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y z)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z z x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z z (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z z (tri x x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz z) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z z x)))))
    (tie_F_yzzz (tri x z x))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzx_29 tie_refl tie_cong h)))
    (tie_back tie_refl tie_meet (tie_F_yzzz (tri y y z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z z z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz y) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y z z y z))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yxxzz ~ xzxyz` -/
theorem collapse_yyz_xzx_31 (h : R (tri y y z) (tri x z x)) :
    R (tri y x (tri x z z))
      (tri x z (tri x y z)) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) y z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri z z z)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzx_30 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri z z z))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `yxzxz ~ xxyyy` -/
theorem collapse_yyz_xzx_32 (h : R (tri y y z) (tri x z x)) :
    R (tri y x (tri z x z))
      (tri x x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_xzx_1 h) (tie_refl z))
    (tie_N23_z y x x z))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_xyyy z))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x))))))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `zzxxxyz ~ zzzxyzy` -/
theorem collapse_yyz_xzx_33 (h : R (tri y y z) (tri x z x)) :
    R (tri z z (tri x x (tri x y z)))
      (tri z z (tri z x (tri y z y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx y)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x y) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x y z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z))))
    (tie_push tie_refl tie_cong (tie_F_xyyy z))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_32 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) x z z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x (tri z x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) x z (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y x z)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z z z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) z z y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x (tri z z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x z) z z (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y x z (tri z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z z z z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xzzz z) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y z z z y)))))
    (tie_F_yzzz (tri y z y)))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `zxyzy ~ xxxyz` -/
theorem collapse_yyz_xzx_34 (h : R (tri y y z) (tri x z x)) :
    R (tri z x (tri y z y))
      (tri x x (tri x y z)) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yyz_xzx_33 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxxxxzz ~ xxxxyzz` -/
theorem collapse_yyz_xzx_35 (h : R (tri y y z) (tri x z x)) :
    R (tri x x (tri x x (tri x z z)))
      (tri x x (tri x x (tri y z z))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x z z) y x z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri x x z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbB_x h) (tie_refl x) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x x (tri x x z))))))
    (tie_push tie_refl tie_cong (collapse_yyz_xzx_10 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x tie_pbB_y h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzx_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h)))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzx_5 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y)) (tie_refl z) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) y z y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri y z y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h) (tie_refl z) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z x)) (tie_refl z) (tie_refl y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri x z y)))))
    (tie_push tie_refl tie_cong (collapse_yyz_xzx_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y x y)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri z z y) y)
    (tie_push tie_refl tie_cong (tie_N23_z x z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (collapse_yyz_xzx_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y x) y)
    (tie_push tie_refl tie_cong (tie_N23_y x x x y))))))
    (tie_push tie_refl tie_cong (collapse_yyz_xzx_14 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_pbB_x tie_pbB_y h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzx_2 tie_refl tie_cong h)))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y y z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y (tri z x x))))))))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzx_23 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbB_x h)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri x y x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_xzx_12 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_pbB_x h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x x y) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x y x))))))
    (tie_back tie_refl tie_meet (tie_F_xyyy (tri x x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x (tri x x x))))))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri y x x))))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xzzz y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z y y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z y y))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_24 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xyyy tie_F_zyyy tie_F_yzzz tie_pbF_y tie_pbB_x h) (tie_refl y) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y y y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y y y)))))
    (tie_push tie_refl tie_cong (collapse_yyz_xzx_27 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_zyyy tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri y x z)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri z z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_xzx_18 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_pbF_x tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x y x) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x x z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z z)) (tie_refl y) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) z y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x z (tri z y z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzx_31 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x tie_pbB_z h) (tie_refl y) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y z)) (tie_refl y) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x z x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x z y (tri z y z)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x z (tri y z y) z)
    (tie_push tie_refl tie_cong (tie_N23_z x y y z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_xzx_34 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_zxxx tie_F_xyyy tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x y z) z)
    (tie_push tie_refl tie_cong (tie_N23_y x x z z))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxxxx ~ xxxxy` -/
theorem collapse_yyz_xzx_36 (h : R (tri y y z) (tri x z x)) :
    R (tri x x (tri x x x))
      (tri x x (tri x x y)) :=
  (tie_pbB_z (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x x)) (tie_refl z) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri x z z)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzx_35 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x y)) (tie_refl z) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri y z z)))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yyz_xzx_37 (h : R (tri y y z) (tri x z x)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_x (collapse_yyz_xzx_36 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzx` of `nine_apart` ties `x` and `y` -/
theorem collapse_yyz_xzx (h : R (tri y y z) (tri x z x)) :
    R x
      y :=
  (tie_pbF_x (collapse_yyz_xzx_37 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `yyz ~ xzz` -/
theorem collapse_yyz_xzz_1 (h : R (tri y y z) (tri x z z)) :
    R (tri y y z)
      (tri x z z) :=
  h

include tie_refl tie_cong in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `xxyyz ~ xxxzz` -/
theorem collapse_yyz_xzz_2 (h : R (tri y y z) (tri x z z)) :
    R (tri x x (tri y y z))
      (tri x x (tri x z z)) :=
  (tie_push tie_refl tie_cong (collapse_yyz_xzz_1 h))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `yyzzy ~ xxzzz` -/
theorem collapse_yyz_xzz_3 (h : R (tri y y z) (tri x z z)) :
    R (tri y y (tri z z y))
      (tri x x (tri z z z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzz_1 h) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z (tri y x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `yyxxxzz ~ yyzzyxx` -/
theorem collapse_yyz_xzz_4 (h : R (tri y y z) (tri x z z)) :
    R (tri y y (tri x x (tri x z z)))
      (tri y y (tri z z (tri y x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z z))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z z))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzz_2 tie_refl tie_cong h) (tie_refl z) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z z))))))))
    (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri y y z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) y z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri y z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x y)) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x (tri z z (tri z x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x x (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z z)) (tie_refl z) (tie_refl (tri x x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x y) z z (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x z (tri z z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yzzz x))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzz_3 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xzzz tie_pbB_x h) (tie_refl x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z (tri z x x)))))))))

include tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `xyyxxxx ~ zzyxxxx` -/
theorem collapse_yyz_xzz_5 (h : R (tri y y z) (tri x z z)) :
    R (tri x y (tri y x (tri x x x)))
      (tri z z (tri y x (tri x x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri y y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y x y z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_xzz_2 tie_refl tie_cong h) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x z x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_zxxx (tri y z x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x z x (tri x y z) x)
    (tie_push tie_refl tie_cong (tie_N23_y x x z x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl z) (tie_back tie_refl tie_meet (tie_F_zxxx z)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x z z (tri x x z) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x z x)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx x))))))

include tie_refl tie_meet tie_cong tie_N23_y tie_N23_z in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `xxzzz ~ xyyzz` -/
theorem collapse_yyz_xzz_6 (h : R (tri y y z) (tri x z z)) :
    R (tri x x (tri z z z))
      (tri x y (tri y z z)) :=
  (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x y z z))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_xzz_1 h) (tie_refl z))
    (tie_N23_z x x z z))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `xyy ~ xxz` -/
theorem collapse_yyz_xzz_7 (h : R (tri y y z) (tri x z z)) :
    R (tri x y y)
      (tri x x z) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x z z)
    (tie_trans tie_refl tie_meet (collapse_yyz_xzz_6 tie_refl tie_meet tie_cong tie_N23_y tie_N23_z h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y z z))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `zzzxx ~ zzzyz` -/
theorem collapse_yyz_xzz_8 (h : R (tri y y z) (tri x z z)) :
    R (tri z z (tri z x x))
      (tri z z (tri z y z)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yzzz x))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_z y y (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_yzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x z z x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y z z) z x x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y z z (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y z z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzz_1 h) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z z z)))
    (tie_F_xzzz z)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `zyz ~ zxx` -/
theorem collapse_yyz_xzz_9 (h : R (tri y y z) (tri x z z)) :
    R (tri z y z)
      (tri z x x) :=
  (tie_back tie_refl tie_meet (tie_pbF_z (collapse_yyz_xzz_8 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbB_x h)))

include tie_refl tie_meet tie_cong tie_N12_z tie_N23_z in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `yyzyy ~ xzzyy` -/
theorem collapse_yyz_xzz_10 (h : R (tri y y z) (tri x z z)) :
    R (tri y y (tri z y y))
      (tri x z (tri z y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzz_1 h) (tie_refl y) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y)))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `yyxxxzy ~ yyyyyxx` -/
theorem collapse_yyz_xzz_11 (h : R (tri y y z) (tri x z z)) :
    R (tri y y (tri x x (tri x z y)))
      (tri y y (tri y y (tri y x x))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z x x z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x z) y)
    (tie_push tie_refl tie_cong (tie_N23_x x x z y))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx (tri z z y)))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x (tri x x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x z (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x x x)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z x z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x (tri x z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) z z (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x z (tri z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z x x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx z)) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x z) z)
    (tie_push tie_refl tie_cong (tie_N23_x x x z z)))))
    (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_yxxx z))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y (tri y x x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri x x (tri x z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri x y y)) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y (tri y x (tri x x x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x x)))) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y (tri y y x)) x x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y x)) (tie_refl x) (tie_refl (tri x x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) y x (tri x x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri x x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_zyyy x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x z (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy x)))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y z) y y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z y y y (tri y y x))))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzz_10 tie_refl tie_meet tie_cong tie_N12_z tie_N23_z h) (tie_refl y) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y y)) (tie_refl y) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x z z) y y x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x z y (tri y y x))))))
    (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_zyyy x))))))))

include tie_refl tie_meet tie_cong tie_F_xyyy in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `xyxzz ~ yyyzz` -/
theorem collapse_yyz_xzz_12 (h : R (tri y y z) (tri x z z)) :
    R (tri x y (tri x z z))
      (tri y y (tri y z z)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzz_1 h)))
    (tie_F_xyyy z))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `yyy ~ xyx` -/
theorem collapse_yyz_xzz_13 (h : R (tri y y z) (tri x z z)) :
    R (tri y y y)
      (tri x y x) :=
  (tie_back tie_refl tie_meet (tie_pbB_z (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y z z)
    (tie_trans tie_refl tie_meet (collapse_yyz_xzz_12 tie_refl tie_meet tie_cong tie_F_xyyy h)
    (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z z))))))

include tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `yyxzz ~ yxyyy` -/
theorem collapse_yyz_xzz_14 (h : R (tri y y z) (tri x z z)) :
    R (tri y y (tri x z z))
      (tri y x (tri y y y)) :=
  (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzz_1 h)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y y y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y y (tri z x x)))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_xzzz tie_pbB_x in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `xxxyyyy ~ yyxxyyy` -/
theorem collapse_yyz_xzz_15 (h : R (tri y y z) (tri x z z)) :
    R (tri x x (tri x y (tri y y y)))
      (tri y y (tri x x (tri y y y))) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_push tie_refl tie_cong (tie_F_xyyy y))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y z) y)
    (tie_push tie_refl tie_cong (tie_N23_y y y z y))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy z) (tie_refl y))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z z) y)
    (tie_push tie_refl tie_cong (tie_N23_z y y z y)))))
    (tie_F_xyyy (tri z z y))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x z)) (tie_refl z) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) x z z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri z z z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri y x z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x z)) (tie_refl z) (tie_refl (tri z x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) x z (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x (tri z z (tri z x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri x z (tri z z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y x (tri z z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z z z x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y y)) (tie_F_xzzz x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y (tri z z (tri z y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_z y z (tri z y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y z z x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z z)) (tie_refl z) (tie_refl y))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) z z y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z (tri z z y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri y z z)) z x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z z)) (tie_refl z) (tie_refl (tri y x x)))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y y) z z (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y z (tri z z (tri y x x))))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y y y (tri x z z) z)
    (tie_push tie_refl tie_cong (tie_N23_z y x z z))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (collapse_yyz_xzz_14 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_F_xyyy tie_pbB_x h) (tie_refl z))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri y y y) z)
    (tie_push tie_refl tie_cong (tie_N23_y x y y z)))))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y y)))) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y (tri x x y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl (tri y x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y (tri y x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y (tri y x x)))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri x y (tri y y x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl (tri y y x)) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y (tri y y (tri y z x)) x)
    (tie_push tie_refl tie_cong (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y)) (tie_refl y) (tie_refl z))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) y y z))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri y y z)))) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y y (tri x y y)) y x x))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y y)) (tie_refl y) (tie_refl (tri z x x)))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) y y (tri z x x)))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y y (tri y y (tri z x x)))))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `yyxxx ~ yyxxy` -/
theorem collapse_yyz_xzz_16 (h : R (tri y y z) (tri x z z)) :
    R (tri y y (tri x x x))
      (tri y y (tri x x y)) :=
  (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri y x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x y x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl y) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x y y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri y y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_back tie_refl tie_meet (tie_F_yxxx z)))
    (tie_pbF_y (collapse_yyz_xzz_4 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_xzzz tie_F_yzzz tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y y) x x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x (tri x x x)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzz_5 tie_refl tie_meet tie_cong tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri z z y) x x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y z z x (tri x x x))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzz_7 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_z h) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzz_9 tie_refl tie_meet tie_cong tie_N12_x tie_N12_z tie_N23_x tie_N23_z tie_F_xzzz tie_F_yzzz tie_pbF_z tie_pbB_x h)))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzz_7 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_z h) (tie_refl y) (tie_refl z))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z x x y z)))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y y)) (tie_refl x) (tie_refl x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x x y (tri y x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_y x x (tri y y x) x)
    (tie_push tie_refl tie_cong (tie_N23_y y y x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_F_xyyy x) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_y x y (tri y z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z y y x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x y y) y x x))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y x y y (tri z x x))))))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_N23_y x x y y))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (collapse_yyz_xzz_7 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_z h) (tie_refl y))
    (tie_N23_x x x z y)))
    (tie_pbF_y (collapse_yyz_xzz_11 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zyyy tie_F_xzzz tie_pbB_x h))))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y y y x x))
    (tie_trans tie_refl tie_meet (tie_cong (collapse_yyz_xzz_13 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N23_x tie_N23_y tie_F_xyyy tie_pbB_z h) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)))
    (tie_back tie_refl tie_meet (tie_pbB_x (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x z)) (tie_refl x) (tie_refl x))
    (tie_lift_z tie_refl tie_meet tie_N12_z tie_N23_z (tri x x x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x x (tri z x x)))
    (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_N23_x x x (tri x z x) x)
    (tie_push tie_refl tie_cong (tie_N23_z x x x x))))
    (tie_trans tie_refl tie_meet (tie_cong (tie_refl x) (tie_back tie_refl tie_meet (tie_F_yxxx x)) (tie_refl x))
    (tie_trans tie_refl tie_meet (tie_N23_x x y (tri x x x) x)
    (tie_push tie_refl tie_cong (tie_N23_x x x x x)))))
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x x)) (tie_refl x) (tie_refl x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x (tri x y x) x x x))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x y x (tri x x x)))))))))
    (tie_trans tie_refl tie_meet (tie_back tie_refl tie_meet (tie_push tie_refl tie_cong (collapse_yyz_xzz_7 tie_refl tie_meet tie_cong tie_N12_y tie_N12_z tie_N23_y tie_N23_z tie_pbB_z h)))
    (tie_pbB_y (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri x x x) y y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x x x y (tri y y y)))
    (tie_trans tie_refl tie_meet (collapse_yyz_xzz_15 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_xyyy tie_F_xzzz tie_pbB_x h)
    (tie_back tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_trans tie_refl tie_meet (tie_cong (tie_back tie_refl tie_meet (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x y)) (tie_refl y) (tie_refl y))
    (tie_lift_y tie_refl tie_meet tie_N12_y tie_N23_y (tri y y x) x y y))
    (tie_lift_x tie_refl tie_meet tie_N12_x tie_N23_x y y x (tri y y y)))))))))))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart`: `xxx ~ xxy` -/
theorem collapse_yyz_xzz_17 (h : R (tri y y z) (tri x z z)) :
    R (tri x x x)
      (tri x x y) :=
  (tie_pbF_y (collapse_yyz_xzz_16 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

include tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_x tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z in
/-- the cube law with the pair `yyz ~ xzz` of `nine_apart` ties `x` and `y` -/
theorem collapse_yyz_xzz (h : R (tri y y z) (tri x z z)) :
    R x
      y :=
  (tie_pbF_x (collapse_yyz_xzz_17 tie_refl tie_meet tie_cong tie_N12_x tie_N12_y tie_N12_z tie_N23_x tie_N23_y tie_N23_z tie_F_yxxx tie_F_zxxx tie_F_xyyy tie_F_zyyy tie_F_xzzz tie_F_yzzz tie_pbF_y tie_pbF_z tie_pbB_x tie_pbB_y tie_pbB_z h))

end words

end Tristar3
