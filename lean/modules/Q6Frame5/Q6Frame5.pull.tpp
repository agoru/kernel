-- T++ 0.1
module Q6Frame5
uses Q6Levels5

-- # The cube law read at the frame `(x^5, y^5, z^5)`: a theorem at another frame
--
-- Over `Q6Levels5` and the files under it, whose law is in `Prelude3` (the side's cube clauses and the demand, assumed
-- there). Nothing here is assumed.
--
-- **The frame** `lv5` reads each letter `a` as the word `a^5 = [a a [a a a]]`, and lists, for every rule of the law that
-- names a letter and ties by `R` alone, the theorem written before that is that rule with each letter read so: the
-- nesting (`nest12_<a>5`, `nest23_<a>5`) and the cube clauses in front (`lv5F_*`) of `Q6Levels5`, closed ties, and the
-- pull-back along a doubled `a^5` in front and behind (`pbF5_*`, `pbB5_*`), derived rules written here, each from its
-- one premise. So every rule of the law has its image: the law's 21 rules hold at `lv5`. The emitter checks that each
-- is the image of its rule, and writes the frame's list here. A theorem read at the frame is applied at
-- those alone: its letters are the frame's three words, and each rule it names is passed as its image. So the theorem at
-- the frame is a substitution instance of a closed tie, at those theorems: no map on words is written, and no word but
-- the frame's three is read.
--
-- * **The pull-back along a doubled `a^5`** (`pbF5_*` in front, undo at `a^5`; `pbB5_*` behind, odnu at `a^5`): from
--   `[a^5 a^5 u] ~ [a^5 a^5 v]`, `u ~ v`, a chain from the premise: `a^5 a^5` written as five doubled letters by the
--   nesting at `a` (`unnest5_*`, `unnest5b_*`, six steps each) on each side, then the pull-back along the doubled `a`
--   five times.
--
-- * **The vertex at the frame** (`theta_YP_XT_frame5`, `theta_YP_ZTp_frame5`): `theta_YP_XT` and `theta_YP_ZTp` read at
--   the frame, one application each. They are the ties of `theta_YP_XT_level5` and `theta_YP_ZTp_level5`, which
--   rewrite each cube step by hand.
-- * **Twice** (`theta_YP_XT_frame25`): `theta_YP_XT_frame5` read at the frame again, the vertex at
--   `(x^25, y^25, z^25)`.
--
-- At the square law every rule is a closed tie, and the frame's images are closed ties of `Q6Levels5`.
--
-- Each tie says that its pair holds, and no more.
--
-- Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.

section The pull-back along a doubled `a^5`, in front and behind: derived rules, each a chain from its one premise

ties
  -- `x^5 x^5` in front of every word, as five doubled letters: the nesting at `x` and the form alone
  (unnest5_x): w in Word : [[x x [x x x]] [x x [x x x]] w] ~ [x x [x x [x x [x x [x x w]]]]]
  -- the pull-back along `x^5 x^5` in front (undo at `x^5`): `unnest5_x` on each side, then the pull-back along the doubled `x` five times
  (pbF5_x): u, v in Word, [[x x [x x x]] [x x [x x x]] u] ~ [[x x [x x x]] [x x [x x x]] v] : u ~ v
  -- `x^5 x^5` behind of every word, as five doubled letters: the nesting at `x` and the form alone
  (unnest5b_x): w in Word : [w [x x [x x x]] [x x [x x x]]] ~ [[[[[w x x] x x] x x] x x] x x]
  -- the pull-back along `x^5 x^5` behind (odnu at `x^5`): `unnest5b_x` on each side, then the pull-back along the doubled `x` five times
  (pbB5_x): u, v in Word, [u [x x [x x x]] [x x [x x x]]] ~ [v [x x [x x x]] [x x [x x x]]] : u ~ v
  -- `y^5 y^5` in front of every word, as five doubled letters: `unnest5_x` read at the relabelling `swap_xy` (`x` and
  -- `y` exchanged), one application
  (unnest5_y): w in Word : [[y y [y y y]] [y y [y y y]] w] ~ [y y [y y [y y [y y [y y w]]]]]
  -- the pull-back along `y^5 y^5` in front (undo at `y^5`): `pbF5_x` read at the relabelling `swap_xy` (`x` and `y`
  -- exchanged), one application
  (pbF5_y): u, v in Word, [[y y [y y y]] [y y [y y y]] u] ~ [[y y [y y y]] [y y [y y y]] v] : u ~ v
  -- `y^5 y^5` behind of every word, as five doubled letters: `unnest5b_x` read at the relabelling `swap_xy` (`x` and
  -- `y` exchanged), one application
  (unnest5b_y): w in Word : [w [y y [y y y]] [y y [y y y]]] ~ [[[[[w y y] y y] y y] y y] y y]
  -- the pull-back along `y^5 y^5` behind (odnu at `y^5`): `pbB5_x` read at the relabelling `swap_xy` (`x` and `y`
  -- exchanged), one application
  (pbB5_y): u, v in Word, [u [y y [y y y]] [y y [y y y]]] ~ [v [y y [y y y]] [y y [y y y]]] : u ~ v
  -- `z^5 z^5` in front of every word, as five doubled letters: `unnest5_x` read at the relabelling `cyc_xzy` (`x`
  -- read as `z`, `y` as `x`, `z` as `y`), one application
  (unnest5_z): w in Word : [[z z [z z z]] [z z [z z z]] w] ~ [z z [z z [z z [z z [z z w]]]]]
  -- the pull-back along `z^5 z^5` in front (undo at `z^5`): `pbF5_x` read at the relabelling `cyc_xzy` (`x` read as
  -- `z`, `y` as `x`, `z` as `y`), one application
  (pbF5_z): u, v in Word, [[z z [z z z]] [z z [z z z]] u] ~ [[z z [z z z]] [z z [z z z]] v] : u ~ v
  -- `z^5 z^5` behind of every word, as five doubled letters: `unnest5b_x` read at the relabelling `cyc_xzy` (`x` read
  -- as `z`, `y` as `x`, `z` as `y`), one application
  (unnest5b_z): w in Word : [w [z z [z z z]] [z z [z z z]]] ~ [[[[[w z z] z z] z z] z z] z z]
  -- the pull-back along `z^5 z^5` behind (odnu at `z^5`): `pbB5_x` read at the relabelling `cyc_xzy` (`x` read as
  -- `z`, `y` as `x`, `z` as `y`), one application
  (pbB5_z): u, v in Word, [u [z z [z z z]] [z z [z z z]]] ~ [v [z z [z z z]] [z z [z z z]]] : u ~ v
proof
  (unnest5_x) tie_meet(tie_meet(tie_N23_x([x x [x x x]], x, [x x x], w), tie_refl([[x x [x x x]] [x x [x x x]] w])), tie_meet(tie_meet(tie_N23_x(x, x, x, [x x [x [x x x] w]]), tie_meet(tie_N23_x(x, [x x x], x, [x [x x x] w]), tie_meet(tie_N12_x(x, [x x x], x, [x [x x x] w]), tie_cong(tie_N23_x(x, x, x, x), tie_refl(x), tie_refl([x [x x x] w]))))), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_N23_x(x, x, x, w))))))
  (pbF5_x) tie_pbF_x(tie_pbF_x(tie_pbF_x(tie_pbF_x(tie_pbF_x(tie_trans(tie_back(unnest5_x(u)), tie_trans(premise(1), unnest5_x(v))))))))
  (unnest5b_x) tie_meet(tie_N12_x(w, x, [x x x], [x x [x x x]]), tie_meet(tie_N12_x([w x x], x, x, [x x [x x x]]), tie_meet(tie_N23_x([[w x x] x x], x, x, [x x x]), tie_meet(tie_N12_x([[w x x] x x], x, x, [x x x]), tie_meet(tie_N23_x([[[w x x] x x] x x], x, x, x), tie_meet(tie_N12_x([[[w x x] x x] x x], x, x, x), tie_refl([[[[[w x x] x x] x x] x x] x x])))))))
  (pbB5_x) tie_pbB_x(tie_pbB_x(tie_pbB_x(tie_pbB_x(tie_pbB_x(tie_trans(tie_back(unnest5b_x(u)), tie_trans(premise(1), unnest5b_x(v))))))))
  (unnest5_y) at(swap_xy, unnest5_x, w)
  (pbF5_y) at(swap_xy, pbF5_x, premise(1))
  (unnest5b_y) at(swap_xy, unnest5b_x, w)
  (pbB5_y) at(swap_xy, pbB5_x, premise(1))
  (unnest5_z) at(cyc_xzy, unnest5_x, w)
  (pbF5_z) at(cyc_xzy, pbF5_x, premise(1))
  (unnest5b_z) at(cyc_xzy, unnest5b_x, w)
  (pbB5_z) at(cyc_xzy, pbB5_x, premise(1))

section The frame `(x^5, y^5, z^5)`: each letter read as its fifth power, each rule of the law at its image

frame lv5: [x x [x x x]], [y y [y y y]], [z z [z z z]]
  image tie_N12_x := nest12_x5
  image tie_N23_x := nest23_x5
  image tie_N12_y := nest12_y5
  image tie_N23_y := nest23_y5
  image tie_N12_z := nest12_z5
  image tie_N23_z := nest23_z5
  image tie_F_yxxx := lv5F_yx
  image tie_F_zxxx := lv5F_zx
  image tie_F_xyyy := lv5F_xy
  image tie_F_zyyy := lv5F_zy
  image tie_F_xzzz := lv5F_xz
  image tie_F_yzzz := lv5F_yz
  image tie_pbF_x := pbF5_x
  image tie_pbF_y := pbF5_y
  image tie_pbF_z := pbF5_z
  image tie_pbB_x := pbB5_x
  image tie_pbB_y := pbB5_y
  image tie_pbB_z := pbB5_z

section The vertex read at the frame: one application of the theorem at level n, and of that one again

ties
  -- the vertex `yyy.P ~ xxx.T` at the frame `(x^5, y^5, z^5)`, in every context `U W`: `theta_YP_XT` read at
  -- the frame `lv5`, each rule it names at its image there; the tie of `theta_YP_XT_level5`
  (theta_YP_XT_frame5): U, W in Word : [[y y [y y y]] [y y [y y y]] [[y y [y y y]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] U W]]]]] ~ [[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [[y y [y y y]] [y y [y y y]] [[y y [y y y]] U W]]]]]
  -- the vertex `yyy.P ~ zzz.T'` at the frame `(x^5, y^5, z^5)`, in every context `U W`: `theta_YP_ZTp` read
  -- at the frame `lv5`, each rule it names at its image there; the tie of `theta_YP_ZTp_level5`
  (theta_YP_ZTp_frame5): U, W in Word : [[y y [y y y]] [y y [y y y]] [[y y [y y y]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] U W]]]]] ~ [[z z [z z z]] [z z [z z z]] [[z z [z z z]] [y y [y y y]] [[y y [y y y]] [y y [y y y]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] U W]]]]]
  -- the vertex `yyy.P ~ xxx.T` at the frame `(x^25, y^25, z^25)`, in every context `U W`:
  -- `theta_YP_XT_frame5` read at the frame `lv5` again
  (theta_YP_XT_frame25): U, W in Word : [[[y y [y y y]] [y y [y y y]] [[y y [y y y]] [y y [y y y]] [y y [y y y]]]] [[y y [y y y]] [y y [y y y]] [[y y [y y y]] [y y [y y y]] [y y [y y y]]]] [[[y y [y y y]] [y y [y y y]] [[y y [y y y]] [y y [y y y]] [y y [y y y]]]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] U W]]]]] ~ [[[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[x x [x x x]] [x x [x x x]] [[x x [x x x]] [x x [x x x]] [x x [x x x]]]] [[[y y [y y y]] [y y [y y y]] [[y y [y y y]] [y y [y y y]] [y y [y y y]]]] [[y y [y y y]] [y y [y y y]] [[y y [y y y]] [y y [y y y]] [y y [y y y]]]] [[[y y [y y y]] [y y [y y y]] [[y y [y y y]] [y y [y y y]] [y y [y y y]]]] U W]]]]]
proof
  (theta_YP_XT_frame5) at(lv5, theta_YP_XT, U, W)
  (theta_YP_ZTp_frame5) at(lv5, theta_YP_ZTp, U, W)
  (theta_YP_XT_frame25) at(lv5, theta_YP_XT_frame5, U, W)
