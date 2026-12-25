-- T++ 0.1
module Q6Cubes
uses Q6Colour, Q6Levels5

-- # The frame of the cubes: the pull-backs along a doubled cube, the frame, and a theorem read at it
--
-- Over `Q6Colour`, whose closed ties are the law's rules at the frame of the cubes `(x^3, y^3, z^3)` that name a letter
-- and tie by `R` alone, and `Q6Levels5`, whose vertex is read at that frame here. Nothing here is assumed.
--
-- At the pull law a frame lists, for every rule that names a letter and ties by `R` alone, the theorem written before that
-- is that rule with each letter read as its word: the nesting at the cubes (`colour_N12_<a>`, `colour_N23_<a>`) and the
-- cube clauses in front (`colour_F_<b><a>`) of `Q6Colour`, closed ties, and the pull-back along a doubled cube in front and
-- behind (`pbF3_<a>`, `pbB3_<a>`), derived rules written here, each from its one premise. So every rule of the law has its
-- image. The emitter checks that each is the image of its rule, and writes the frame's list here. A theorem read at the frame is applied at those alone: its letters are the three cubes,
-- and each rule it names is passed as its image. So the theorem at the frame is a substitution instance of a closed tie at
-- those theorems: no map on words is written, and no word but the three cubes is read.
--
-- * **The pull-back along a doubled cube** (`pbF3_<a>` in front, undo at `a^3`; `pbB3_<a>` behind, odnu at `a^3`): from
--   `[a^3 a^3 u] ~ [a^3 a^3 v]`, `u ~ v`, a chain from the premise: `a^3 a^3` written as three doubled letters by the
--   nesting at `a` (`unnest3_<a>`, `unnest3b_<a>`, three steps each) on each side, then the pull-back along the doubled `a`
--   three times.
-- * **The vertex at the cubes** (`theta_YP_XT_cube`, `theta_YP_ZTp_cube`): the vertex of `Q6Levels5` read at the frame
--   `cube`, one application of the theorem at the letters.

section The pull-back along a doubled cube, in front and behind, from the pull-back along the doubled letter

ties
  -- `x^3 x^3` in front of every word, as three doubled letters: the nesting at `x` and the form alone
  (unnest3_x): w in Word : [[x x x] [x x x] w] ~ [x x [x x [x x w]]]
  -- the pull-back along `x^3 x^3` in front (undo at `x^3`): the nesting at `x` on each side (the steps of
  -- `unnest3_x`, written out), then the pull-back along the doubled `x` three times
  (pbF3_x): u, v in Word, [[x x x] [x x x] u] ~ [[x x x] [x x x] v] : u ~ v
  -- `x^3 x^3` behind every word, as three doubled letters: the nesting at `x` and the form alone
  (unnest3b_x): w in Word : [w [x x x] [x x x]] ~ [[[w x x] x x] x x]
  -- the pull-back along `x^3 x^3` behind (odnu at `x^3`): `unnest3b_x` on each side, then the pull-back along the doubled `x` three times
  (pbB3_x): u, v in Word, [u [x x x] [x x x]] ~ [v [x x x] [x x x]] : u ~ v
  -- `y^3 y^3` in front of every word, as three doubled letters: `unnest3_x` read at the relabelling `swap_xy` (`x`
  -- and `y` exchanged), one application
  (unnest3_y): w in Word : [[y y y] [y y y] w] ~ [y y [y y [y y w]]]
  -- the pull-back along `y^3 y^3` in front (undo at `y^3`): `pbF3_x` read at the relabelling `swap_xy` (`x` and `y`
  -- exchanged), one application
  (pbF3_y): u, v in Word, [[y y y] [y y y] u] ~ [[y y y] [y y y] v] : u ~ v
  -- `y^3 y^3` behind every word, as three doubled letters: `unnest3b_x` read at the relabelling `swap_xy` (`x` and
  -- `y` exchanged), one application
  (unnest3b_y): w in Word : [w [y y y] [y y y]] ~ [[[w y y] y y] y y]
  -- the pull-back along `y^3 y^3` behind (odnu at `y^3`): `pbB3_x` read at the relabelling `swap_xy` (`x` and `y`
  -- exchanged), one application
  (pbB3_y): u, v in Word, [u [y y y] [y y y]] ~ [v [y y y] [y y y]] : u ~ v
  -- `z^3 z^3` in front of every word, as three doubled letters: `unnest3_x` read at the relabelling `cyc_xzy` (`x`
  -- read as `z`, `y` as `x`, `z` as `y`), one application
  (unnest3_z): w in Word : [[z z z] [z z z] w] ~ [z z [z z [z z w]]]
  -- the pull-back along `z^3 z^3` in front (undo at `z^3`): `pbF3_x` read at the relabelling `cyc_xzy` (`x` read as
  -- `z`, `y` as `x`, `z` as `y`), one application
  (pbF3_z): u, v in Word, [[z z z] [z z z] u] ~ [[z z z] [z z z] v] : u ~ v
  -- `z^3 z^3` behind every word, as three doubled letters: `unnest3b_x` read at the relabelling `cyc_xzy` (`x` read
  -- as `z`, `y` as `x`, `z` as `y`), one application
  (unnest3b_z): w in Word : [w [z z z] [z z z]] ~ [[[w z z] z z] z z]
  -- the pull-back along `z^3 z^3` behind (odnu at `z^3`): `pbB3_x` read at the relabelling `cyc_xzy` (`x` read as
  -- `z`, `y` as `x`, `z` as `y`), one application
  (pbB3_z): u, v in Word, [u [z z z] [z z z]] ~ [v [z z z] [z z z]] : u ~ v
proof
  (unnest3_x) tie_meet(tie_meet(tie_N23_x(x, x, [x x x], w), tie_meet(tie_N12_x(x, x, [x x x], w), tie_refl([[x x x] [x x x] w]))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_x(x, x, x, w)))
  (pbF3_x) tie_pbF_x(tie_pbF_x(tie_pbF_x(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_x(x, x, x, u)), tie_meet(tie_N23_x(x, x, [x x x], u), tie_meet(tie_meet(tie_N23_x(x, x, [x x x], v), tie_meet(tie_N12_x(x, x, [x x x], v), tie_meet(premise(1), tie_N12_x(x, x, [x x x], u)))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_x(x, x, x, v))))))))
  (unnest3b_x) tie_meet(tie_N12_x(w, x, x, [x x x]), tie_meet(tie_N23_x([w x x], x, x, x), tie_meet(tie_N12_x([w x x], x, x, x), tie_refl([[[w x x] x x] x x]))))
  (pbB3_x) tie_pbB_x(tie_pbB_x(tie_pbB_x(tie_trans(tie_back(unnest3b_x(u)), tie_trans(premise(1), unnest3b_x(v))))))
  (unnest3_y) at(swap_xy, unnest3_x, w)
  (pbF3_y) at(swap_xy, pbF3_x, premise(1))
  (unnest3b_y) at(swap_xy, unnest3b_x, w)
  (pbB3_y) at(swap_xy, pbB3_x, premise(1))
  (unnest3_z) at(cyc_xzy, unnest3_x, w)
  (pbF3_z) at(cyc_xzy, pbF3_x, premise(1))
  (unnest3b_z) at(cyc_xzy, unnest3b_x, w)
  (pbB3_z) at(cyc_xzy, pbB3_x, premise(1))

frame cube: [x x x], [y y y], [z z z]
  image tie_N12_x := colour_N12_x
  image tie_N23_x := colour_N23_x
  image tie_N12_y := colour_N12_y
  image tie_N23_y := colour_N23_y
  image tie_N12_z := colour_N12_z
  image tie_N23_z := colour_N23_z
  image tie_F_yxxx := colour_F_yx
  image tie_F_zxxx := colour_F_zx
  image tie_F_xyyy := colour_F_xy
  image tie_F_zyyy := colour_F_zy
  image tie_F_xzzz := colour_F_xz
  image tie_F_yzzz := colour_F_yz
  image tie_pbF_x := pbF3_x
  image tie_pbF_y := pbF3_y
  image tie_pbF_z := pbF3_z
  image tie_pbB_x := pbB3_x
  image tie_pbB_y := pbB3_y
  image tie_pbB_z := pbB3_z

section The vertex read at the frame of the cubes: one application of the theorem at the letters

ties
  -- the vertex `yyy.P ~ xxx.T` at the frame of the cubes `(x^3, y^3, z^3)`, in every context `U W`: `theta_YP_XT` read at the frame `cube`, each rule it names at its image there
  (theta_YP_XT_cube): U, W in Word : [[y y y] [y y y] [[y y y] [x x x] [[x x x] [x x x] [[x x x] [x x x] [[x x x] U W]]]]] ~ [[x x x] [x x x] [[x x x] [x x x] [[x x x] [x x x] [[y y y] [y y y] [[y y y] U W]]]]]
  -- the vertex `yyy.P ~ zzz.T'` at the frame of the cubes `(x^3, y^3, z^3)`, in every context `U W`: `theta_YP_ZTp` read at the frame `cube`, each rule it names at its image there
  (theta_YP_ZTp_cube): U, W in Word : [[y y y] [y y y] [[y y y] [x x x] [[x x x] [x x x] [[x x x] [x x x] [[x x x] U W]]]]] ~ [[z z z] [z z z] [[z z z] [y y y] [[y y y] [y y y] [[x x x] [x x x] [[x x x] U W]]]]]
proof
  (theta_YP_XT_cube) at(cube, theta_YP_XT, U, W)
  (theta_YP_ZTp_cube) at(cube, theta_YP_ZTp, U, W)
