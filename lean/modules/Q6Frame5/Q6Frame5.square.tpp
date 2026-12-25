-- T++ 0.1
module Q6Frame5
uses Q6Levels5

-- # The cube law read at the frame `(x^5, y^5, z^5)`: a theorem at another frame
--
-- Over `Q6Levels5` and the files under it, whose law is in `Prelude3` (the side's cube clauses and the demand, assumed
-- there). Nothing here is assumed.
--
-- **The frame** `lv5` reads each letter `a` as the word `a^5 = [a a [a a a]]`, and lists, for every rule of the law that
-- names a letter, the closed tie written before that is that rule with each letter read so: the nesting
-- (`nest12_<a>5`, `nest23_<a>5`), the cube clauses in front and behind (`lv5F_*`, `lv5B_*`) and the square at every
-- ordered pair, in front and behind (`lv5S_*`, `lv5SB_*`), all of `Q6Levels5`. The emitter checks that each is the image
-- of its rule, and writes the frame's list here. A theorem read at the frame is applied at those ties alone: its letters
-- are the frame's three words, and each rule it names is passed as its image. So the theorem at the frame is a
-- substitution instance of a closed tie, at closed ties: no map on words is written, and no word but the frame's three is
-- read.
--
-- * **The vertex at the frame** (`theta_YP_XT_frame5`, `theta_YP_ZTp_frame5`): `theta_YP_XT` and `theta_YP_ZTp` read at
--   the frame, one application each. They are the ties of `theta_YP_XT_level5` and `theta_YP_ZTp_level5`, which
--   rewrite each cube step by hand.
-- * **Twice** (`theta_YP_XT_frame25`): `theta_YP_XT_frame5` read at the frame again, the vertex at
--   `(x^25, y^25, z^25)`.
--
-- At the pull law the pull-back along a doubled letter is a rule with a premise, and its image at the frame is a
-- derived rule from that premise read at the frame, the pull-back along a doubled `a^5`: there this file writes it first.
--
-- Each tie says that its pair holds, and no more.
--
-- Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.

section The frame `(x^5, y^5, z^5)`: each letter read as its fifth power, each rule of the law at its image

frame lv5: [x x [x x x]], [y y [y y y]], [z z [z z z]]
  image tie_N12_x := nest12_x5
  image tie_N23_x := nest23_x5
  image tie_N12_y := nest12_y5
  image tie_N23_y := nest23_y5
  image tie_N12_z := nest12_z5
  image tie_N23_z := nest23_z5
  image tie_F_yxxx := lv5F_yx
  image tie_B_yxxx := lv5B_yx
  image tie_F_zxxx := lv5F_zx
  image tie_B_zxxx := lv5B_zx
  image tie_F_xyyy := lv5F_xy
  image tie_B_xyyy := lv5B_xy
  image tie_F_zyyy := lv5F_zy
  image tie_B_zyyy := lv5B_zy
  image tie_F_xzzz := lv5F_xz
  image tie_B_xzzz := lv5B_xz
  image tie_F_yzzz := lv5F_yz
  image tie_B_yzzz := lv5B_yz
  image tie_SF_x_y := lv5S_xy
  image tie_SB_x_y := lv5SB_xy
  image tie_SF_x_z := lv5S_xz
  image tie_SB_x_z := lv5SB_xz
  image tie_SF_y_x := lv5S_yx
  image tie_SB_y_x := lv5SB_yx
  image tie_SF_y_z := lv5S_yz
  image tie_SB_y_z := lv5SB_yz
  image tie_SF_z_x := lv5S_zx
  image tie_SB_z_x := lv5SB_zx
  image tie_SF_z_y := lv5S_zy
  image tie_SB_z_y := lv5SB_zy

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
