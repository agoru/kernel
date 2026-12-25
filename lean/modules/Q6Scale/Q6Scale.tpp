-- T++ 0.1
module Q6Scale
uses Q6

-- # The scale `a -> a^5`: the cube clauses and the square, rewritten, are ties of the cube law
--
-- Over `Q6`, whose law is in `Prelude3` (the side's cube clauses and the demand, assumed there). The square is used through the square at every pair of
-- letters of `Q6`. Nothing here is assumed.
--
-- The scale is the substitution `x -> x^5`, `y -> y^5`, `z -> z^5`. It completes each letter to the centre,
-- `a.a^5 = a^6`: it reads each letter's cycle of six backwards.
--
-- * **The cube clauses** (`scale_<a>_<b>`): each clause `aaa.b ~ c.aaa`, every letter written as its fifth power, is a
--   tie: `a^15.b^5 ~ c^5.a^15`, by moving each `b` across `a^15`, five cube clauses for each letter, the letter
--   turned at each cube.
-- * **The square** (`scale_square_<a>_<b>`): `a^30 ~ b^30`, by five square steps.
--
-- So the scale carries each cube clause and the square, in front of every word, to a tie of the law. Not written here:
-- the cube clauses and the square behind every word rewritten (`tie_B_*`, `tie_SB_*`). That it carries every tie is a
-- schema over the ties and is not stated; that it keeps the classes of count 3 apart, and that it is a duality and not
-- a copy of the law at another scale, are separations, not stated here.
--
-- Each proof is its chain written out, each step a cube clause or the square at its place, read in front when it
-- starts at an even place and behind the letter before it otherwise.
--
-- Each tie says that its pair holds, and no more.
--
-- Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.

section The cube clauses, every letter written as its fifth power

ties
  -- the cube clause `xxx.y ~ z.xxx` with every letter written as its fifth power: `(x^5)^3.y^5 ~ z^5.(x^5)^3` (25 cube
  -- steps)
  (scale_x_y): W in Word : [x x [x x [x x [x x [x x [x x [x x [x y [y y [y y W]]]]]]]]]] ~ [z z [z z [z x [x x [x x [x x [x x [x x [x x [x x W]]]]]]]]]]
  -- the cube clause `xxx.z ~ y.xxx` with every letter written as its fifth power: `scale_x_y` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (scale_x_z): W in Word : [x x [x x [x x [x x [x x [x x [x x [x z [z z [z z W]]]]]]]]]] ~ [y y [y y [y x [x x [x x [x x [x x [x x [x x [x x W]]]]]]]]]]
  -- the cube clause `yyy.x ~ z.yyy` with every letter written as its fifth power: `scale_x_y` read at the relabelling
  -- `swap_xy` (`x` and `y` exchanged), one application
  (scale_y_x): W in Word : [y y [y y [y y [y y [y y [y y [y y [y x [x x [x x W]]]]]]]]]] ~ [z z [z z [z y [y y [y y [y y [y y [y y [y y [y y W]]]]]]]]]]
  -- the cube clause `yyy.z ~ x.yyy` with every letter written as its fifth power: `scale_x_y` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (scale_y_z): W in Word : [y y [y y [y y [y y [y y [y y [y y [y z [z z [z z W]]]]]]]]]] ~ [x x [x x [x y [y y [y y [y y [y y [y y [y y [y y W]]]]]]]]]]
  -- the cube clause `zzz.x ~ y.zzz` with every letter written as its fifth power: `scale_x_y` read at the relabelling
  -- `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application
  (scale_z_x): W in Word : [z z [z z [z z [z z [z z [z z [z z [z x [x x [x x W]]]]]]]]]] ~ [y y [y y [y z [z z [z z [z z [z z [z z [z z [z z W]]]]]]]]]]
  -- the cube clause `zzz.y ~ x.zzz` with every letter written as its fifth power: `scale_x_y` read at the relabelling
  -- `swap_xz` (`x` and `z` exchanged), one application
  (scale_z_y): W in Word : [z z [z z [z z [z z [z z [z z [z z [z y [y y [y y W]]]]]]]]]] ~ [x x [x x [x z [z z [z z [z z [z z [z z [z z [z z W]]]]]]]]]]
proof
  (scale_x_y) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_x(x, x, [x z z], [z x [x x [y x [x x [z x [x x W]]]]]]), tie_meet(tie_meet(tie_N23_x(x, y, [x x z], [z x [x x [y x [x x [z x [x x W]]]]]]), tie_cong(tie_refl(x), tie_F_yxxx(z), tie_refl([z x [x x [y x [x x [z x [x x W]]]]]]))), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, [z x [x x [y x [x x [z x [x x W]]]]]]), tie_refl([x [x x z] [z x [x x [y x [x x [z x [x x W]]]]]]])), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_N23_x(z, x, [x y y], [x x [x x [x x W]]]), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], [x x [x x [x x W]]]), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([x x [x x [x x W]]]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, [x x [x x [x x W]]]), tie_refl([x [x x y] [x x [x x [x x W]]]])), tie_meet(tie_F_zxxx([x x [x x [x x W]]]), tie_refl([z x [x x [x x [x x [x x W]]]]])))))), tie_cong(tie_refl(z), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, x, y, [x x [x x [x x W]]]), tie_refl([x [x y y] [x x [x x [x x W]]]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_x(y, x, [x z x], [x x W]), tie_meet(tie_meet(tie_N23_x(y, y, [x x x], [x x W]), tie_cong(tie_refl(y), tie_F_yxxx(x), tie_refl([x x W]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, x, [x x W])))), tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, x, [x x W]))))))))), tie_meet(tie_F_yxxx([z z [z x [x x [x x [x x [x x W]]]]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, [z x [x x [x x [x x [x x W]]]]])), tie_meet(tie_N23_x(y, x, [x z z], [z x [x x [x x [x x [x x W]]]]]), tie_meet(tie_meet(tie_N23_x(y, y, [x x z], [z x [x x [x x [x x [x x W]]]]]), tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl([z x [x x [x x [x x [x x W]]]]]))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, [z x [x x [x x [x x [x x W]]]]]), tie_refl([x [x x z] [z x [x x [x x [x x [x x W]]]]]])), tie_meet(tie_F_yxxx([z x [x x [x x [x x [x x W]]]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, x, [x x [x x [x x [x x W]]]])), tie_meet(tie_N23_x(y, x, [x z x], [x x [x x [x x [x x W]]]]), tie_meet(tie_meet(tie_N23_x(y, y, [x x x], [x x [x x [x x [x x W]]]]), tie_cong(tie_refl(y), tie_F_yxxx(x), tie_refl([x x [x x [x x [x x W]]]]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, x, [x x [x x [x x [x x W]]]]))))))))))))))))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(x, x, z, [z x [x x [y x [x x [z x [x x W]]]]]]), tie_refl([x [x z z] [z x [x x [y x [x x [z x [x x W]]]]]]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_F_zxxx([y y [y x [x x [z x [x x W]]]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y x [x x [z x [x x W]]]])), tie_meet(tie_N23_x(z, x, [x y y], [y x [x x [z x [x x W]]]]), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], [y x [x x [z x [x x W]]]]), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y x [x x [z x [x x W]]]]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, [y x [x x [z x [x x W]]]]), tie_refl([x [x x y] [y x [x x [z x [x x W]]]]])), tie_meet(tie_F_zxxx([y x [x x [z x [x x W]]]]), tie_refl([z x [x x [y x [x x [z x [x x W]]]]]])))))))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_x(x, x, [x z z], [z z [z x [x x W]]]), tie_meet(tie_meet(tie_N23_x(x, y, [x x z], [z z [z x [x x W]]]), tie_cong(tie_refl(x), tie_F_yxxx(z), tie_refl([z z [z x [x x W]]]))), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, [z z [z x [x x W]]]), tie_refl([x [x x z] [z z [z x [x x W]]]])), tie_meet(tie_F_yxxx([z z [z x [x x W]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, [z x [x x W]])), tie_meet(tie_N23_x(y, x, [x z z], [z x [x x W]]), tie_meet(tie_meet(tie_N23_x(y, y, [x x z], [z x [x x W]]), tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl([z x [x x W]]))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, [z x [x x W]]), tie_refl([x [x x z] [z x [x x W]]])), tie_meet(tie_F_yxxx([z x [x x W]]), tie_refl([y x [x x [z x [x x W]]]])))))))))))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(x, x, z, [z z [z x [x x W]]]), tie_refl([x [x z z] [z z [z x [x x W]]]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y W])), tie_meet(tie_N23_x(z, x, [x y y], [y y W]), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], [y y W]), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y W]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, [y y W]), tie_refl([x [x x y] [y y W]])), tie_meet(tie_F_zxxx([y y W]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, W)), tie_meet(tie_N23_x(z, x, [x y y], W), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], W), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl(W))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, W), tie_refl([x [x x y] W])), tie_meet(tie_F_zxxx(W), tie_refl([z x [x x W]]))))))))))))), tie_F_zxxx([y y [y y W]]))))))))))))), tie_meet(tie_F_zxxx([y y [y y [x x [x x [x x [x x [x x [x x W]]]]]]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y [x x [x x [x x [x x [x x [x x W]]]]]]])), tie_meet(tie_N23_x(z, x, [x y y], [y y [x x [x x [x x [x x [x x [x x W]]]]]]]), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], [y y [x x [x x [x x [x x [x x [x x W]]]]]]]), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y [x x [x x [x x [x x [x x [x x W]]]]]]]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, [y y [x x [x x [x x [x x [x x [x x W]]]]]]]), tie_refl([x [x x y] [y y [x x [x x [x x [x x [x x [x x W]]]]]]]])), tie_meet(tie_F_zxxx([y y [x x [x x [x x [x x [x x [x x W]]]]]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [x x [x x [x x [x x [x x [x x W]]]]]])), tie_meet(tie_N23_x(z, x, [x y y], [x x [x x [x x [x x [x x [x x W]]]]]]), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], [x x [x x [x x [x x [x x [x x W]]]]]]), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([x x [x x [x x [x x [x x [x x W]]]]]]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, [x x [x x [x x [x x [x x [x x W]]]]]]), tie_refl([x [x x y] [x x [x x [x x [x x [x x [x x W]]]]]]])), tie_meet(tie_F_zxxx([x x [x x [x x [x x [x x [x x W]]]]]]), tie_refl([z x [x x [x x [x x [x x [x x [x x [x x W]]]]]]]])))))))))))))))
  (scale_x_z) at(swap_yz, scale_x_y, W)
  (scale_y_x) at(swap_xy, scale_x_y, W)
  (scale_y_z) at(cyc_xyz, scale_x_y, W)
  (scale_z_x) at(cyc_xzy, scale_x_y, W)
  (scale_z_y) at(swap_xz, scale_x_y, W)

section The square, every letter written as its fifth power

ties
  -- the square `x^6 ~ y^6` with every letter written as its fifth power: `(x^5)^6 ~ (y^5)^6` (5 square steps)
  (scale_square_x_y): W in Word : [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x W]]]]]]]]]]]]]]] ~ [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y W]]]]]]]]]]]]]]]
  -- the square `y^6 ~ z^6` with every letter written as its fifth power: `(y^5)^6 ~ (z^5)^6` (5 square steps)
  (scale_square_y_z): W in Word : [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y [y y W]]]]]]]]]]]]]]] ~ [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z W]]]]]]]]]]]]]]]
  -- the square `x^6 ~ z^6` with every letter written as its fifth power: `scale_square_x_y` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (scale_square_x_z): W in Word : [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x [x x W]]]]]]]]]]]]]]] ~ [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z [z z W]]]]]]]]]]]]]]]
proof
  (scale_square_x_y) tie_meet(tie_meet(tie_SF_x_y([x x [x x [x x [x x [x x [x x [y y [y y [y y [y y [y y [y y W]]]]]]]]]]]]), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_SF_x_y([y y [y y [y y W]]]), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_SF_x_y(W), tie_refl([x x [x x [x x W]]])))))))))))))))), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_SF_x_y([y y [y y [y y [y y [y y [y y W]]]]]]), tie_refl([x x [x x [x x [y y [y y [y y [y y [y y [y y W]]]]]]]]]))))), tie_SF_x_y([y y [y y [y y [y y [y y [y y [y y [y y [y y W]]]]]]]]]))))))
  (scale_square_y_z) tie_meet(tie_meet(tie_SF_y_z([y y [y y [y y [y y [y y [y y [z z [z z [z z [z z [z z [z z W]]]]]]]]]]]]), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_SF_y_z([z z [z z [z z W]]]), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_SF_y_z(W), tie_refl([y y [y y [y y W]]])))))))))))))))), tie_cong(tie_refl(z), tie_refl(z), tie_cong(tie_refl(z), tie_refl(z), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_SF_y_z([z z [z z [z z [z z [z z [z z W]]]]]]), tie_refl([y y [y y [y y [z z [z z [z z [z z [z z [z z W]]]]]]]]]))))), tie_SF_y_z([z z [z z [z z [z z [z z [z z [z z [z z [z z W]]]]]]]]]))))))
  (scale_square_x_z) at(swap_yz, scale_square_x_y, W)
