-- T++ 0.1
module Q6Rows
uses Q6

-- # The rows of the cube law, closed ties
--
-- Closed ties in every context (a word `W` after an even count of letters, two words `P W` after an odd one),
-- each written as a chain of cube steps and square steps. At the square law two links of the square are rules of
-- `Prelude3` and its other links theorems of `Q6`; at the pull law all are theorems of `Q6`.
--
-- * **The twist**: a cube `aaa` carries a word `u` of the place row (the nine `aab`, `aba`, `abb` with `ab` one of `xy`,
--   `yz`, `zx`, and the nine' with `ab` one of `yx`, `zy`, `xz`) across it, each letter turned by the duality in which
--   `a` is self-dual: `aaa.u ~ u'.aaa`, the nine and the nine' exchanged.
-- * **The turn** `T = xxx.yyy` moves `x` to `y`, `y` to `z`, `z` to `x`, letter by letter and on the place row; its
--   mirror `T' = yyy.xxx` moves them back.
-- * **The closings**: the square is central, `a^6.c ~ c.a^6` for each letter `a` and each other letter `c`;
--   `T.T.T ~ xxxxxx.yyyyyy.zzzzzz` by cube steps alone, `~ x^18` with the square; `T.T' ~ T'.T ~ x^12`; `T.T ~ x^6.T'`
--   and `T'.T' ~ x^6.T`.
-- * **The hub ties at count 6**: words of count 6, each tied by its chain to `x^6`, `T` or `T'`. Each tie says that
--   pair holds, and no more: no statement here says the list is a whole class.
--
-- That the three are apart is proved in the bridge (`Path3`). Which words are tied to them, and that no other
-- word is, was read on strings by the generator that found these chains, outside Lean,
-- not here.
--
-- Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.

section The twist: a cube carries a word of the place row across it, each letter turned by the cube's duality

ties
  -- `xxx.xxy ~ xxz.xxx`
  (twist_x_xxy): W in Word : [x x [x x [x y W]]] ~ [x x [z x [x x W]]]
  -- `xxx.yyz ~ zzy.xxx`
  (twist_x_yyz): W in Word : [x x [x y [y z W]]] ~ [z z [y x [x x W]]]
  -- `xxx.zzx ~ yyx.xxx`
  (twist_x_zzx): W in Word : [x x [x z [z x W]]] ~ [y y [x x [x x W]]]
  -- `xxx.xyx ~ xzx.xxx`
  (twist_x_xyx): W in Word : [x x [x x [y x W]]] ~ [x z [x x [x x W]]]
  -- `xxx.yzy ~ zyz.xxx`
  (twist_x_yzy): W in Word : [x x [x y [z y W]]] ~ [z y [z x [x x W]]]
  -- `xxx.zxz ~ yxy.xxx`
  (twist_x_zxz): W in Word : [x x [x z [x z W]]] ~ [y x [y x [x x W]]]
  -- `xxx.xyy ~ xzz.xxx`
  (twist_x_xyy): W in Word : [x x [x x [y y W]]] ~ [x z [z x [x x W]]]
  -- `xxx.yzz ~ zyy.xxx`
  (twist_x_yzz): W in Word : [x x [x y [z z W]]] ~ [z y [y x [x x W]]]
  -- `xxx.zxx ~ yxx.xxx`
  (twist_x_zxx): W in Word : [x x [x z [x x W]]] ~ [y x [x x [x x W]]]
  -- `xxx.yyx ~ zzx.xxx`: `twist_x_zzx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (twist_x_yyx): W in Word : [x x [x y [y x W]]] ~ [z z [x x [x x W]]]
  -- `xxx.zzy ~ yyz.xxx`: `twist_x_yyz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (twist_x_zzy): W in Word : [x x [x z [z y W]]] ~ [y y [z x [x x W]]]
  -- `xxx.xxz ~ xxy.xxx`: `twist_x_xxy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (twist_x_xxz): W in Word : [x x [x x [x z W]]] ~ [x x [y x [x x W]]]
  -- `xxx.yxy ~ zxz.xxx`: `twist_x_zxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (twist_x_yxy): W in Word : [x x [x y [x y W]]] ~ [z x [z x [x x W]]]
  -- `xxx.zyz ~ yzy.xxx`: `twist_x_yzy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (twist_x_zyz): W in Word : [x x [x z [y z W]]] ~ [y z [y x [x x W]]]
  -- `xxx.xzx ~ xyx.xxx`: `twist_x_xyx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (twist_x_xzx): W in Word : [x x [x x [z x W]]] ~ [x y [x x [x x W]]]
  -- `xxx.yxx ~ zxx.xxx`
  (twist_x_yxx): W in Word : [x x [x y [x x W]]] ~ [z x [x x [x x W]]]
  -- `xxx.zyy ~ yzz.xxx`: `twist_x_yzz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (twist_x_zyy): W in Word : [x x [x z [y y W]]] ~ [y z [z x [x x W]]]
  -- `xxx.xzz ~ xyy.xxx`: `twist_x_xyy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (twist_x_xzz): W in Word : [x x [x x [z z W]]] ~ [x y [y x [x x W]]]
  -- `yyy.xxy ~ zzy.yyy`: `twist_x_zzx` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
  -- one application
  (twist_y_xxy): W in Word : [y y [y x [x y W]]] ~ [z z [y y [y y W]]]
  -- `yyy.yyz ~ yyx.yyy`: `twist_x_xxy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
  -- one application
  (twist_y_yyz): W in Word : [y y [y y [y z W]]] ~ [y y [x y [y y W]]]
  -- `yyy.zzx ~ xxz.yyy`: `twist_x_yyz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
  -- one application
  (twist_y_zzx): W in Word : [y y [y z [z x W]]] ~ [x x [z y [y y W]]]
  -- `yyy.xyx ~ zyz.yyy`: `twist_x_zxz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
  -- one application
  (twist_y_xyx): W in Word : [y y [y x [y x W]]] ~ [z y [z y [y y W]]]
  -- `yyy.yzy ~ yxy.yyy`: `twist_x_xyx` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
  -- one application
  (twist_y_yzy): W in Word : [y y [y y [z y W]]] ~ [y x [y y [y y W]]]
  -- `yyy.zxz ~ xzx.yyy`: `twist_x_yzy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
  -- one application
  (twist_y_zxz): W in Word : [y y [y z [x z W]]] ~ [x z [x y [y y W]]]
  -- `yyy.xyy ~ zyy.yyy`
  (twist_y_xyy): W in Word : [y y [y x [y y W]]] ~ [z y [y y [y y W]]]
  -- `yyy.yzz ~ yxx.yyy`: `twist_x_xyy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
  -- one application
  (twist_y_yzz): W in Word : [y y [y y [z z W]]] ~ [y x [x y [y y W]]]
  -- `yyy.zxx ~ xzz.yyy`: `twist_x_yzz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`),
  -- one application
  (twist_y_zxx): W in Word : [y y [y z [x x W]]] ~ [x z [z y [y y W]]]
  -- `yyy.yyx ~ yyz.yyy`: `twist_x_xxy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (twist_y_yyx): W in Word : [y y [y y [y x W]]] ~ [y y [z y [y y W]]]
  -- `yyy.zzy ~ xxy.yyy`: `twist_x_zzx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (twist_y_zzy): W in Word : [y y [y z [z y W]]] ~ [x x [y y [y y W]]]
  -- `yyy.xxz ~ zzx.yyy`: `twist_x_yyz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (twist_y_xxz): W in Word : [y y [y x [x z W]]] ~ [z z [x y [y y W]]]
  -- `yyy.yxy ~ yzy.yyy`: `twist_x_xyx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (twist_y_yxy): W in Word : [y y [y y [x y W]]] ~ [y z [y y [y y W]]]
  -- `yyy.zyz ~ xyx.yyy`: `twist_x_zxz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (twist_y_zyz): W in Word : [y y [y z [y z W]]] ~ [x y [x y [y y W]]]
  -- `yyy.xzx ~ zxz.yyy`: `twist_x_yzy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (twist_y_xzx): W in Word : [y y [y x [z x W]]] ~ [z x [z y [y y W]]]
  -- `yyy.yxx ~ yzz.yyy`: `twist_x_xyy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (twist_y_yxx): W in Word : [y y [y y [x x W]]] ~ [y z [z y [y y W]]]
  -- `yyy.zyy ~ xyy.yyy`
  (twist_y_zyy): W in Word : [y y [y z [y y W]]] ~ [x y [y y [y y W]]]
  -- `yyy.xzz ~ zxx.yyy`: `twist_x_yzz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (twist_y_xzz): W in Word : [y y [y x [z z W]]] ~ [z x [x y [y y W]]]
  -- `zzz.xxy ~ yyx.zzz`: `twist_x_yyz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
  -- one application
  (twist_z_xxy): W in Word : [z z [z x [x y W]]] ~ [y y [x z [z z W]]]
  -- `zzz.yyz ~ xxz.zzz`: `twist_x_zzx` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
  -- one application
  (twist_z_yyz): W in Word : [z z [z y [y z W]]] ~ [x x [z z [z z W]]]
  -- `zzz.zzx ~ zzy.zzz`: `twist_x_xxy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
  -- one application
  (twist_z_zzx): W in Word : [z z [z z [z x W]]] ~ [z z [y z [z z W]]]
  -- `zzz.xyx ~ yxy.zzz`: `twist_x_yzy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
  -- one application
  (twist_z_xyx): W in Word : [z z [z x [y x W]]] ~ [y x [y z [z z W]]]
  -- `zzz.yzy ~ xzx.zzz`: `twist_x_zxz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
  -- one application
  (twist_z_yzy): W in Word : [z z [z y [z y W]]] ~ [x z [x z [z z W]]]
  -- `zzz.zxz ~ zyz.zzz`: `twist_x_xyx` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
  -- one application
  (twist_z_zxz): W in Word : [z z [z z [x z W]]] ~ [z y [z z [z z W]]]
  -- `zzz.xyy ~ yxx.zzz`: `twist_x_yzz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
  -- one application
  (twist_z_xyy): W in Word : [z z [z x [y y W]]] ~ [y x [x z [z z W]]]
  -- `zzz.yzz ~ xzz.zzz`
  (twist_z_yzz): W in Word : [z z [z y [z z W]]] ~ [x z [z z [z z W]]]
  -- `zzz.zxx ~ zyy.zzz`: `twist_x_xyy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`),
  -- one application
  (twist_z_zxx): W in Word : [z z [z z [x x W]]] ~ [z y [y z [z z W]]]
  -- `zzz.yyx ~ xxy.zzz`: `twist_x_yyz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (twist_z_yyx): W in Word : [z z [z y [y x W]]] ~ [x x [y z [z z W]]]
  -- `zzz.zzy ~ zzx.zzz`: `twist_x_xxy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (twist_z_zzy): W in Word : [z z [z z [z y W]]] ~ [z z [x z [z z W]]]
  -- `zzz.xxz ~ yyz.zzz`: `twist_x_zzx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (twist_z_xxz): W in Word : [z z [z x [x z W]]] ~ [y y [z z [z z W]]]
  -- `zzz.yxy ~ xyx.zzz`: `twist_x_yzy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (twist_z_yxy): W in Word : [z z [z y [x y W]]] ~ [x y [x z [z z W]]]
  -- `zzz.zyz ~ zxz.zzz`: `twist_x_xyx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (twist_z_zyz): W in Word : [z z [z z [y z W]]] ~ [z x [z z [z z W]]]
  -- `zzz.xzx ~ yzy.zzz`: `twist_x_zxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (twist_z_xzx): W in Word : [z z [z x [z x W]]] ~ [y z [y z [z z W]]]
  -- `zzz.yxx ~ xyy.zzz`: `twist_x_yzz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (twist_z_yxx): W in Word : [z z [z y [x x W]]] ~ [x y [y z [z z W]]]
  -- `zzz.zyy ~ zxx.zzz`: `twist_x_xyy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (twist_z_zyy): W in Word : [z z [z z [y y W]]] ~ [z x [x z [z z W]]]
  -- `zzz.xzz ~ yzz.zzz`
  (twist_z_xzz): W in Word : [z z [z x [z z W]]] ~ [y z [z z [z z W]]]
proof
  (twist_x_xxy) tie_push(tie_F_xxxy(_))
  (twist_x_yyz) tie_meet(tie_F_zxxx([y z W]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, z, W)), tie_meet(tie_N23_x(z, x, [x y z], W), tie_meet(tie_meet(tie_N23_x(z, z, [x x z], W), tie_cong(tie_refl(z), tie_F_zxxx(z), tie_refl(W))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, z, W), tie_refl([x [x x z] W])), tie_meet(tie_F_yxxx(W), tie_refl([y x [x x W]]))))))))
  (twist_x_zzx) tie_meet(tie_F_yxxx([z x W]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, x, W)), tie_meet(tie_N23_x(y, x, [x z x], W), tie_meet(tie_meet(tie_N23_x(y, y, [x x x], W), tie_cong(tie_refl(y), tie_F_yxxx(x), tie_refl(W))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, x, W))))))
  (twist_x_xyx) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(x, x, x, W)), tie_meet(tie_N23_x(x, x, [x y x], W), tie_meet(tie_meet(tie_N23_x(x, z, [x x x], W), tie_cong(tie_refl(x), tie_F_zxxx(x), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(z), tie_N23_x(x, x, x, W)))))
  (twist_x_yzy) tie_meet(tie_F_zxxx([z y W]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_z(x, x, y, W)), tie_meet(tie_N23_x(z, x, [x z y], W), tie_meet(tie_meet(tie_N23_x(z, y, [x x y], W), tie_cong(tie_refl(z), tie_F_yxxx(y), tie_refl(W))), tie_cong(tie_refl(z), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, y, W), tie_refl([x [x x y] W])), tie_meet(tie_F_zxxx(W), tie_refl([z x [x x W]]))))))))
  (twist_x_zxz) tie_meet(tie_F_yxxx([x z W]), tie_cong(tie_refl(y), tie_refl(x), tie_meet(tie_F_yxxx(W), tie_refl([y x [x x W]]))))
  (twist_x_xyy) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(x, x, y, W)), tie_meet(tie_N23_x(x, x, [x y y], W), tie_meet(tie_meet(tie_N23_x(x, z, [x x y], W), tie_cong(tie_refl(x), tie_F_zxxx(y), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, W), tie_refl([x [x x y] W])), tie_meet(tie_F_zxxx(W), tie_refl([z x [x x W]])))))))
  (twist_x_yzz) tie_meet(tie_F_zxxx([z z W]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_z(x, x, z, W)), tie_meet(tie_N23_x(z, x, [x z z], W), tie_meet(tie_meet(tie_N23_x(z, y, [x x z], W), tie_cong(tie_refl(z), tie_F_yxxx(z), tie_refl(W))), tie_cong(tie_refl(z), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, W), tie_refl([x [x x z] W])), tie_meet(tie_F_yxxx(W), tie_refl([y x [x x W]]))))))))
  (twist_x_zxx) tie_F_xxxz(_)
  (twist_x_yyx) at(swap_yz, twist_x_zzx, W)
  (twist_x_zzy) at(swap_yz, twist_x_yyz, W)
  (twist_x_xxz) at(swap_yz, twist_x_xxy, W)
  (twist_x_yxy) at(swap_yz, twist_x_zxz, W)
  (twist_x_zyz) at(swap_yz, twist_x_yzy, W)
  (twist_x_xzx) at(swap_yz, twist_x_xyx, W)
  (twist_x_yxx) tie_F_xxxy(_)
  (twist_x_zyy) at(swap_yz, twist_x_yzz, W)
  (twist_x_xzz) at(swap_yz, twist_x_xyy, W)
  (twist_y_xxy) at(cyc_xyz, twist_x_zzx, W)
  (twist_y_yyz) at(cyc_xyz, twist_x_xxy, W)
  (twist_y_zzx) at(cyc_xyz, twist_x_yyz, W)
  (twist_y_xyx) at(cyc_xyz, twist_x_zxz, W)
  (twist_y_yzy) at(cyc_xyz, twist_x_xyx, W)
  (twist_y_zxz) at(cyc_xyz, twist_x_yzy, W)
  (twist_y_xyy) tie_F_yyyx(_)
  (twist_y_yzz) at(cyc_xyz, twist_x_xyy, W)
  (twist_y_zxx) at(cyc_xyz, twist_x_yzz, W)
  (twist_y_yyx) at(swap_xy, twist_x_xxy, W)
  (twist_y_zzy) at(swap_xy, twist_x_zzx, W)
  (twist_y_xxz) at(swap_xy, twist_x_yyz, W)
  (twist_y_yxy) at(swap_xy, twist_x_xyx, W)
  (twist_y_zyz) at(swap_xy, twist_x_zxz, W)
  (twist_y_xzx) at(swap_xy, twist_x_yzy, W)
  (twist_y_yxx) at(swap_xy, twist_x_xyy, W)
  (twist_y_zyy) tie_F_yyyz(_)
  (twist_y_xzz) at(swap_xy, twist_x_yzz, W)
  (twist_z_xxy) at(cyc_xzy, twist_x_yyz, W)
  (twist_z_yyz) at(cyc_xzy, twist_x_zzx, W)
  (twist_z_zzx) at(cyc_xzy, twist_x_xxy, W)
  (twist_z_xyx) at(cyc_xzy, twist_x_yzy, W)
  (twist_z_yzy) at(cyc_xzy, twist_x_zxz, W)
  (twist_z_zxz) at(cyc_xzy, twist_x_xyx, W)
  (twist_z_xyy) at(cyc_xzy, twist_x_yzz, W)
  (twist_z_yzz) tie_F_zzzy(_)
  (twist_z_zxx) at(cyc_xzy, twist_x_xyy, W)
  (twist_z_yyx) at(swap_xz, twist_x_yyz, W)
  (twist_z_zzy) at(swap_xz, twist_x_xxy, W)
  (twist_z_xxz) at(swap_xz, twist_x_zzx, W)
  (twist_z_yxy) at(swap_xz, twist_x_yzy, W)
  (twist_z_zyz) at(swap_xz, twist_x_xyx, W)
  (twist_z_xzx) at(swap_xz, twist_x_zxz, W)
  (twist_z_yxx) at(swap_xz, twist_x_yzz, W)
  (twist_z_zyy) at(swap_xz, twist_x_xyy, W)
  (twist_z_xzz) tie_F_zzzx(_)

section The turn `T = xxx.yyy` and its mirror `T' = yyy.xxx`

ties
  -- the turn moves `x` to `y`: `T.x ~ y.T`
  (turn_T_x): P, W in Word : [x x [x y [y y [x P W]]]] ~ [y x [x x [y y [y P W]]]]
  -- the turn moves `y` to `z`: `T.y ~ z.T`
  (turn_T_y): P, W in Word : [x x [x y [y y [y P W]]]] ~ [z x [x x [y y [y P W]]]]
  -- the turn moves `z` to `x`: `T.z ~ x.T`
  (turn_T_z): P, W in Word : [x x [x y [y y [z P W]]]] ~ [x x [x x [y y [y P W]]]]
  -- the mirror turn moves `x` to `z`: `T'.x ~ z.T'`
  (turn_T'_x): P, W in Word : [y y [y x [x x [x P W]]]] ~ [z y [y y [x x [x P W]]]]
  -- the mirror turn moves `y` to `x`: `turn_T_x` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_y): P, W in Word : [y y [y x [x x [y P W]]]] ~ [x y [y y [x x [x P W]]]]
  -- the mirror turn moves `z` to `y`: `turn_T_z` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_z): P, W in Word : [y y [y x [x x [z P W]]]] ~ [y y [y y [x x [x P W]]]]
  -- on the place row: `T.xxy ~ yyz.T`
  (turn_T_xxy): P, W in Word : [x x [x y [y y [x x [y P W]]]]] ~ [y y [z x [x x [y y [y P W]]]]]
  -- on the place row: `T.yyz ~ zzx.T`
  (turn_T_yyz): P, W in Word : [x x [x y [y y [y y [z P W]]]]] ~ [z z [x x [x x [y y [y P W]]]]]
  -- on the place row: `T.zzx ~ xxy.T`
  (turn_T_zzx): P, W in Word : [x x [x y [y y [z z [x P W]]]]] ~ [x x [y x [x x [y y [y P W]]]]]
  -- on the place row: `T.xyx ~ yzy.T`
  (turn_T_xyx): P, W in Word : [x x [x y [y y [x y [x P W]]]]] ~ [y z [y x [x x [y y [y P W]]]]]
  -- on the place row: `T.yzy ~ zxz.T`
  (turn_T_yzy): P, W in Word : [x x [x y [y y [y z [y P W]]]]] ~ [z x [z x [x x [y y [y P W]]]]]
  -- on the place row: `T.zxz ~ xyx.T`
  (turn_T_zxz): P, W in Word : [x x [x y [y y [z x [z P W]]]]] ~ [x y [x x [x x [y y [y P W]]]]]
  -- on the place row: `T.xyy ~ yzz.T`
  (turn_T_xyy): P, W in Word : [x x [x y [y y [x y [y P W]]]]] ~ [y z [z x [x x [y y [y P W]]]]]
  -- on the place row: `T.yzz ~ zxx.T`
  (turn_T_yzz): P, W in Word : [x x [x y [y y [y z [z P W]]]]] ~ [z x [x x [x x [y y [y P W]]]]]
  -- on the place row: `T.zxx ~ xyy.T`
  (turn_T_zxx): P, W in Word : [x x [x y [y y [z x [x P W]]]]] ~ [x y [y x [x x [y y [y P W]]]]]
  -- on the place row: `T.yyx ~ zzy.T`
  (turn_T_yyx): P, W in Word : [x x [x y [y y [y y [x P W]]]]] ~ [z z [y x [x x [y y [y P W]]]]]
  -- on the place row: `T.zzy ~ xxz.T`
  (turn_T_zzy): P, W in Word : [x x [x y [y y [z z [y P W]]]]] ~ [x x [z x [x x [y y [y P W]]]]]
  -- on the place row: `T.xxz ~ yyx.T`
  (turn_T_xxz): P, W in Word : [x x [x y [y y [x x [z P W]]]]] ~ [y y [x x [x x [y y [y P W]]]]]
  -- on the place row: `T.yxy ~ zyz.T`
  (turn_T_yxy): P, W in Word : [x x [x y [y y [y x [y P W]]]]] ~ [z y [z x [x x [y y [y P W]]]]]
  -- on the place row: `T.zyz ~ xzx.T`
  (turn_T_zyz): P, W in Word : [x x [x y [y y [z y [z P W]]]]] ~ [x z [x x [x x [y y [y P W]]]]]
  -- on the place row: `T.xzx ~ yxy.T`
  (turn_T_xzx): P, W in Word : [x x [x y [y y [x z [x P W]]]]] ~ [y x [y x [x x [y y [y P W]]]]]
  -- on the place row: `T.yxx ~ zyy.T`
  (turn_T_yxx): P, W in Word : [x x [x y [y y [y x [x P W]]]]] ~ [z y [y x [x x [y y [y P W]]]]]
  -- on the place row: `T.zyy ~ xzz.T`
  (turn_T_zyy): P, W in Word : [x x [x y [y y [z y [y P W]]]]] ~ [x z [z x [x x [y y [y P W]]]]]
  -- on the place row: `T.xzz ~ yxx.T`
  (turn_T_xzz): P, W in Word : [x x [x y [y y [x z [z P W]]]]] ~ [y x [x x [x x [y y [y P W]]]]]
proof
  (turn_T_x) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y x P], W), tie_meet(tie_meet(tie_N23_y(x, z, [y y P], W), tie_cong(tie_refl(x), tie_F_zyyy(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(y, y, P, W)))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(y, y, P, W)))), tie_meet(tie_F_yxxx([y y [y P W]]), tie_refl([y x [x x [y y [y P W]]]])))
  (turn_T_y) tie_F_xxxy(_)
  (turn_T_z) tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, P, W)), tie_meet(tie_N23_y(x, y, [y z P], W), tie_meet(tie_meet(tie_N23_y(x, x, [y y P], W), tie_cong(tie_refl(x), tie_F_xyyy(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(y, y, P, W))))))
  (turn_T'_x) tie_F_yyyx(_)
  (turn_T'_y) at(swap_xy, turn_T_x, P, W)
  (turn_T'_z) at(swap_xy, turn_T_z, P, W)
  (turn_T_xxy) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y x x], [y P W]), tie_meet(tie_meet(tie_N23_y(x, z, [y y x], [y P W]), tie_cong(tie_refl(x), tie_F_zyyy(x), tie_refl([y P W]))), tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_N23_y(y, y, x, [y P W]), tie_refl([y [y y x] [y P W]])), tie_meet(tie_F_zyyy([y P W]), tie_refl([z y [y y [y P W]]])))))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(y, y, x, [y P W])))), tie_meet(tie_F_yxxx([z y [y y [y P W]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, y, [y y [y P W]])), tie_meet(tie_N23_x(y, x, [x z y], [y y [y P W]]), tie_meet(tie_meet(tie_N23_x(y, y, [x x y], [y y [y P W]]), tie_cong(tie_refl(y), tie_F_yxxx(y), tie_refl([y y [y P W]]))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, y, [y y [y P W]]), tie_refl([x [x x y] [y y [y P W]]])), tie_meet(tie_F_zxxx([y y [y P W]]), tie_refl([z x [x x [y y [y P W]]]])))))))))
  (turn_T_yyz) tie_meet(tie_F_zxxx([y y [y y [z P W]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y [z P W]])), tie_meet(tie_N23_x(z, x, [x y y], [y y [z P W]]), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], [y y [z P W]]), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y [z P W]]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, [y y [z P W]]), tie_refl([x [x x y] [y y [z P W]]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, P, W)), tie_meet(tie_N23_y(x, y, [y z P], W), tie_meet(tie_meet(tie_N23_y(x, x, [y y P], W), tie_cong(tie_refl(x), tie_F_xyyy(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(y, y, P, W))))))))))))
  (turn_T_zzx) tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, [x P W])), tie_meet(tie_N23_y(x, y, [y z z], [x P W]), tie_meet(tie_meet(tie_N23_y(x, x, [y y z], [x P W]), tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl([x P W]))), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_F_xyyy([x P W]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(y, y, P, W)), tie_meet(tie_N23_y(x, y, [y x P], W), tie_meet(tie_meet(tie_N23_y(x, z, [y y P], W), tie_cong(tie_refl(x), tie_F_zyyy(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(y, y, P, W)))))), tie_meet(tie_N23_y(y, y, z, [x P W]), tie_refl([y [y y z] [x P W]])))), tie_meet(tie_F_yxxx([y y [y P W]]), tie_refl([y x [x x [y y [y P W]]]])))))))
  (turn_T_xyx) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y x [y x P]], W), tie_meet(tie_cong(tie_refl(x), tie_F_zyyy([y x P]), tie_refl(W)), tie_N23_y(x, z, [y y [y x P]], W))), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_x(y, y, [y x P], W), tie_refl([y [y x [y x P]] W])), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, y, P, W)))))), tie_meet(tie_F_yxxx([y [y y [y x P]] W]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_y(x, x, [y y [y x P]], W)), tie_meet(tie_N23_x(y, x, [x y [y y [y x P]]], W), tie_meet(tie_meet(tie_N23_x(y, z, [x x [y y [y x P]]], W), tie_cong(tie_refl(y), tie_F_zxxx([y y [y x P]]), tie_refl(W))), tie_cong(tie_refl(y), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, [y y [y x P]], W), tie_refl([x [x x [y y [y x P]]] W])), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(y, y, P, W)), tie_meet(tie_N23_y(x, z, [y y P], W), tie_cong(tie_refl(x), tie_F_zyyy(P), tie_refl(W))))), tie_meet(tie_F_yxxx([y y [y P W]]), tie_refl([y x [x x [y y [y P W]]]]))))))))))
  (turn_T_yzy) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(y), tie_F_xyyy([y P W]))), tie_meet(tie_F_zxxx([x y [y y [y P W]]]), tie_cong(tie_refl(z), tie_refl(x), tie_meet(tie_F_zxxx([y y [y P W]]), tie_refl([z x [x x [y y [y P W]]]])))))
  (turn_T_zxz) tie_meet(tie_N23_x(x, x, y, [y y [z x [z P W]]]), tie_meet(tie_N12_x(x, x, y, [y y [z x [z P W]]]), tie_meet(tie_cong(tie_refl([x x x]), tie_refl(y), tie_N23_z(y, y, x, [z P W])), tie_meet(tie_N23_y([x x x], y, [y z x], [z P W]), tie_meet(tie_meet(tie_N23_y([x x x], x, [y y x], [z P W]), tie_cong(tie_refl([x x x]), tie_F_xyyy(x), tie_refl([z P W]))), tie_meet(tie_cong(tie_refl([x x x]), tie_refl(x), tie_meet(tie_meet(tie_F_zyyy([z P W]), tie_meet(tie_cong(tie_refl(z), tie_refl(y), tie_N23_z(y, y, P, W)), tie_meet(tie_N23_y(z, y, [y z P], W), tie_meet(tie_cong(tie_refl(z), tie_F_xyyy(P), tie_refl(W)), tie_N23_y(z, x, [y y P], W))))), tie_meet(tie_N23_y(y, y, x, [z P W]), tie_refl([y [y y x] [z P W]])))), tie_meet(tie_meet(tie_N12_x(x, x, [x z x], [y [y y P] W]), tie_N23_z([x x x], x, x, [y [y y P] W])), tie_meet(tie_meet(tie_N23_x(x, y, [x x x], [y y [y P W]]), tie_cong(tie_refl(x), tie_F_yxxx(x), tie_meet(tie_N23_y(y, y, P, W), tie_refl([y [y y P] W])))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(x, x, x, [y y [y P W]]))))))))))
  (turn_T_xyy) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y x y], [y P W]), tie_meet(tie_meet(tie_N23_y(x, z, [y y y], [y P W]), tie_cong(tie_refl(x), tie_F_zyyy(y), tie_refl([y P W]))), tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(y, y, y, [y P W])))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(y, y, y, [y P W])))), tie_meet(tie_F_yxxx([y y [y y [y P W]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_y(x, x, y, [y y [y P W]])), tie_meet(tie_N23_x(y, x, [x y y], [y y [y P W]]), tie_meet(tie_meet(tie_N23_x(y, z, [x x y], [y y [y P W]]), tie_cong(tie_refl(y), tie_F_zxxx(y), tie_refl([y y [y P W]]))), tie_cong(tie_refl(y), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, [y y [y P W]]), tie_refl([x [x x y] [y y [y P W]]])), tie_meet(tie_F_zxxx([y y [y P W]]), tie_refl([z x [x x [y y [y P W]]]])))))))))
  (turn_T_yzz) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(y), tie_F_xyyy([z P W]))), tie_meet(tie_F_zxxx([x y [y y [z P W]]]), tie_cong(tie_refl(z), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, P, W)), tie_meet(tie_N23_y(x, y, [y z P], W), tie_meet(tie_meet(tie_N23_y(x, x, [y y P], W), tie_cong(tie_refl(x), tie_F_xyyy(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(y, y, P, W)))))))))
  (turn_T_zxx) tie_meet(tie_N23_x(x, x, y, [y y [z x [x P W]]]), tie_meet(tie_N12_x(x, x, y, [y y [z x [x P W]]]), tie_meet(tie_cong(tie_refl([x x x]), tie_refl(y), tie_N23_z(y, y, x, [x P W])), tie_meet(tie_N23_y([x x x], y, [y z x], [x P W]), tie_meet(tie_meet(tie_N23_y([x x x], x, [y y x], [x P W]), tie_cong(tie_refl([x x x]), tie_F_xyyy(x), tie_refl([x P W]))), tie_meet(tie_cong(tie_refl([x x x]), tie_refl(x), tie_meet(tie_meet(tie_F_zyyy([x P W]), tie_meet(tie_cong(tie_refl(z), tie_refl(y), tie_N23_x(y, y, P, W)), tie_meet(tie_N23_y(z, y, [y x P], W), tie_refl([z [y y [y x P]] W])))), tie_meet(tie_N23_y(y, y, x, [x P W]), tie_refl([y [y y x] [x P W]])))), tie_meet(tie_meet(tie_N12_x(x, x, [x z [y y [y x P]]], W), tie_N23_z([x x x], x, [y y [y x P]], W)), tie_meet(tie_meet(tie_N23_x(x, y, [x x [y y [y x P]]], W), tie_cong(tie_refl(x), tie_F_yxxx([y y [y x P]]), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, [y y [y x P]], W), tie_refl([x [x x [y y [y x P]]] W])), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(y, y, P, W)), tie_meet(tie_N23_y(x, z, [y y P], W), tie_cong(tie_refl(x), tie_F_zyyy(P), tie_refl(W))))), tie_meet(tie_F_yxxx([y y [y P W]]), tie_refl([y x [x x [y y [y P W]]]])))))))))))))
  (turn_T_yyx) tie_meet(tie_F_zxxx([y y [y y [x P W]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, x, z, [y y [y P W]]), tie_refl([x [x y z] [y y [y P W]]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, [y x P], W), tie_meet(tie_meet(tie_N23_y(y, z, [y y P], W), tie_cong(tie_refl(y), tie_F_zyyy(P), tie_refl(W))), tie_cong(tie_refl(y), tie_refl(z), tie_N23_y(y, y, P, W)))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(y, y, P, W)))))), tie_meet(tie_N23_x(z, x, [x y z], [y y [y P W]]), tie_meet(tie_meet(tie_N23_x(z, z, [x x z], [y y [y P W]]), tie_cong(tie_refl(z), tie_F_zxxx(z), tie_refl([y y [y P W]]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, z, [y y [y P W]]), tie_refl([x [x x z] [y y [y P W]]])), tie_meet(tie_F_yxxx([y y [y P W]]), tie_refl([y x [x x [y y [y P W]]]]))))))))
  (turn_T_zzy) tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, [y P W])), tie_meet(tie_N23_y(x, y, [y z z], [y P W]), tie_meet(tie_meet(tie_N23_y(x, x, [y y z], [y P W]), tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl([y P W]))), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_F_xyyy([y P W]), tie_refl([x y [y y [y P W]]])), tie_meet(tie_N23_y(y, y, z, [y P W]), tie_refl([y [y y z] [y P W]])))), tie_meet(tie_F_zxxx([y y [y P W]]), tie_refl([z x [x x [y y [y P W]]]])))))))
  (turn_T_xxz) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y x x], [z P W]), tie_meet(tie_meet(tie_N23_y(x, z, [y y x], [z P W]), tie_cong(tie_refl(x), tie_F_zyyy(x), tie_refl([z P W]))), tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_N23_y(y, y, x, [z P W]), tie_refl([y [y y x] [z P W]])), tie_meet(tie_F_zyyy([z P W]), tie_meet(tie_cong(tie_refl(z), tie_refl(y), tie_N23_z(y, y, P, W)), tie_meet(tie_N23_y(z, y, [y z P], W), tie_refl([z [y y [y z P]] W])))))))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(y, y, x, [z P W])))), tie_meet(tie_F_yxxx([z [y y [y z P]] W]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_meet(tie_meet(tie_N23_z(x, x, x, [y [y y P] W]), tie_refl([x [x z x] [y [y y P] W]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_N23_y(z, x, [y y P], W), tie_cong(tie_refl(z), tie_F_xyyy(P), tie_refl(W)))))), tie_meet(tie_N23_x(y, x, [x z x], [y [y y P] W]), tie_meet(tie_meet(tie_N23_x(y, y, [x x x], [y y [y P W]]), tie_cong(tie_refl(y), tie_F_yxxx(x), tie_meet(tie_N23_y(y, y, P, W), tie_refl([y [y y P] W])))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, x, [y y [y P W]])))))))
  (turn_T_yxy) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(y), tie_F_zyyy([y P W]))), tie_meet(tie_F_zxxx([z y [y y [y P W]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_z(x, x, y, [y y [y P W]])), tie_meet(tie_N23_x(z, x, [x z y], [y y [y P W]]), tie_meet(tie_meet(tie_N23_x(z, y, [x x y], [y y [y P W]]), tie_cong(tie_refl(z), tie_F_yxxx(y), tie_refl([y y [y P W]]))), tie_cong(tie_refl(z), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, y, [y y [y P W]]), tie_refl([x [x x y] [y y [y P W]]])), tie_meet(tie_F_zxxx([y y [y P W]]), tie_refl([z x [x x [y y [y P W]]]])))))))))
  (turn_T_zyz) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y z [y z P]], W), tie_refl([x [y y [y z [y z P]]] W])), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_z(y, y, [y z P], W), tie_refl([y [y z [y z P]] W])), tie_cong(tie_refl(y), tie_refl(y), tie_N23_z(z, y, P, W)))))), tie_meet(tie_N23_x(x, x, [y y [y z [y z P]]], W), tie_meet(tie_meet(tie_N23_x(x, z, [x x [y y [y z P]]], W), tie_cong(tie_refl(x), tie_meet(tie_meet(tie_F_zxxx([y y [y z P]]), tie_refl([z x [x x [y y [y z P]]]])), tie_cong(tie_refl(x), tie_refl(x), tie_F_xyyy([y z P]))), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, [y y [y z P]], W), tie_refl([x [x x [y y [y z P]]] W])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, x, [y y P], W), tie_cong(tie_refl(x), tie_F_xyyy(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(y, y, P, W)))))))))
  (turn_T_xzx) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y x z], [x P W]), tie_meet(tie_meet(tie_N23_y(x, z, [y y z], [x P W]), tie_cong(tie_refl(x), tie_F_zyyy(z), tie_refl([x P W]))), tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_N23_y(y, y, z, [x P W]), tie_refl([y [y y z] [x P W]])), tie_meet(tie_F_xyyy([x P W]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(y, y, P, W)), tie_meet(tie_N23_y(x, y, [y x P], W), tie_meet(tie_meet(tie_N23_y(x, z, [y y P], W), tie_cong(tie_refl(x), tie_F_zyyy(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(y, y, P, W)))))))))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(y, y, z, [x P W])))), tie_meet(tie_F_yxxx([x z [y y [y P W]]]), tie_cong(tie_refl(y), tie_refl(x), tie_meet(tie_F_yxxx([y y [y P W]]), tie_refl([y x [x x [y y [y P W]]]])))))
  (turn_T_yxx) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(y), tie_F_zyyy([x P W]))), tie_meet(tie_F_zxxx([z y [y y [x P W]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_z(x, x, y, [y y [x P W]])), tie_meet(tie_N23_x(z, x, [x z y], [y y [x P W]]), tie_meet(tie_meet(tie_N23_x(z, y, [x x y], [y y [x P W]]), tie_cong(tie_refl(z), tie_F_yxxx(y), tie_refl([y y [x P W]]))), tie_cong(tie_refl(z), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, y, [y y [x P W]]), tie_refl([x [x x y] [y y [x P W]]])), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y x P], W), tie_meet(tie_meet(tie_N23_y(x, z, [y y P], W), tie_cong(tie_refl(x), tie_F_zyyy(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(y, y, P, W)))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(y, y, P, W)))), tie_meet(tie_F_yxxx([y y [y P W]]), tie_refl([y x [x x [y y [y P W]]]]))))))))))
  (turn_T_zyy) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y z y], [y P W]), tie_refl([x [y y [y z y]] [y P W]])), tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, y, [y P W])))), tie_meet(tie_N23_x(x, x, [y y [y z y]], [y P W]), tie_meet(tie_meet(tie_N23_x(x, z, [x x [y y y]], [y P W]), tie_cong(tie_refl(x), tie_meet(tie_meet(tie_F_zxxx([y y y]), tie_refl([z x [x x [y y y]]])), tie_cong(tie_refl(x), tie_refl(x), tie_F_xyyy(y))), tie_refl([y P W]))), tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(x, y, y, [y P W])), tie_meet(tie_N23_x(x, x, [y y y], [y P W]), tie_refl([x [x x [y y y]] [y P W]]))), tie_meet(tie_F_zxxx([y y [y P W]]), tie_refl([z x [x x [y y [y P W]]]])))))))
  (turn_T_xzz) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y x z], [z P W]), tie_meet(tie_meet(tie_N23_y(x, z, [y y z], [z P W]), tie_cong(tie_refl(x), tie_F_zyyy(z), tie_refl([z P W]))), tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_N23_y(y, y, z, [z P W]), tie_refl([y [y y z] [z P W]])), tie_meet(tie_F_xyyy([z P W]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, P, W)), tie_meet(tie_N23_y(x, y, [y z P], W), tie_meet(tie_meet(tie_N23_y(x, x, [y y P], W), tie_cong(tie_refl(x), tie_F_xyyy(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(y, y, P, W)))))))))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(y, y, z, [z P W])))), tie_meet(tie_F_yxxx([x x [y y [y P W]]]), tie_refl([y x [x x [x x [y y [y P W]]]]])))

section The closings at the centre

ties
  -- the square is central: `xxxxxx.y ~ y.xxxxxx`
  (square_central_y): P, W in Word : [x x [x x [x x [y P W]]]] ~ [y x [x x [x x [x P W]]]]
  -- the square is central: `square_central_y` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
  -- application
  (square_central_z): P, W in Word : [x x [x x [x x [z P W]]]] ~ [z x [x x [x x [x P W]]]]
  -- and so is the square of `y`: `square_central_y` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (square_y_central_x): P, W in Word : [y y [y y [y y [x P W]]]] ~ [x y [y y [y y [y P W]]]]
  -- and so is the square of `y`: `square_central_y` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`,
  -- `z` as `x`), one application
  (square_y_central_z): P, W in Word : [y y [y y [y y [z P W]]]] ~ [z y [y y [y y [y P W]]]]
  -- and so is the square of `z`: `square_central_y` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`,
  -- `z` as `y`), one application
  (square_z_central_x): P, W in Word : [z z [z z [z z [x P W]]]] ~ [x z [z z [z z [z P W]]]]
  -- and so is the square of `z`: `square_central_y` read at the relabelling `swap_xz` (`x` and `z` exchanged), one
  -- application
  (square_z_central_y): P, W in Word : [z z [z z [z z [y P W]]]] ~ [y z [z z [z z [z P W]]]]
  -- three turns are the three squares, by cube steps alone: `T.T.T ~ xxxxxx.yyyyyy.zzzzzz`
  (turn_cubed): W in Word : [x x [x y [y y [x x [x y [y y [x x [x y [y y W]]]]]]]]] ~ [x x [x x [x x [y y [y y [y y [z z [z z [z z W]]]]]]]]]
  -- and the cube of the square: `T.T.T ~ x^18`
  (turn_cubed_P): W in Word : [x x [x y [y y [x x [x y [y y [x x [x y [y y W]]]]]]]]] ~ [x x [x x [x x [x x [x x [x x [x x [x x [x x W]]]]]]]]]
  -- the turn and its mirror close at the square of the centre: `T.T' ~ x^12`
  (loop_TT'): W in Word : [x x [x y [y y [y y [y x [x x W]]]]]] ~ [x x [x x [x x [x x [x x [x x W]]]]]]
  -- in either order: `T'.T ~ x^12`
  (loop_T'T): W in Word : [y y [y x [x x [x x [x y [y y W]]]]]] ~ [x x [x x [x x [x x [x x [x x W]]]]]]
  -- two turns are the centre and the mirror turn: `T.T ~ x^6.T'`
  (loop_TT): W in Word : [x x [x y [y y [x x [x y [y y W]]]]]] ~ [x x [x x [x x [y y [y x [x x W]]]]]]
  -- and `T'.T' ~ x^6.T`
  (loop_T'T'): W in Word : [y y [y x [x x [y y [y x [x x W]]]]]] ~ [x x [x x [x x [x x [x y [y y W]]]]]]
  -- `y^12 ~ x^12`, two squares
  (tie_S12_y): W in Word : [y y [y y [y y [y y [y y [y y W]]]]]] ~ [x x [x x [x x [x x [x x [x x W]]]]]]
  -- `z^12 ~ x^12`, two squares: `tie_S12_y` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
  -- application
  (tie_S12_z): W in Word : [z z [z z [z z [z z [z z [z z W]]]]]] ~ [x x [x x [x x [x x [x x [x x W]]]]]]
proof
  (square_central_y) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_x(x, x, [x y P], W), tie_meet(tie_meet(tie_N23_x(x, z, [x x P], W), tie_cong(tie_refl(x), tie_F_zxxx(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(z), tie_N23_x(x, x, P, W)))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(x, x, P, W)))), tie_meet(tie_F_yxxx([x x [x P W]]), tie_refl([y x [x x [x x [x P W]]]])))
  (square_central_z) at(swap_yz, square_central_y, P, W)
  (square_y_central_x) at(swap_xy, square_central_y, P, W)
  (square_y_central_z) at(cyc_xyz, square_central_y, P, W)
  (square_z_central_x) at(cyc_xzy, square_central_y, P, W)
  (square_z_central_y) at(swap_xz, square_central_y, P, W)
  (turn_cubed) tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_F_yxxx([z y [y y [x x [x y [y y W]]]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, y, [y y [x x [x y [y y W]]]])), tie_meet(tie_N23_x(y, x, [x z y], [y y [x x [x y [y y W]]]]), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(y), tie_refl([y y [x x [x y [y y W]]]])), tie_N23_x(y, y, [x x y], [y y [x x [x y [y y W]]]]))))), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_meet(tie_N23_y(x, y, [y x x], [x x [y y [y z W]]]), tie_meet(tie_cong(tie_refl(x), tie_F_zyyy(x), tie_refl([x x [y y [y z W]]])), tie_N23_y(x, z, [y y x], [x x [y y [y z W]]]))), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_x(y, y, x, [x x [y y [y z W]]]), tie_refl([y [y x x] [x x [y y [y z W]]]])), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(y, y, z, W)), tie_meet(tie_meet(tie_N23_y(x, y, [y z z], W), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl(W)), tie_N23_y(x, x, [y y z], W))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, W))))))))), tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_N23_y(y, y, x, [x x [y y [y z W]]]), tie_refl([y [y y x] [x x [y y [y z W]]]])), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_F_xyyy(W)))), tie_meet(tie_F_zyyy([x x [x y [y y W]]]), tie_refl([z y [y y [x x [x y [y y W]]]]]))))))), tie_meet(tie_N23_x(x, x, y, [y y [x x [x y [y y [z z W]]]]]), tie_refl([x [x x y] [y y [x x [x y [y y [z z W]]]]]])))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, y, [y y [x x [x y [y y W]]]])))), tie_meet(tie_meet(tie_N23_x(x, x, [x z y], [y y [x x [x y [y y [z z W]]]]]), tie_meet(tie_cong(tie_refl(x), tie_F_yxxx(y), tie_refl([y y [x x [x y [y y [z z W]]]]])), tie_N23_x(x, y, [x x y], [y y [x x [x y [y y [z z W]]]]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(x, x, y, [y y [x x [x y [y y [z z W]]]]]), tie_refl([x [x z y] [y y [x x [x y [y y [z z W]]]]]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_F_zyyy([x x [x y [y y [z z W]]]]), tie_refl([z y [y y [x x [x y [y y [z z W]]]]]])), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_meet(tie_meet(tie_meet(tie_F_xyyy([z z [z z W]]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, [z z W])), tie_meet(tie_N23_y(x, y, [y z z], [z z W]), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl([z z W])), tie_N23_y(x, x, [y y z], [z z W]))))), tie_meet(tie_N23_y(y, y, z, [z z [z z W]]), tie_refl([y [y y z] [z z [z z W]]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, z, [z z W]), tie_refl([y [y y z] [z z W]])), tie_meet(tie_F_xyyy([z z W]), tie_refl([x y [y y [z z W]]])))))), tie_meet(tie_meet(tie_N23_y(y, y, [y z z], [z z [z z W]]), tie_meet(tie_cong(tie_refl(y), tie_F_xyyy(z), tie_refl([z z [z z W]])), tie_N23_y(y, x, [y y z], [z z [z z W]]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_z(y, y, z, [z z [z z W]]))))))))))))
  (turn_cubed_P) tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_F_yxxx([z y [y y [x x [x y [y y W]]]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, y, [y y [x x [x y [y y W]]]])), tie_meet(tie_N23_x(y, x, [x z y], [y y [x x [x y [y y W]]]]), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(y), tie_refl([y y [x x [x y [y y W]]]])), tie_N23_x(y, y, [x x y], [y y [x x [x y [y y W]]]]))))), tie_meet(tie_N23_x(x, x, z, [z y [y y [x x [x y [y y W]]]]]), tie_refl([x [x x z] [z y [y y [x x [x y [y y W]]]]]]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, y, [y y [x x [x y [y y W]]]])))), tie_meet(tie_meet(tie_N23_x(x, x, [x z z], [z y [y y [x x [x y [y y W]]]]]), tie_meet(tie_cong(tie_refl(x), tie_F_yxxx(z), tie_refl([z y [y y [x x [x y [y y W]]]]])), tie_N23_x(x, y, [x x z], [z y [y y [x x [x y [y y W]]]]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(x, x, z, [z y [y y [x x [x y [y y W]]]]]), tie_refl([x [x z z] [z y [y y [x x [x y [y y W]]]]]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_F_xzzz([y y [x x [x y [y y W]]]]), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, y, [x x [x y [y y W]]])), tie_meet(tie_N23_z(x, z, [z y y], [x x [x y [y y W]]]), tie_meet(tie_meet(tie_N23_z(x, x, [z z y], [x x [x y [y y W]]]), tie_cong(tie_refl(x), tie_F_xzzz(y), tie_refl([x x [x y [y y W]]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(z, z, y, [x x [x y [y y W]]]), tie_refl([z [z z y] [x x [x y [y y W]]]])), tie_meet(tie_F_xzzz([x x [x y [y y W]]]), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_meet(tie_F_zxxx([y y [y y W]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y W])), tie_meet(tie_N23_x(z, x, [x y y], [y y W]), tie_meet(tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y W])), tie_N23_x(z, z, [x x y], [y y W]))))), tie_meet(tie_N23_x(x, x, y, [y y [y y W]]), tie_refl([x [x x y] [y y [y y W]]]))), tie_cong(tie_refl(z), tie_refl(z), tie_N23_x(x, x, y, [y y W])))), tie_meet(tie_meet(tie_N23_x(x, x, [x y y], [y y [y y W]]), tie_meet(tie_cong(tie_refl(x), tie_F_zxxx(y), tie_refl([y y [y y W]])), tie_N23_x(x, z, [x x y], [y y [y y W]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, x, y, [y y [y y W]]), tie_refl([x [x y y] [y y [y y W]]])), tie_cong(tie_refl(x), tie_refl(x), tie_SF_y_x(W)))))))))))))))))))
  (loop_TT') tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_N23_y(x, y, y, [y y [y x [x x W]]]), tie_meet(tie_N12_y(x, y, y, [y y [y x [x x W]]]), tie_meet(tie_N23_y([x y y], y, y, [y x [x x W]]), tie_meet(tie_N12_y([x y y], y, y, [y x [x x W]]), tie_meet(tie_N23_y([[x y y] y y], y, x, [x x W]), tie_meet(tie_meet(tie_N12_x(x, x, x, [x x [x x [x x W]]]), tie_meet(tie_N23_x([x x x], x, x, [x x [x x W]]), tie_meet(tie_N12_x([x x x], x, x, [x x [x x W]]), tie_meet(tie_N23_x([[x x x] x x], x, x, [x x W]), tie_meet(tie_N12_x([[x x x] x x], x, x, [x x W]), tie_meet(tie_cong(tie_SB_y_x(x), tie_refl(x), tie_refl([x x W])), tie_N12_y([[x y y] y y], y, x, [x x W]))))))), tie_N23_x(x, x, x, [x x [x x [x x W]]]))))))))
  (loop_T'T) tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, [x x [x y [y y W]]]), tie_refl([x [x x z] [x x [x y [y y W]]]])), tie_meet(tie_F_yxxx([x x [x y [y y W]]]), tie_refl([y x [x x [x x [x y [y y W]]]]])))), tie_meet(tie_meet(tie_F_yxxx([z z [x x [x y [y y W]]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, [x x [x y [y y W]]])), tie_meet(tie_N23_x(y, x, [x z z], [x x [x y [y y W]]]), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl([x x [x y [y y W]]])), tie_N23_x(y, y, [x x z], [x x [x y [y y W]]]))))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_meet(tie_F_zxxx([y y [y y W]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y W])), tie_meet(tie_N23_x(z, x, [x y y], [y y W]), tie_meet(tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y W])), tie_N23_x(z, z, [x x y], [y y W]))))), tie_meet(tie_N23_x(x, x, y, [y y [y y W]]), tie_refl([x [x x y] [y y [y y W]]]))), tie_cong(tie_refl(z), tie_refl(z), tie_N23_x(x, x, y, [y y W])))), tie_meet(tie_meet(tie_N23_x(x, x, [x y y], [y y [y y W]]), tie_meet(tie_cong(tie_refl(x), tie_F_zxxx(y), tie_refl([y y [y y W]])), tie_N23_x(x, z, [x x y], [y y [y y W]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, x, y, [y y [y y W]]), tie_refl([x [x y y] [y y [y y W]]])), tie_cong(tie_refl(x), tie_refl(x), tie_SF_y_x(W)))))))))
  (loop_TT) tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(z), tie_F_zyyy(W))), tie_meet(tie_F_yxxx([z y [y y W]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, y, [y y W])), tie_meet(tie_N23_x(y, x, [x z y], [y y W]), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(y), tie_refl([y y W])), tie_N23_x(y, y, [x x y], [y y W])))))), tie_meet(tie_N23_x(x, x, z, [y y [y x W]]), tie_refl([x [x x z] [y y [y x W]]]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, y, [y y W])))), tie_meet(tie_meet(tie_N23_x(x, x, [x z z], [y y [y x W]]), tie_meet(tie_cong(tie_refl(x), tie_F_yxxx(z), tie_refl([y y [y x W]])), tie_N23_x(x, y, [x x z], [y y [y x W]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(x, x, z, [y y [y x W]]), tie_refl([x [x z z] [y y [y x W]]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_N23_y(y, y, x, W)), tie_meet(tie_meet(tie_cong(tie_refl(z), tie_refl(y), tie_N23_x(y, y, x, W)), tie_meet(tie_N23_y(z, y, [y x x], W), tie_meet(tie_cong(tie_refl(z), tie_F_zyyy(x), tie_refl(W)), tie_N23_y(z, z, [y y x], W)))), tie_F_zyyy([x x W])))))))))
  (loop_T'T') tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, [y y [y x [x x W]]]), tie_refl([x [x x z] [y y [y x [x x W]]]])), tie_meet(tie_F_yxxx([y y [y x [x x W]]]), tie_refl([y x [x x [y y [y x [x x W]]]]])))), tie_meet(tie_meet(tie_F_yxxx([z z [y y [y x [x x W]]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, [y y [y x [x x W]]])), tie_meet(tie_N23_x(y, x, [x z z], [y y [y x [x x W]]]), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl([y y [y x [x x W]]])), tie_N23_x(y, y, [x x z], [y y [y x [x x W]]]))))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, y, [y x [x x W]])), tie_meet(tie_N23_z(x, z, [z y y], [y x [x x W]]), tie_meet(tie_meet(tie_N23_z(x, x, [z z y], [y x [x x W]]), tie_cong(tie_refl(x), tie_F_xzzz(y), tie_refl([y x [x x W]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(z, z, y, [y x [x x W]]), tie_refl([z [z z y] [y x [x x W]]])), tie_meet(tie_F_xzzz([y x [x x W]]), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, x, [x x W])), tie_meet(tie_N23_z(x, z, [z y x], [x x W]), tie_meet(tie_meet(tie_N23_z(x, x, [z z x], [x x W]), tie_cong(tie_refl(x), tie_F_xzzz(x), tie_refl([x x W]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(z, z, x, [x x W]), tie_refl([z [z z x] [x x W]])), tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, W), tie_refl([x [x x y] W])), tie_meet(tie_F_zxxx(W), tie_refl([z x [x x W]])))), tie_meet(tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, W)), tie_meet(tie_N23_x(z, x, [x y y], W), tie_meet(tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl(W)), tie_N23_x(z, z, [x x y], W)))), tie_F_zxxx([y y W])))))))))))))))))
  (tie_S12_y) tie_trans(tie_SF_y_x(_), tie_push(tie_push(tie_push(tie_SF_y_x(_)))))
  (tie_S12_z) at(swap_yz, tie_S12_y, W)

section The hub classes at count 6: the square, the turn and the mirror turn

ties
  -- `yyyyyy ~ xxxxxx`
  (hub6_yyyyyy): W in Word : [y y [y y [y y W]]] ~ [x x [x x [x x W]]]
  -- `zzzzzz ~ xxxxxx`
  (hub6_zzzzzz): W in Word : [z z [z z [z z W]]] ~ [x x [x x [x x W]]]
  -- `xxyyyz ~ xxxyyy`
  (hub6_xxyyyz): W in Word : [x x [y y [y z W]]] ~ [x x [x y [y y W]]]
  -- `xyyyzz ~ xxxyyy`
  (hub6_xyyyzz): W in Word : [x y [y y [z z W]]] ~ [x x [x y [y y W]]]
  -- `yyyzzz ~ xxxyyy`
  (hub6_yyyzzz): W in Word : [y y [y z [z z W]]] ~ [x x [x y [y y W]]]
  -- `yyzzzx ~ xxxyyy`
  (hub6_yyzzzx): W in Word : [y y [z z [z x W]]] ~ [x x [x y [y y W]]]
  -- `yzzzxx ~ xxxyyy`
  (hub6_yzzzxx): W in Word : [y z [z z [x x W]]] ~ [x x [x y [y y W]]]
  -- `zxxxyy ~ xxxyyy`
  (hub6_zxxxyy): W in Word : [z x [x x [y y W]]] ~ [x x [x y [y y W]]]
  -- `zzxxxy ~ xxxyyy`
  (hub6_zzxxxy): W in Word : [z z [x x [x y W]]] ~ [x x [x y [y y W]]]
  -- `zzzxxx ~ xxxyyy`
  (hub6_zzzxxx): W in Word : [z z [z x [x x W]]] ~ [x x [x y [y y W]]]
  -- `xxxzzz ~ yyyxxx`: `hub6_yyyzzz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (hub6_xxxzzz): W in Word : [x x [x z [z z W]]] ~ [y y [y x [x x W]]]
  -- `xxzzzy ~ yyyxxx`: `hub6_yyzzzx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (hub6_xxzzzy): W in Word : [x x [z z [z y W]]] ~ [y y [y x [x x W]]]
  -- `xzzzyy ~ yyyxxx`: `hub6_yzzzxx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (hub6_xzzzyy): W in Word : [x z [z z [y y W]]] ~ [y y [y x [x x W]]]
  -- `yxxxzz ~ yyyxxx`: `hub6_xyyyzz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (hub6_yxxxzz): W in Word : [y x [x x [z z W]]] ~ [y y [y x [x x W]]]
  -- `yyxxxz ~ yyyxxx`: `hub6_xxyyyz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (hub6_yyxxxz): W in Word : [y y [x x [x z W]]] ~ [y y [y x [x x W]]]
  -- `zyyyxx ~ yyyxxx`
  (hub6_zyyyxx): W in Word : [z y [y y [x x W]]] ~ [y y [y x [x x W]]]
  -- `zzyyyx ~ yyyxxx`: `hub6_zzxxxy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (hub6_zzyyyx): W in Word : [z z [y y [y x W]]] ~ [y y [y x [x x W]]]
  -- `zzzyyy ~ yyyxxx`: `hub6_zzzxxx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (hub6_zzzyyy): W in Word : [z z [z y [y y W]]] ~ [y y [y x [x x W]]]
proof
  (hub6_yyyyyy) tie_SF_y_x(_)
  (hub6_zzzzzz) tie_SF_z_x(_)
  (hub6_xxyyyz) tie_push(tie_F_yyyz(_))
  (hub6_xyyyzz) tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, W)), tie_meet(tie_N23_y(x, y, [y z z], W), tie_meet(tie_meet(tie_N23_y(x, x, [y y z], W), tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, z, W), tie_refl([y [y y z] W])), tie_meet(tie_F_xyyy(W), tie_refl([x y [y y W]])))))))
  (hub6_yyyzzz) tie_meet(tie_F_xyyy([z z W]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, W)), tie_meet(tie_N23_y(x, y, [y z z], W), tie_meet(tie_meet(tie_N23_y(x, x, [y y z], W), tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, z, W), tie_refl([y [y y z] W])), tie_meet(tie_F_xyyy(W), tie_refl([x y [y y W]]))))))))
  (hub6_yyzzzx) tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_F_yzzz(W)), tie_meet(tie_F_xyyy([z z W]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, W)), tie_meet(tie_N23_y(x, y, [y z z], W), tie_meet(tie_meet(tie_N23_y(x, x, [y y z], W), tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, z, W), tie_refl([y [y y z] W])), tie_meet(tie_F_xyyy(W), tie_refl([x y [y y W]])))))))))
  (hub6_yzzzxx) tie_meet(tie_meet(tie_F_yzzz([x x W]), tie_refl([y z [z z [x x W]]])), tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, W), tie_refl([x [x x y] W])), tie_meet(tie_F_zxxx(W), tie_refl([z x [x x W]])))), tie_meet(tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, W)), tie_meet(tie_N23_x(z, x, [x y y], W), tie_meet(tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl(W)), tie_N23_x(z, z, [x x y], W)))), tie_F_zxxx([y y W]))))
  (hub6_zxxxyy) tie_F_zxxx(_)
  (hub6_zzxxxy) tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_N23_x(x, x, y, W)), tie_meet(tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, W)), tie_meet(tie_N23_x(z, x, [x y y], W), tie_meet(tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl(W)), tie_N23_x(z, z, [x x y], W)))), tie_F_zxxx([y y W])))
  (hub6_zzzxxx) tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, W), tie_refl([x [x x y] W])), tie_meet(tie_F_zxxx(W), tie_refl([z x [x x W]])))), tie_meet(tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, W)), tie_meet(tie_N23_x(z, x, [x y y], W), tie_meet(tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl(W)), tie_N23_x(z, z, [x x y], W)))), tie_F_zxxx([y y W])))
  (hub6_xxxzzz) at(swap_xy, hub6_yyyzzz, W)
  (hub6_xxzzzy) at(swap_xy, hub6_yyzzzx, W)
  (hub6_xzzzyy) at(swap_xy, hub6_yzzzxx, W)
  (hub6_yxxxzz) at(swap_xy, hub6_xyyyzz, W)
  (hub6_yyxxxz) at(swap_xy, hub6_xxyyyz, W)
  (hub6_zyyyxx) tie_F_zyyy(_)
  (hub6_zzyyyx) at(swap_xy, hub6_zzxxxy, W)
  (hub6_zzzyyy) at(swap_xy, hub6_zzzxxx, W)
