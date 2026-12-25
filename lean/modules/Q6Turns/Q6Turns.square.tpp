-- T++ 0.1
module Q6Turns
uses Q6

-- # The turn and its mirror on every row of three letters, closed ties
--
-- Over `Q6`, whose law is in `Prelude3` (the side's cube clauses and the demand, assumed there). The square is not used here. Nothing here is assumed.
--
-- Closed ties in every context after the row, as in `Q6Rows`: `T.r` has an odd count of letters, so each tie
-- carries two words `P W` after the row, and `T.r ~ rho(r).T` below reads `T.r.P.W ~ rho(r).T.P.W`.
--
-- The turn `T = xxx.yyy` moves every letter `x -> y -> z -> x`, its mirror `T' = yyy.xxx` moves them back. `Q6Rows`
-- writes the turn on the letters and on the eighteen words of the place row, and the mirror turn on the letters. Here:
--
-- * **The turn on the other nine rows** (`turn_T_<r>`): `T.r ~ rho(r).T` for the three cubes and the six words of three
--   different letters.
-- * **The mirror turn on all 27 rows** (`turn_T'_<r>`): `T'.r ~ rho'(r).T'`.
--
-- So with `Q6Rows` both turns carry every row of three letters across them, each letter turned, the two in opposite
-- senses: each keeps the cubes, the nine, the nine' and the words of three different letters as sets. That the
-- rows are 27 classes, apart, is not proved in the kernel's form.
--
-- Each proof is a chain of single steps that a search on strings found outside Lean, written step by step; a lift or a nesting at a written word is written out as steps at letters. Each tie says that its pair holds, and no more. Each step is a cube clause at its place.
--
-- Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.

section The turn `T = xxx.yyy` on the cubes and on the words of three different letters

ties
  -- the turn on the row `xxx`: `T.xxx ~ yyy.T`
  (turn_T_xxx): P, W in Word : [x x [x y [y y [x x [x P W]]]]] ~ [y y [y x [x x [y y [y P W]]]]]
  -- the turn on the row `yyy`: `T.yyy ~ zzz.T`
  (turn_T_yyy): P, W in Word : [x x [x y [y y [y y [y P W]]]]] ~ [z z [z x [x x [y y [y P W]]]]]
  -- the turn on the row `zzz`: `T.zzz ~ xxx.T`
  (turn_T_zzz): P, W in Word : [x x [x y [y y [z z [z P W]]]]] ~ [x x [x x [x x [y y [y P W]]]]]
  -- the turn on the row `xyz`: `T.xyz ~ yzx.T`
  (turn_T_xyz): P, W in Word : [x x [x y [y y [x y [z P W]]]]] ~ [y z [x x [x x [y y [y P W]]]]]
  -- the turn on the row `xzy`: `T.xzy ~ yxz.T`
  (turn_T_xzy): P, W in Word : [x x [x y [y y [x z [y P W]]]]] ~ [y x [z x [x x [y y [y P W]]]]]
  -- the turn on the row `yxz`: `T.yxz ~ zyx.T`
  (turn_T_yxz): P, W in Word : [x x [x y [y y [y x [z P W]]]]] ~ [z y [x x [x x [y y [y P W]]]]]
  -- the turn on the row `yzx`: `T.yzx ~ zxy.T`
  (turn_T_yzx): P, W in Word : [x x [x y [y y [y z [x P W]]]]] ~ [z x [y x [x x [y y [y P W]]]]]
  -- the turn on the row `zxy`: `T.zxy ~ xyz.T`
  (turn_T_zxy): P, W in Word : [x x [x y [y y [z x [y P W]]]]] ~ [x y [z x [x x [y y [y P W]]]]]
  -- the turn on the row `zyx`: `T.zyx ~ xzy.T`
  (turn_T_zyx): P, W in Word : [x x [x y [y y [z y [x P W]]]]] ~ [x z [y x [x x [y y [y P W]]]]]
proof
  (turn_T_xxx) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_N23_x(y, x, [x y P], W), tie_meet(tie_cong(tie_refl(y), tie_F_zxxx(P), tie_refl(W)), tie_N23_x(y, z, [x x P], W)))), tie_meet(tie_N23_y(y, y, x, [x [x y P] W]), tie_refl([y [y y x] [x [x y P] W]]))), tie_meet(tie_F_xyyy([x [x x P] W]), tie_cong(tie_refl(x), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, P, W)))))), tie_meet(tie_meet(tie_N23_y(x, y, [y z x], [x x [y P W]]), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(x), tie_N23_y(x, x, P, W)), tie_N23_y(x, x, [y y x], [x [x y P] W]))), tie_meet(tie_meet(tie_F_xyyy([x [x x y] [y P W]]), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_F_zxxx([y P W]), tie_refl([z x [x x [y P W]]])), tie_meet(tie_N23_x(x, x, y, [y P W]), tie_refl([x [x x y] [y P W]])))), tie_meet(tie_N23_z(y, y, x, [x x [y P W]]), tie_refl([y [y z x] [x x [y P W]]]))))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(y, x, [x y y], [y P W]), tie_meet(tie_cong(tie_refl(y), tie_F_zxxx(y), tie_refl([y P W])), tie_N23_x(y, z, [x x y], [y P W]))), tie_cong(tie_refl(y), tie_refl(x), tie_N23_y(x, x, y, [y P W])))))))
  (turn_T_yyy) tie_meet(tie_F_zxxx([y y [y y [y P W]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y [y P W]])), tie_meet(tie_N23_x(z, x, [x y y], [y y [y P W]]), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], [y y [y P W]]), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y [y P W]]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, [y y [y P W]]), tie_refl([x [x x y] [y y [y P W]]])), tie_meet(tie_F_zxxx([y y [y P W]]), tie_refl([z x [x x [y y [y P W]]]]))))))))
  (turn_T_zzz) tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, [z P W])), tie_meet(tie_N23_y(x, y, [y z z], [z P W]), tie_meet(tie_meet(tie_N23_y(x, x, [y y z], [z P W]), tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl([z P W]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, z, [z P W]), tie_refl([y [y y z] [z P W]])), tie_meet(tie_F_xyyy([z P W]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, P, W)), tie_meet(tie_N23_y(x, y, [y z P], W), tie_meet(tie_meet(tie_N23_y(x, x, [y y P], W), tie_cong(tie_refl(x), tie_F_xyyy(P), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(y, y, P, W))))))))))))
  (turn_T_xyz) tie_trans(tie_back(tie_push(tie_lift_y(x, y, y, [x y [z P W]]))), tie_trans(tie_back(tie_push(tie_lift_x([x y y], y, y, [z P W]))), tie_trans(tie_push(tie_cong(tie_B_yyyx(x), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_y([x z y], y, y, [z P W])), tie_trans(tie_push(tie_lift_y(x, z, y, [y y [z P W]])), tie_trans(tie_F_xxxz(_), tie_trans(tie_back(tie_lift_x(y, x, x, [y y [y y [z P W]]])), tie_trans(tie_back(tie_lift_y([y x x], x, y, [y y [z P W]])), tie_trans(tie_cong(tie_B_xxxy(y), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_x([y z x], x, y, [y y [z P W]]), tie_trans(tie_lift_x(y, z, x, [x y [y y [z P W]]]), tie_trans(tie_back(tie_push(tie_push(tie_lift_y(x, y, y, [z P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_z([x y y], y, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_yyyz(x), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_y([x x y], y, P, W))), tie_push(tie_push(tie_lift_y(x, x, y, [y P W]))))))))))))))))))
  (turn_T_xzy) tie_trans(tie_back(tie_push(tie_lift_y(x, y, y, [x z [y P W]]))), tie_trans(tie_back(tie_push(tie_lift_x([x y y], y, z, [y P W]))), tie_trans(tie_push(tie_cong(tie_B_yyyx(x), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_y([x z y], y, z, [y P W])), tie_trans(tie_push(tie_lift_y(x, z, y, [y z [y P W]])), tie_trans(tie_F_xxxz(_), tie_trans(tie_push(tie_push(tie_F_yyyz(_))), tie_push(tie_F_xxxy(_)))))))))
  (turn_T_yxz) tie_trans(tie_F_xxxy(_), tie_trans(tie_push(tie_push(tie_F_yyyx(_))), tie_trans(tie_back(tie_lift_x(z, x, x, [z y [y y [z P W]]])), tie_trans(tie_back(tie_lift_z([z x x], x, y, [y y [z P W]])), tie_trans(tie_cong(tie_B_xxxz(z), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_x([z y x], x, y, [y y [z P W]]), tie_trans(tie_lift_x(z, y, x, [x y [y y [z P W]]]), tie_trans(tie_back(tie_push(tie_push(tie_lift_y(x, y, y, [z P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_z([x y y], y, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_yyyz(x), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_y([x x y], y, P, W))), tie_push(tie_push(tie_lift_y(x, x, y, [y P W]))))))))))))))
  (turn_T_yzx) tie_trans(tie_F_xxxy(_), tie_trans(tie_push(tie_push(tie_F_yyyz(_))), tie_trans(tie_back(tie_push(tie_push(tie_lift_y(x, y, y, [x P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_x([x y y], y, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_yyyx(x), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_y([x z y], y, P, W))), tie_trans(tie_push(tie_push(tie_lift_y(x, z, y, [y P W]))), tie_push(tie_F_xxxz(_)))))))))
  (turn_T_zxy) tie_trans(tie_back(tie_push(tie_lift_y(x, y, y, [z x [y P W]]))), tie_trans(tie_back(tie_push(tie_lift_z([x y y], y, x, [y P W]))), tie_trans(tie_push(tie_cong(tie_B_yyyz(x), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_y([x x y], y, x, [y P W])), tie_trans(tie_push(tie_lift_y(x, x, y, [y x [y P W]])), tie_trans(tie_push(tie_push(tie_F_yyyx(_))), tie_trans(tie_back(tie_lift_x(x, x, x, [z y [y y [y P W]]])), tie_trans(tie_back(tie_lift_z([x x x], x, y, [y y [y P W]])), tie_trans(tie_cong(tie_B_xxxz(x), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_x([x y x], x, y, [y y [y P W]]), tie_trans(tie_lift_x(x, y, x, [x y [y y [y P W]]]), tie_push(tie_F_xxxy(_)))))))))))))
  (turn_T_zyx) tie_trans(tie_back(tie_push(tie_lift_y(x, y, y, [z y [x P W]]))), tie_trans(tie_back(tie_push(tie_lift_z([x y y], y, y, [x P W]))), tie_trans(tie_push(tie_cong(tie_B_yyyz(x), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_y([x x y], y, y, [x P W])), tie_trans(tie_push(tie_lift_y(x, x, y, [y y [x P W]])), tie_trans(tie_back(tie_lift_x(x, x, x, [y y [y y [x P W]]])), tie_trans(tie_back(tie_lift_y([x x x], x, y, [y y [x P W]])), tie_trans(tie_cong(tie_B_xxxy(x), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_x([x z x], x, y, [y y [x P W]]), tie_trans(tie_lift_x(x, z, x, [x y [y y [x P W]]]), tie_trans(tie_back(tie_push(tie_push(tie_lift_y(x, y, y, [x P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_x([x y y], y, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_yyyx(x), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_y([x z y], y, P, W))), tie_trans(tie_push(tie_push(tie_lift_y(x, z, y, [y P W]))), tie_push(tie_F_xxxz(_)))))))))))))))))

section The mirror turn `T' = yyy.xxx` on every row of three letters

ties
  -- the mirror turn on the row `xxy`: `T'.xxy ~ zzx.T'`
  (turn_T'_xxy): P, W in Word : [y y [y x [x x [x x [y P W]]]]] ~ [z z [x y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `yyz`: `T'.yyz ~ xxy.T'`
  (turn_T'_yyz): P, W in Word : [y y [y x [x x [y y [z P W]]]]] ~ [x x [y y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `zzx`: `T'.zzx ~ yyz.T'`
  (turn_T'_zzx): P, W in Word : [y y [y x [x x [z z [x P W]]]]] ~ [y y [z y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `xyx`: `T'.xyx ~ zxz.T'`
  (turn_T'_xyx): P, W in Word : [y y [y x [x x [x y [x P W]]]]] ~ [z x [z y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `yzy`: `T'.yzy ~ xyx.T'`
  (turn_T'_yzy): P, W in Word : [y y [y x [x x [y z [y P W]]]]] ~ [x y [x y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `zxz`: `T'.zxz ~ yzy.T'`
  (turn_T'_zxz): P, W in Word : [y y [y x [x x [z x [z P W]]]]] ~ [y z [y y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `xyy`: `T'.xyy ~ zxx.T'`
  (turn_T'_xyy): P, W in Word : [y y [y x [x x [x y [y P W]]]]] ~ [z x [x y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `yzz`: `T'.yzz ~ xyy.T'`
  (turn_T'_yzz): P, W in Word : [y y [y x [x x [y z [z P W]]]]] ~ [x y [y y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `zxx`: `T'.zxx ~ yzz.T'`
  (turn_T'_zxx): P, W in Word : [y y [y x [x x [z x [x P W]]]]] ~ [y z [z y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `yyx`: `T'.yyx ~ xxz.T'`
  (turn_T'_yyx): P, W in Word : [y y [y x [x x [y y [x P W]]]]] ~ [x x [z y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `zzy`: `T'.zzy ~ yyx.T'`
  (turn_T'_zzy): P, W in Word : [y y [y x [x x [z z [y P W]]]]] ~ [y y [x y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `xxz`: `T'.xxz ~ zzy.T'`
  (turn_T'_xxz): P, W in Word : [y y [y x [x x [x x [z P W]]]]] ~ [z z [y y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `yxy`: `T'.yxy ~ xzx.T'`
  (turn_T'_yxy): P, W in Word : [y y [y x [x x [y x [y P W]]]]] ~ [x z [x y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `zyz`: `T'.zyz ~ yxy.T'`
  (turn_T'_zyz): P, W in Word : [y y [y x [x x [z y [z P W]]]]] ~ [y x [y y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `xzx`: `T'.xzx ~ zyz.T'`
  (turn_T'_xzx): P, W in Word : [y y [y x [x x [x z [x P W]]]]] ~ [z y [z y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `yxx`: `T'.yxx ~ xzz.T'`
  (turn_T'_yxx): P, W in Word : [y y [y x [x x [y x [x P W]]]]] ~ [x z [z y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `zyy`: `T'.zyy ~ yxx.T'`
  (turn_T'_zyy): P, W in Word : [y y [y x [x x [z y [y P W]]]]] ~ [y x [x y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `xzz`: `T'.xzz ~ zyy.T'`
  (turn_T'_xzz): P, W in Word : [y y [y x [x x [x z [z P W]]]]] ~ [z y [y y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `xxx`: `turn_T_yyy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_xxx): P, W in Word : [y y [y x [x x [x x [x P W]]]]] ~ [z z [z y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `yyy`: `turn_T_xxx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_yyy): P, W in Word : [y y [y x [x x [y y [y P W]]]]] ~ [x x [x y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `zzz`: `turn_T_zzz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_zzz): P, W in Word : [y y [y x [x x [z z [z P W]]]]] ~ [y y [y y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `xyz`: `turn_T_yxz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_xyz): P, W in Word : [y y [y x [x x [x y [z P W]]]]] ~ [z x [y y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `xzy`: `turn_T_yzx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_xzy): P, W in Word : [y y [y x [x x [x z [y P W]]]]] ~ [z y [x y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `yxz`: `turn_T_xyz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_yxz): P, W in Word : [y y [y x [x x [y x [z P W]]]]] ~ [x z [y y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `yzx`: `turn_T_xzy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_yzx): P, W in Word : [y y [y x [x x [y z [x P W]]]]] ~ [x y [z y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `zxy`: `turn_T_zyx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_zxy): P, W in Word : [y y [y x [x x [z x [y P W]]]]] ~ [y z [x y [y y [x x [x P W]]]]]
  -- the mirror turn on the row `zyx`: `turn_T_zxy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (turn_T'_zyx): P, W in Word : [y y [y x [x x [z y [x P W]]]]] ~ [y x [z y [y y [x x [x P W]]]]]
proof
  (turn_T'_xxy) tie_trans(tie_back(tie_push(tie_push(tie_lift_x(x, x, x, [y P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_y([x x x], x, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_xxxy(x), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_x([x z x], x, P, W))), tie_trans(tie_push(tie_push(tie_lift_x(x, z, x, [x P W]))), tie_trans(tie_F_yyyx(_), tie_trans(tie_back(tie_lift_y(z, y, y, [x z [x x [x P W]]])), tie_trans(tie_back(tie_lift_x([z y y], y, z, [x x [x P W]])), tie_trans(tie_cong(tie_B_yyyx(z), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([z z y], y, z, [x x [x P W]]), tie_trans(tie_lift_y(z, z, y, [y z [x x [x P W]]]), tie_push(tie_F_yyyz(_)))))))))))))
  (turn_T'_yyz) tie_trans(tie_back(tie_push(tie_lift_x(y, x, x, [y y [z P W]]))), tie_trans(tie_back(tie_push(tie_lift_y([y x x], x, y, [z P W]))), tie_trans(tie_push(tie_cong(tie_B_xxxy(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_x([y z x], x, y, [z P W])), tie_trans(tie_push(tie_lift_x(y, z, x, [x y [z P W]])), tie_trans(tie_push(tie_push(tie_F_xxxy(_))), tie_trans(tie_back(tie_push(tie_push(tie_lift_x(z, x, x, [z P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_z([z x x], x, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_xxxz(z), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_x([z y x], x, P, W))), tie_trans(tie_push(tie_push(tie_lift_x(z, y, x, [x P W]))), tie_trans(tie_F_yyyz(_), tie_trans(tie_back(tie_lift_y(x, y, y, [z y [x x [x P W]]])), tie_trans(tie_back(tie_lift_z([x y y], y, y, [x x [x P W]])), tie_trans(tie_cong(tie_B_yyyz(x), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([x x y], y, y, [x x [x P W]]), tie_lift_y(x, x, y, [y y [x x [x P W]]])))))))))))))))))
  (turn_T'_zzx) tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, [x P W])), tie_meet(tie_N23_x(y, x, [x z z], [x P W]), tie_meet(tie_meet(tie_N23_x(y, y, [x x z], [x P W]), tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl([x P W]))), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_F_yxxx([x P W]), tie_refl([y x [x x [x P W]]])), tie_meet(tie_N23_x(x, x, z, [x P W]), tie_refl([x [x x z] [x P W]])))), tie_meet(tie_F_zyyy([x x [x P W]]), tie_refl([z y [y y [x x [x P W]]]])))))))
  (turn_T'_xyx) tie_trans(tie_push(tie_push(tie_F_xxxy(_))), tie_trans(tie_F_yyyx(_), tie_trans(tie_back(tie_lift_y(z, y, y, [z x [x x [x P W]]])), tie_trans(tie_back(tie_lift_z([z y y], y, x, [x x [x P W]])), tie_trans(tie_cong(tie_B_yyyz(z), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([z x y], y, x, [x x [x P W]]), tie_trans(tie_lift_y(z, x, y, [y x [x x [x P W]]]), tie_push(tie_F_yyyx(_)))))))))
  (turn_T'_yzy) tie_trans(tie_back(tie_push(tie_lift_x(y, x, x, [y z [y P W]]))), tie_trans(tie_back(tie_push(tie_lift_y([y x x], x, z, [y P W]))), tie_trans(tie_push(tie_cong(tie_B_xxxy(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_x([y z x], x, z, [y P W])), tie_trans(tie_push(tie_lift_x(y, z, x, [x z [y P W]])), tie_trans(tie_push(tie_push(tie_F_xxxz(_))), tie_trans(tie_back(tie_push(tie_push(tie_lift_x(y, x, x, [y P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_y([y x x], x, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_xxxy(y), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_x([y z x], x, P, W))), tie_trans(tie_push(tie_push(tie_lift_x(y, z, x, [x P W]))), tie_trans(tie_F_yyyz(_), tie_push(tie_F_yyyz(_))))))))))))))
  (turn_T'_zxz) tie_trans(tie_back(tie_push(tie_lift_x(y, x, x, [z x [z P W]]))), tie_trans(tie_back(tie_push(tie_lift_z([y x x], x, x, [z P W]))), tie_trans(tie_push(tie_cong(tie_B_xxxz(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_x([y y x], x, x, [z P W])), tie_trans(tie_push(tie_lift_x(y, y, x, [x x [z P W]])), tie_trans(tie_back(tie_push(tie_push(tie_lift_x(x, x, x, [z P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_z([x x x], x, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_xxxz(x), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_x([x y x], x, P, W))), tie_trans(tie_push(tie_push(tie_lift_x(x, y, x, [x P W]))), tie_trans(tie_back(tie_lift_y(y, y, y, [x y [x x [x P W]]])), tie_trans(tie_back(tie_lift_x([y y y], y, y, [x x [x P W]])), tie_trans(tie_cong(tie_B_yyyx(y), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([y z y], y, y, [x x [x P W]]), tie_lift_y(y, z, y, [y y [x x [x P W]]])))))))))))))))
  (turn_T'_xyy) tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(x), tie_F_zxxx([y P W]))), tie_meet(tie_F_zyyy([z x [x x [y P W]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(y), tie_N23_z(y, y, x, [x x [y P W]])), tie_meet(tie_N23_y(z, y, [y z x], [x x [y P W]]), tie_meet(tie_meet(tie_N23_y(z, x, [y y x], [x x [y P W]]), tie_cong(tie_refl(z), tie_F_xyyy(x), tie_refl([x x [y P W]]))), tie_cong(tie_refl(z), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, x, [x x [y P W]]), tie_refl([y [y y x] [x x [y P W]]])), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(y, x, [x y P], W), tie_meet(tie_meet(tie_N23_x(y, z, [x x P], W), tie_cong(tie_refl(y), tie_F_zxxx(P), tie_refl(W))), tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(x, x, P, W)))), tie_cong(tie_refl(y), tie_refl(x), tie_N23_y(x, x, P, W)))), tie_meet(tie_F_xyyy([x x [x P W]]), tie_refl([x y [y y [x x [x P W]]]]))))))))))
  (turn_T'_yzz) tie_trans(tie_back(tie_push(tie_lift_x(y, x, x, [y z [z P W]]))), tie_trans(tie_back(tie_push(tie_lift_y([y x x], x, z, [z P W]))), tie_trans(tie_push(tie_cong(tie_B_xxxy(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_x([y z x], x, z, [z P W])), tie_trans(tie_push(tie_lift_x(y, z, x, [x z [z P W]])), tie_trans(tie_push(tie_push(tie_F_xxxz(_))), tie_trans(tie_back(tie_push(tie_push(tie_lift_x(y, x, x, [z P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_z([y x x], x, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_xxxz(y), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_x([y y x], x, P, W))), tie_trans(tie_push(tie_push(tie_lift_x(y, y, x, [x P W]))), tie_F_yyyz(_))))))))))))
  (turn_T'_zxx) tie_trans(tie_back(tie_push(tie_lift_x(y, x, x, [z x [x P W]]))), tie_trans(tie_back(tie_push(tie_lift_z([y x x], x, x, [x P W]))), tie_trans(tie_push(tie_cong(tie_B_xxxz(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_x([y y x], x, x, [x P W])), tie_trans(tie_push(tie_lift_x(y, y, x, [x x [x P W]])), tie_trans(tie_back(tie_lift_y(y, y, y, [x x [x x [x P W]]])), tie_trans(tie_back(tie_lift_x([y y y], y, x, [x x [x P W]])), tie_trans(tie_cong(tie_B_yyyx(y), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([y z y], y, x, [x x [x P W]]), tie_trans(tie_lift_y(y, z, y, [y x [x x [x P W]]]), tie_push(tie_F_yyyx(_))))))))))))
  (turn_T'_yyx) tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(y, x, [x y y], [x P W]), tie_meet(tie_meet(tie_N23_x(y, z, [x x y], [x P W]), tie_cong(tie_refl(y), tie_F_zxxx(y), tie_refl([x P W]))), tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(x, x, y, [x P W])))), tie_cong(tie_refl(y), tie_refl(x), tie_N23_y(x, x, y, [x P W])))), tie_meet(tie_F_xyyy([x x [x y [x P W]]]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_z(y, y, x, [x x [x P W]]), tie_refl([y [y z x] [x x [x P W]]])), tie_cong(tie_refl(y), tie_refl(y), tie_F_zxxx([x P W])))), tie_meet(tie_N23_y(x, y, [y z x], [x x [x P W]]), tie_meet(tie_meet(tie_N23_y(x, x, [y y x], [x x [x P W]]), tie_cong(tie_refl(x), tie_F_xyyy(x), tie_refl([x x [x P W]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, x, [x x [x P W]]), tie_refl([y [y y x] [x x [x P W]]])), tie_meet(tie_F_zyyy([x x [x P W]]), tie_refl([z y [y y [x x [x P W]]]])))))))))
  (turn_T'_zzy) tie_trans(tie_back(tie_push(tie_lift_x(y, x, x, [z z [y P W]]))), tie_trans(tie_back(tie_push(tie_lift_z([y x x], x, z, [y P W]))), tie_trans(tie_push(tie_cong(tie_B_xxxz(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_x([y y x], x, z, [y P W])), tie_trans(tie_push(tie_lift_x(y, y, x, [x z [y P W]])), tie_trans(tie_push(tie_push(tie_F_xxxz(_))), tie_trans(tie_back(tie_push(tie_push(tie_lift_x(y, x, x, [y P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_y([y x x], x, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_xxxy(y), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_x([y z x], x, P, W))), tie_trans(tie_push(tie_push(tie_lift_x(y, z, x, [x P W]))), tie_push(tie_F_yyyz(_)))))))))))))
  (turn_T'_xxz) tie_trans(tie_back(tie_push(tie_push(tie_lift_x(x, x, x, [z P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_z([x x x], x, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_xxxz(x), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_x([x y x], x, P, W))), tie_trans(tie_push(tie_push(tie_lift_x(x, y, x, [x P W]))), tie_trans(tie_F_yyyx(_), tie_trans(tie_back(tie_lift_y(z, y, y, [x y [x x [x P W]]])), tie_trans(tie_back(tie_lift_x([z y y], y, y, [x x [x P W]])), tie_trans(tie_cong(tie_B_yyyx(z), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([z z y], y, y, [x x [x P W]]), tie_lift_y(z, z, y, [y y [x x [x P W]]])))))))))))
  (turn_T'_yxy) tie_trans(tie_back(tie_push(tie_lift_x(y, x, x, [y x [y P W]]))), tie_trans(tie_back(tie_push(tie_lift_y([y x x], x, x, [y P W]))), tie_trans(tie_push(tie_cong(tie_B_xxxy(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_x([y z x], x, x, [y P W])), tie_trans(tie_push(tie_lift_x(y, z, x, [x x [y P W]])), tie_trans(tie_back(tie_push(tie_push(tie_lift_x(x, x, x, [y P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_y([x x x], x, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_xxxy(x), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_x([x z x], x, P, W))), tie_trans(tie_push(tie_push(tie_lift_x(x, z, x, [x P W]))), tie_trans(tie_F_yyyz(_), tie_trans(tie_back(tie_lift_y(x, y, y, [x z [x x [x P W]]])), tie_trans(tie_back(tie_lift_x([x y y], y, z, [x x [x P W]])), tie_trans(tie_cong(tie_B_yyyx(x), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([x z y], y, z, [x x [x P W]]), tie_trans(tie_lift_y(x, z, y, [y z [x x [x P W]]]), tie_push(tie_F_yyyz(_))))))))))))))))))
  (turn_T'_zyz) tie_trans(tie_back(tie_push(tie_lift_x(y, x, x, [z y [z P W]]))), tie_trans(tie_back(tie_push(tie_lift_z([y x x], x, y, [z P W]))), tie_trans(tie_push(tie_cong(tie_B_xxxz(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_x([y y x], x, y, [z P W])), tie_trans(tie_push(tie_lift_x(y, y, x, [x y [z P W]])), tie_trans(tie_push(tie_push(tie_F_xxxy(_))), tie_trans(tie_back(tie_push(tie_push(tie_lift_x(z, x, x, [z P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_z([z x x], x, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_xxxz(z), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_x([z y x], x, P, W))), tie_trans(tie_push(tie_push(tie_lift_x(z, y, x, [x P W]))), tie_trans(tie_back(tie_lift_y(y, y, y, [z y [x x [x P W]]])), tie_trans(tie_back(tie_lift_z([y y y], y, y, [x x [x P W]])), tie_trans(tie_cong(tie_B_yyyz(y), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([y x y], y, y, [x x [x P W]]), tie_lift_y(y, x, y, [y y [x x [x P W]]]))))))))))))))))
  (turn_T'_xzx) tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(x), tie_F_yxxx([x P W]))), tie_meet(tie_F_zyyy([y x [x x [x P W]]]), tie_cong(tie_refl(z), tie_refl(y), tie_meet(tie_F_zyyy([x x [x P W]]), tie_refl([z y [y y [x x [x P W]]]])))))
  (turn_T'_yxx) tie_trans(tie_back(tie_push(tie_lift_x(y, x, x, [y x [x P W]]))), tie_trans(tie_back(tie_push(tie_lift_y([y x x], x, x, [x P W]))), tie_trans(tie_push(tie_cong(tie_B_xxxy(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_x([y z x], x, x, [x P W])), tie_trans(tie_push(tie_lift_x(y, z, x, [x x [x P W]])), tie_trans(tie_F_yyyz(_), tie_trans(tie_back(tie_lift_y(x, y, y, [x x [x x [x P W]]])), tie_trans(tie_back(tie_lift_x([x y y], y, x, [x x [x P W]])), tie_trans(tie_cong(tie_B_yyyx(x), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([x z y], y, x, [x x [x P W]]), tie_trans(tie_lift_y(x, z, y, [y x [x x [x P W]]]), tie_push(tie_F_yyyx(_)))))))))))))
  (turn_T'_zyy) tie_trans(tie_back(tie_push(tie_lift_x(y, x, x, [z y [y P W]]))), tie_trans(tie_back(tie_push(tie_lift_z([y x x], x, y, [y P W]))), tie_trans(tie_push(tie_cong(tie_B_xxxz(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_x([y y x], x, y, [y P W])), tie_trans(tie_push(tie_lift_x(y, y, x, [x y [y P W]])), tie_trans(tie_push(tie_push(tie_F_xxxy(_))), tie_trans(tie_back(tie_push(tie_push(tie_lift_x(z, x, x, [y P W])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_y([z x x], x, P, W)))), tie_trans(tie_push(tie_push(tie_cong(tie_B_xxxy(z), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_x([z z x], x, P, W))), tie_trans(tie_push(tie_push(tie_lift_x(z, z, x, [x P W]))), tie_trans(tie_back(tie_lift_y(y, y, y, [z z [x x [x P W]]])), tie_trans(tie_back(tie_lift_z([y y y], y, z, [x x [x P W]])), tie_trans(tie_cong(tie_B_yyyz(y), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([y x y], y, z, [x x [x P W]]), tie_trans(tie_lift_y(y, x, y, [y z [x x [x P W]]]), tie_push(tie_F_yyyz(_))))))))))))))))))
  (turn_T'_xzz) tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(x), tie_F_yxxx([z P W]))), tie_meet(tie_F_zyyy([y x [x x [z P W]]]), tie_cong(tie_refl(z), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, P, W)), tie_meet(tie_N23_x(y, x, [x z P], W), tie_meet(tie_meet(tie_N23_x(y, y, [x x P], W), tie_cong(tie_refl(y), tie_F_yxxx(P), tie_refl(W))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, P, W)))))))))
  (turn_T'_xxx) at(swap_xy, turn_T_yyy, P, W)
  (turn_T'_yyy) at(swap_xy, turn_T_xxx, P, W)
  (turn_T'_zzz) at(swap_xy, turn_T_zzz, P, W)
  (turn_T'_xyz) at(swap_xy, turn_T_yxz, P, W)
  (turn_T'_xzy) at(swap_xy, turn_T_yzx, P, W)
  (turn_T'_yxz) at(swap_xy, turn_T_xyz, P, W)
  (turn_T'_yzx) at(swap_xy, turn_T_xzy, P, W)
  (turn_T'_zxy) at(swap_xy, turn_T_zyx, P, W)
  (turn_T'_zyx) at(swap_xy, turn_T_zxy, P, W)
