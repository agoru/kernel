-- T++ 0.1
module Q6Meet9
uses Q6

-- # The pairs of count 9 that the cube law and its twin both tie, closed ties of the cube law
--
-- Over `Q6`, whose law is in `Prelude3` (the side's cube clauses and the demand, assumed there). The square is not used here. Nothing here is assumed.
--
-- The cube law writes `aaa.b ~ c.aaa`, its twin `a.bbb ~ ccc.a` (`c` the third letter), both with the square. Each
-- ties `aaa.bbb ~ ccc.aaa`, a cube passing a cube. On the strings of count 9 (computed outside Lean) the cube law and the
-- twin each have 11583 classes, their meet 18999 and a cube passing a cube with the square 19047, and the pairs that both
-- laws tie and that a cube passing a cube with the square does not tie are 48. Each is two strings that are tied to no
-- other string by a cube passing a cube with the square. The relabellings of the letters, each with and without
-- reading the string backwards, carry the 48 onto themselves in four orbits of twelve. Here each of the 48 is a
-- closed tie (`meet9_<u>_<v>`), in every context after it, by cube steps alone (P1). The twin is a law the emitter writes (`square-twin`, its
-- prelude built beside the tree); that the twin ties the 48 and that the cube passing a cube with the square does not
-- are computed, not statements here. A tie of the meet of the two laws is a tie of each. That these 48 are the whole of what the meet adds at count 9 to a
-- cube passing a cube with the square is computed, and is no statement here; each tie says that its pair
-- holds, and no more.
--
-- Each proof is a chain of single steps that a search on strings found outside Lean, written step by step; a lift or a nesting at a written word is written out as steps at letters. Each tie says that its pair holds, and no more. Each step is a cube clause at its place.
--
-- Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.

section The orbit of `xxxyxxxyy ~ zxxxzzxxx` under the twelve maps

ties
  -- `xxxyxxxyy ~ zxxxzzxxx`, in every context `U W` after it: 3 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxxyxxxyy_zxxxzzxxx): U, W in Word : [x x [x y [x x [x y [y U W]]]]] ~ [z x [x x [z z [x x [x U W]]]]]
  -- `xxxyyxxxy ~ zzxxxzxxx`, in every context `U W` after it: 3 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxxyyxxxy_zzxxxzxxx): U, W in Word : [x x [x y [y x [x x [y U W]]]]] ~ [z z [x x [x z [x x [x U W]]]]]
  -- `xxxzxxxzz ~ yxxxyyxxx`, in every context `U W` after it: `meet9_xxxyxxxyy_zxxxzzxxx` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxxzxxxzz_yxxxyyxxx): U, W in Word : [x x [x z [x x [x z [z U W]]]]] ~ [y x [x x [y y [x x [x U W]]]]]
  -- `xxxzzxxxz ~ yyxxxyxxx`, in every context `U W` after it: `meet9_xxxyyxxxy_zzxxxzxxx` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxxzzxxxz_yyxxxyxxx): U, W in Word : [x x [x z [z x [x x [z U W]]]]] ~ [y y [x x [x y [x x [x U W]]]]]
  -- `xxyyyxyyy ~ yyyzzyyyz`, in every context `U W` after it: 3 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxyyyxyyy_yyyzzyyyz): U, W in Word : [x x [y y [y x [y y [y U W]]]]] ~ [y y [y z [z y [y y [z U W]]]]]
  -- `xxzzzxzzz ~ zzzyyzzzy`, in every context `U W` after it: `meet9_xxyyyxyyy_yyyzzyyyz` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxzzzxzzz_zzzyyzzzy): U, W in Word : [x x [z z [z x [z z [z U W]]]]] ~ [z z [z y [y z [z z [y U W]]]]]
  -- `xyyyxxyyy ~ yyyzyyyzz`, in every context `U W` after it: 3 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xyyyxxyyy_yyyzyyyzz): U, W in Word : [x y [y y [x x [y y [y U W]]]]] ~ [y y [y z [y y [y z [z U W]]]]]
  -- `xzzzxxzzz ~ zzzyzzzyy`, in every context `U W` after it: `meet9_xyyyxxyyy_yyyzyyyzz` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xzzzxxzzz_zzzyzzzyy): U, W in Word : [x z [z z [x x [z z [z U W]]]]] ~ [z z [z y [z z [z y [y U W]]]]]
  -- `yyyxxyyyx ~ zzyyyzyyy`, in every context `U W` after it: `meet9_xxxyyxxxy_zzxxxzxxx` read at the relabelling
  -- `swap_xy` (`x` and `y` exchanged), one application
  (meet9_yyyxxyyyx_zzyyyzyyy): U, W in Word : [y y [y x [x y [y y [x U W]]]]] ~ [z z [y y [y z [y y [y U W]]]]]
  -- `yyyxyyyxx ~ zyyyzzyyy`, in every context `U W` after it: `meet9_xxxyxxxyy_zxxxzzxxx` read at the relabelling
  -- `swap_xy` (`x` and `y` exchanged), one application
  (meet9_yyyxyyyxx_zyyyzzyyy): U, W in Word : [y y [y x [y y [y x [x U W]]]]] ~ [z y [y y [z z [y y [y U W]]]]]
  -- `yyzzzyzzz ~ zzzxxzzzx`, in every context `U W` after it: `meet9_xxyyyxyyy_yyyzzyyyz` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (meet9_yyzzzyzzz_zzzxxzzzx): U, W in Word : [y y [z z [z y [z z [z U W]]]]] ~ [z z [z x [x z [z z [x U W]]]]]
  -- `yzzzyyzzz ~ zzzxzzzxx`, in every context `U W` after it: `meet9_xyyyxxyyy_yyyzyyyzz` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (meet9_yzzzyyzzz_zzzxzzzxx): U, W in Word : [y z [z z [y y [z z [z U W]]]]] ~ [z z [z x [z z [z x [x U W]]]]]
proof
  (meet9_xxxyxxxyy_zxxxzzxxx) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(y), tie_F_zxxx([y U W]))), tie_meet(tie_F_zxxx([z x [x x [y U W]]]), tie_cong(tie_refl(z), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, U, W)), tie_meet(tie_N23_x(z, x, [x y U], W), tie_meet(tie_meet(tie_N23_x(z, z, [x x U], W), tie_cong(tie_refl(z), tie_F_zxxx(U), tie_refl(W))), tie_cong(tie_refl(z), tie_refl(z), tie_N23_x(x, x, U, W)))))))))
  (meet9_xxxyyxxxy_zzxxxzxxx) tie_meet(tie_F_zxxx([y x [x x [y U W]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, x, [x x [y U W]])), tie_meet(tie_N23_x(z, x, [x y x], [x x [y U W]]), tie_meet(tie_meet(tie_N23_x(z, z, [x x x], [x x [y U W]]), tie_cong(tie_refl(z), tie_F_zxxx(x), tie_refl([x x [y U W]]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, x, [x x [y U W]]), tie_refl([x [x x x] [x x [y U W]]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(x, x, U, W)), tie_meet(tie_N23_x(x, x, [x y U], W), tie_meet(tie_meet(tie_N23_x(x, z, [x x U], W), tie_cong(tie_refl(x), tie_F_zxxx(U), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(z), tie_N23_x(x, x, U, W))))))))))))
  (meet9_xxxzxxxzz_yxxxyyxxx) at(swap_yz, meet9_xxxyxxxyy_zxxxzzxxx, U, W)
  (meet9_xxxzzxxxz_yyxxxyxxx) at(swap_yz, meet9_xxxyyxxxy_zzxxxzxxx, U, W)
  (meet9_xxyyyxyyy_yyyzzyyyz) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, y, [y [y z U] W]), tie_refl([y [y y y] [y [y z U] W]])), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_cong(tie_refl(y), tie_F_xyyy(U), tie_refl(W)), tie_N23_y(y, x, [y y U], W)), tie_N23_y(y, y, [y z U], W)), tie_cong(tie_refl(y), tie_refl(x), tie_N23_y(y, y, U, W)))))), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, y, [y y [z U W]])), tie_meet(tie_N23_y(x, y, [y z y], [y y [z U W]]), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(y), tie_N23_z(y, y, U, W)), tie_N23_y(x, x, [y y y], [y [y z U] W])))), tie_F_xyyy([z y [y y [z U W]]])))
  (meet9_xxzzzxzzz_zzzyyzzzy) at(swap_yz, meet9_xxyyyxyyy_yyyzzyyyz, U, W)
  (meet9_xyyyxxyyy_yyyzyyyzz) tie_meet(tie_meet(tie_F_xyyy([x x [y y [y U W]]]), tie_refl([x y [y y [x x [y y [y U W]]]]])), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(z), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(y, y, U, W)), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, U, W)), tie_meet(tie_N23_y(x, y, [y z U], W), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(U), tie_refl(W)), tie_N23_y(x, x, [y y U], W)))), tie_F_xyyy([z U W]))))))
  (meet9_xzzzxxzzz_zzzyzzzyy) at(swap_yz, meet9_xyyyxxyyy_yyyzyyyzz, U, W)
  (meet9_yyyxxyyyx_zzyyyzyyy) at(swap_xy, meet9_xxxyyxxxy_zzxxxzxxx, U, W)
  (meet9_yyyxyyyxx_zyyyzzyyy) at(swap_xy, meet9_xxxyxxxyy_zxxxzzxxx, U, W)
  (meet9_yyzzzyzzz_zzzxxzzzx) at(cyc_xyz, meet9_xxyyyxyyy_yyyzzyyyz, U, W)
  (meet9_yzzzyyzzz_zzzxzzzxx) at(cyc_xyz, meet9_xyyyxxyyy_yyyzyyyzz, U, W)

section The orbit of `xxxyxxxzz ~ yxxxzzyyy` under the twelve maps

ties
  -- `xxxyxxxzz ~ yxxxzzyyy`, in every context `U W` after it: 5 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxxyxxxzz_yxxxzzyyy): U, W in Word : [x x [x y [x x [x z [z U W]]]]] ~ [y x [x x [z z [y y [y U W]]]]]
  -- `xxxyyzzzx ~ yyzzzxzzz`, in every context `U W` after it: 5 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxxyyzzzx_yyzzzxzzz): U, W in Word : [x x [x y [y z [z z [x U W]]]]] ~ [y y [z z [z x [z z [z U W]]]]]
  -- `xxxzxxxyy ~ zxxxyyzzz`, in every context `U W` after it: `meet9_xxxyxxxzz_yxxxzzyyy` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxxzxxxyy_zxxxyyzzz): U, W in Word : [x x [x z [x x [x y [y U W]]]]] ~ [z x [x x [y y [z z [z U W]]]]]
  -- `xxxzzyyyx ~ zzyyyxyyy`, in every context `U W` after it: `meet9_xxxyyzzzx_yyzzzxzzz` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxxzzyyyx_zzyyyxyyy): U, W in Word : [x x [x z [z y [y y [x U W]]]]] ~ [z z [y y [y x [y y [y U W]]]]]
  -- `xxyyyzyyy ~ zzzxxyyyz`, in every context `U W` after it: 5 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxyyyzyyy_zzzxxyyyz): U, W in Word : [x x [y y [y z [y y [y U W]]]]] ~ [z z [z x [x y [y y [z U W]]]]]
  -- `xxzzzyzzz ~ yyyxxzzzy`, in every context `U W` after it: `meet9_xxyyyzyyy_zzzxxyyyz` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxzzzyzzz_yyyxxzzzy): U, W in Word : [x x [z z [z y [z z [z U W]]]]] ~ [y y [y x [x z [z z [y U W]]]]]
  -- `xyyyzzxxx ~ yyyxyyyzz`, in every context `U W` after it: 5 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xyyyzzxxx_yyyxyyyzz): U, W in Word : [x y [y y [z z [x x [x U W]]]]] ~ [y y [y x [y y [y z [z U W]]]]]
  -- `xzzzyyxxx ~ zzzxzzzyy`, in every context `U W` after it: `meet9_xyyyzzxxx_yyyxyyyzz` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xzzzyyxxx_zzzxzzzyy): U, W in Word : [x z [z z [y y [x x [x U W]]]]] ~ [z z [z x [z z [z y [y U W]]]]]
  -- `yyxxxzxxx ~ zzzyyxxxz`, in every context `U W` after it: `meet9_xxyyyzyyy_zzzxxyyyz` read at the relabelling
  -- `swap_xy` (`x` and `y` exchanged), one application
  (meet9_yyxxxzxxx_zzzyyxxxz): U, W in Word : [y y [x x [x z [x x [x U W]]]]] ~ [z z [z y [y x [x x [z U W]]]]]
  -- `yyyzyyyxx ~ zyyyxxzzz`, in every context `U W` after it: `meet9_xxxyxxxzz_yxxxzzyyy` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (meet9_yyyzyyyxx_zyyyxxzzz): U, W in Word : [y y [y z [y y [y x [x U W]]]]] ~ [z y [y y [x x [z z [z U W]]]]]
  -- `yyyzzxxxy ~ zzxxxyxxx`, in every context `U W` after it: `meet9_xxxyyzzzx_yyzzzxzzz` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (meet9_yyyzzxxxy_zzxxxyxxx): U, W in Word : [y y [y z [z x [x x [y U W]]]]] ~ [z z [x x [x y [x x [x U W]]]]]
  -- `yzzzxxyyy ~ zzzyzzzxx`, in every context `U W` after it: `meet9_xyyyzzxxx_yyyxyyyzz` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (meet9_yzzzxxyyy_zzzyzzzxx): U, W in Word : [y z [z z [x x [y y [y U W]]]]] ~ [z z [z y [z z [z x [x U W]]]]]
proof
  (meet9_xxxyxxxzz_yxxxzzyyy) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_meet(tie_N23_x(x, x, [x z z], [z U W]), tie_meet(tie_cong(tie_refl(x), tie_F_yxxx(z), tie_refl([z U W])), tie_N23_x(x, y, [x x z], [z U W]))), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_z(z, z, U, W)), tie_meet(tie_meet(tie_F_xzzz([y U W]), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, U, W)), tie_meet(tie_N23_z(x, z, [z y U], W), tie_meet(tie_cong(tie_refl(x), tie_F_xzzz(U), tie_refl(W)), tie_N23_z(x, x, [z z U], W))))), tie_meet(tie_N23_z(z, z, y, [y U W]), tie_refl([z [z z y] [y U W]])))), tie_meet(tie_N23_z(x, x, z, [z U W]), tie_refl([x [x z z] [z U W]])))), tie_meet(tie_meet(tie_N23_z(x, z, [z y y], [y U W]), tie_meet(tie_cong(tie_refl(x), tie_F_xzzz(y), tie_refl([y U W])), tie_N23_z(x, x, [z z y], [y U W]))), tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, y, [y U W]))))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_x(x, x, z, [z U W])))), tie_meet(tie_F_yxxx([z z [y y [y U W]]]), tie_refl([y x [x x [z z [y y [y U W]]]]])))
  (meet9_xxxyyzzzx_yyzzzxzzz) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, z, [z z [z U W]]), tie_refl([y [y y z] [z z [z U W]]])), tie_meet(tie_F_xyyy([z z [z U W]]), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_z(y, z, [z x U], W), tie_meet(tie_meet(tie_N23_z(y, y, [z z U], W), tie_cong(tie_refl(y), tie_F_yzzz(U), tie_refl(W))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_z(z, z, U, W)))), tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(z, z, U, W))))))), tie_meet(tie_meet(tie_F_xyyy([z z [z z [z U W]]]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, [z z [z U W]])), tie_meet(tie_N23_y(x, y, [y z z], [z z [z U W]]), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl([z z [z U W]])), tie_N23_y(x, x, [y y z], [z z [z U W]]))))), tie_cong(tie_refl(y), tie_refl(y), tie_F_yzzz([z z [z U W]]))))
  (meet9_xxxzxxxyy_zxxxyyzzz) at(swap_yz, meet9_xxxyxxxzz_yxxxzzyyy, U, W)
  (meet9_xxxzzyyyx_zzyyyxyyy) at(swap_yz, meet9_xxxyyzzzx_yyzzzxzzz, U, W)
  (meet9_xxyyyzyyy_zzzxxyyyz) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_F_xyyy([y y [y U W]])), tie_meet(tie_F_zxxx([y y [y y [y U W]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y [y U W]])), tie_meet(tie_N23_x(z, x, [x y y], [y y [y U W]]), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], [y y [y U W]]), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y [y U W]]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, [y y [y U W]]), tie_refl([x [x x y] [y y [y U W]]])), tie_meet(tie_F_zxxx([y y [y U W]]), tie_cong(tie_refl(z), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(y, y, U, W)), tie_meet(tie_meet(tie_N23_y(x, y, [y z U], W), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(U), tie_refl(W)), tie_N23_y(x, x, [y y U], W))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, U, W)))))))))))))
  (meet9_xxzzzyzzz_yyyxxzzzy) at(swap_yz, meet9_xxyyyzyyy_zzzxxyyyz, U, W)
  (meet9_xyyyzzxxx_yyyxyyyzz) tie_meet(tie_meet(tie_F_xyyy([z z [x x [x U W]]]), tie_refl([x y [y y [z z [x x [x U W]]]]])), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(z, z, x, [x U W])), tie_meet(tie_N23_z(y, z, [z x x], [x U W]), tie_meet(tie_meet(tie_N23_z(y, y, [z z x], [x U W]), tie_cong(tie_refl(y), tie_F_yzzz(x), tie_refl([x U W]))), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_F_yzzz([x U W]), tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(z, z, U, W)), tie_meet(tie_N23_z(y, z, [z x U], W), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_N23_z(z, z, U, W)), tie_meet(tie_N23_z(y, y, [z z U], W), tie_cong(tie_refl(y), tie_F_yzzz(U), tie_refl(W)))), tie_meet(tie_N23_z(y, y, z, [z U W]), tie_refl([y [y z z] [z U W]])))))), tie_meet(tie_N23_z(z, z, x, [x U W]), tie_refl([z [z z x] [x U W]])))), tie_meet(tie_N23_y(y, y, [y z z], [z U W]), tie_meet(tie_meet(tie_N23_y(y, x, [y y z], [z U W]), tie_cong(tie_refl(y), tie_F_xyyy(z), tie_refl([z U W]))), tie_cong(tie_refl(y), tie_refl(x), tie_N23_y(y, y, z, [z U W]))))))))))
  (meet9_xzzzyyxxx_zzzxzzzyy) at(swap_yz, meet9_xyyyzzxxx_yyyxyyyzz, U, W)
  (meet9_yyxxxzxxx_zzzyyxxxz) at(swap_xy, meet9_xxyyyzyyy_zzzxxyyyz, U, W)
  (meet9_yyyzyyyxx_zyyyxxzzz) at(cyc_xyz, meet9_xxxyxxxzz_yxxxzzyyy, U, W)
  (meet9_yyyzzxxxy_zzxxxyxxx) at(cyc_xyz, meet9_xxxyyzzzx_yyzzzxzzz, U, W)
  (meet9_yzzzxxyyy_zzzyzzzxx) at(cyc_xyz, meet9_xyyyzzxxx_yyyxyyyzz, U, W)

section The orbit of `xxxyyxxxz ~ yyxxxzyyy` under the twelve maps

ties
  -- `xxxyyxxxz ~ yyxxxzyyy`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxxyyxxxz_yyxxxzyyy): U, W in Word : [x x [x y [y x [x x [z U W]]]]] ~ [y y [x x [x z [y y [y U W]]]]]
  -- `xxxyzzzxx ~ yzzzxxzzz`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxxyzzzxx_yzzzxxzzz): U, W in Word : [x x [x y [z z [z x [x U W]]]]] ~ [y z [z z [x x [z z [z U W]]]]]
  -- `xxxzyyyxx ~ zyyyxxyyy`, in every context `U W` after it: `meet9_xxxyzzzxx_yzzzxxzzz` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxxzyyyxx_zyyyxxyyy): U, W in Word : [x x [x z [y y [y x [x U W]]]]] ~ [z y [y y [x x [y y [y U W]]]]]
  -- `xxxzzxxxy ~ zzxxxyzzz`, in every context `U W` after it: `meet9_xxxyyxxxz_yyxxxzyyy` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxxzzxxxy_zzxxxyzzz): U, W in Word : [x x [x z [z x [x x [y U W]]]]] ~ [z z [x x [x y [z z [z U W]]]]]
  -- `xxyyyzxxx ~ yyyxxyyyz`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxyyyzxxx_yyyxxyyyz): U, W in Word : [x x [y y [y z [x x [x U W]]]]] ~ [y y [y x [x y [y y [z U W]]]]]
  -- `xxzzzyxxx ~ zzzxxzzzy`, in every context `U W` after it: `meet9_xxyyyzxxx_yyyxxyyyz` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxzzzyxxx_zzzxxzzzy): U, W in Word : [x x [z z [z y [x x [x U W]]]]] ~ [z z [z x [x z [z z [y U W]]]]]
  -- `xyyyzzyyy ~ zzzxyyyzz`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xyyyzzyyy_zzzxyyyzz): U, W in Word : [x y [y y [z z [y y [y U W]]]]] ~ [z z [z x [y y [y z [z U W]]]]]
  -- `xzzzyyzzz ~ yyyxzzzyy`, in every context `U W` after it: `meet9_xyyyzzyyy_zzzxyyyzz` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xzzzyyzzz_yyyxzzzyy): U, W in Word : [x z [z z [y y [z z [z U W]]]]] ~ [y y [y x [z z [z y [y U W]]]]]
  -- `yxxxzzxxx ~ zzzyxxxzz`, in every context `U W` after it: `meet9_xyyyzzyyy_zzzxyyyzz` read at the relabelling
  -- `swap_xy` (`x` and `y` exchanged), one application
  (meet9_yxxxzzxxx_zzzyxxxzz): U, W in Word : [y x [x x [z z [x x [x U W]]]]] ~ [z z [z y [x x [x z [z U W]]]]]
  -- `yyyzxxxyy ~ zxxxyyxxx`, in every context `U W` after it: `meet9_xxxyzzzxx_yzzzxxzzz` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (meet9_yyyzxxxyy_zxxxyyxxx): U, W in Word : [y y [y z [x x [x y [y U W]]]]] ~ [z x [x x [y y [x x [x U W]]]]]
  -- `yyyzzyyyx ~ zzyyyxzzz`, in every context `U W` after it: `meet9_xxxyyxxxz_yyxxxzyyy` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (meet9_yyyzzyyyx_zzyyyxzzz): U, W in Word : [y y [y z [z y [y y [x U W]]]]] ~ [z z [y y [y x [z z [z U W]]]]]
  -- `yyzzzxyyy ~ zzzyyzzzx`, in every context `U W` after it: `meet9_xxyyyzxxx_yyyxxyyyz` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (meet9_yyzzzxyyy_zzzyyzzzx): U, W in Word : [y y [z z [z x [y y [y U W]]]]] ~ [z z [z y [y z [z z [x U W]]]]]
proof
  (meet9_xxxyyxxxz_yyxxxzyyy) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y x x], [x U W]), tie_meet(tie_meet(tie_N23_y(x, z, [y y x], [x U W]), tie_cong(tie_refl(x), tie_F_zyyy(x), tie_refl([x U W]))), tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_N23_y(y, y, x, [x U W]), tie_refl([y [y y x] [x U W]])), tie_meet(tie_F_zyyy([x U W]), tie_meet(tie_cong(tie_refl(z), tie_refl(y), tie_N23_x(y, y, U, W)), tie_meet(tie_N23_y(z, y, [y x U], W), tie_meet(tie_meet(tie_N23_y(z, z, [y y U], W), tie_cong(tie_refl(z), tie_F_zyyy(U), tie_refl(W))), tie_cong(tie_refl(z), tie_refl(z), tie_N23_y(y, y, U, W)))))))))), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_x(y, x, [x z U], W), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, U, W)), tie_meet(tie_N23_x(y, y, [x x U], W), tie_cong(tie_refl(y), tie_F_yxxx(U), tie_refl(W)))), tie_meet(tie_N23_x(y, y, x, [x U W]), tie_refl([y [y x x] [x U W]])))), tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, U, W)))))), tie_meet(tie_F_yxxx([z z [y y [y U W]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, [y y [y U W]])), tie_meet(tie_N23_x(y, x, [x z z], [y y [y U W]]), tie_meet(tie_meet(tie_N23_x(y, y, [x x z], [y y [y U W]]), tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl([y y [y U W]]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, z, [y y [y U W]])))))))
  (meet9_xxxyzzzxx_yzzzxxzzz) tie_meet(tie_F_zxxx([z z [z x [x U W]]]), tie_meet(tie_N23_x(z, x, x, [z z [z x [x U W]]]), tie_meet(tie_N12_x(z, x, x, [z z [z x [x U W]]]), tie_meet(tie_cong(tie_refl([z x x]), tie_refl(x), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(z, z, U, W)), tie_meet(tie_N23_z(y, z, [z x U], W), tie_meet(tie_cong(tie_refl(y), tie_F_yzzz(U), tie_refl(W)), tie_N23_z(y, y, [z z U], W)))), tie_F_yzzz([x U W]))), tie_meet(tie_meet(tie_N12_x(z, x, [x y y], [z [z z U] W]), tie_N23_y([z x x], x, y, [z [z z U] W])), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], [z z [z U W]]), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_meet(tie_N23_z(z, z, U, W), tie_refl([z [z z U] W])))), tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_F_zxxx([z z [z U W]]), tie_refl([z x [x x [z z [z U W]]]])), tie_meet(tie_N23_x(x, x, y, [z z [z U W]]), tie_refl([x [x x y] [z z [z U W]]])))), tie_meet(tie_F_yzzz([x x [z z [z U W]]]), tie_refl([y z [z z [x x [z z [z U W]]]]])))))))))
  (meet9_xxxzyyyxx_zyyyxxyyy) at(swap_yz, meet9_xxxyzzzxx_yzzzxxzzz, U, W)
  (meet9_xxxzzxxxy_zzxxxyzzz) at(swap_yz, meet9_xxxyyxxxz_yyxxxzyyy, U, W)
  (meet9_xxyyyzxxx_yyyxxyyyz) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, x, [x [x y U] W]), tie_refl([y [y y x] [x [x y U] W]])), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_cong(tie_refl(y), tie_F_zxxx(U), tie_refl(W)), tie_N23_x(y, z, [x x U], W)), tie_N23_x(y, x, [x y U], W)), tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(x, x, U, W)))))), tie_meet(tie_meet(tie_N23_y(x, y, [y z x], [x x [y U W]]), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(x), tie_N23_y(x, x, U, W)), tie_N23_y(x, x, [y y x], [x [x y U] W]))), tie_meet(tie_meet(tie_F_xyyy([x [x x [y y U]] W]), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_F_zxxx([y U W]), tie_refl([z x [x x [y U W]]])), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(x, y, U, W)), tie_meet(tie_N23_x(x, x, [y y U], W), tie_refl([x [x x [y y U]] W]))))), tie_meet(tie_N23_z(y, y, x, [x x [y U W]]), tie_refl([y [y z x] [x x [y U W]]]))))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(y, x, [x y [y y U]], W), tie_meet(tie_cong(tie_refl(y), tie_F_zxxx([y y U]), tie_refl(W)), tie_N23_x(y, z, [x x [y y U]], W))), tie_cong(tie_refl(y), tie_refl(x), tie_meet(tie_meet(tie_N23_y(x, y, [y z U], W), tie_cong(tie_refl(x), tie_meet(tie_F_xyyy(U), tie_refl([x y [y y U]])), tie_refl(W))), tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, U, W)))))))))
  (meet9_xxzzzyxxx_zzzxxzzzy) at(swap_yz, meet9_xxyyyzxxx_yyyxxyyyz, U, W)
  (meet9_xyyyzzyyy_zzzxyyyzz) tie_meet(tie_meet(tie_F_xyyy([z z [y [y y U] W]]), tie_cong(tie_refl(x), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(z), tie_refl(z), tie_N23_y(y, y, U, W))))), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_N23_y(z, y, [y z U], W), tie_meet(tie_cong(tie_refl(z), tie_F_xyyy(U), tie_refl(W)), tie_N23_y(z, x, [y y U], W)))), tie_meet(tie_N23_z(z, z, y, [y [y z U] W]), tie_refl([z [z z y] [y [y z U] W]]))), tie_meet(tie_F_yzzz([y [y y U] W]), tie_refl([y z [z z [y [y y U] W]]])))), tie_meet(tie_meet(tie_N23_z(y, z, [z x y], [y y [z U W]]), tie_meet(tie_cong(tie_refl(y), tie_F_yzzz(y), tie_N23_z(y, y, U, W)), tie_N23_z(y, y, [z z y], [y [y z U] W]))), tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_F_xyyy([z U W])), tie_meet(tie_N23_x(z, z, y, [y y [z U W]]), tie_refl([z [z x y] [y y [z U W]]])))), tie_F_yzzz([y y [y z [z U W]]])))))
  (meet9_xzzzyyzzz_yyyxzzzyy) at(swap_yz, meet9_xyyyzzyyy_zzzxyyyzz, U, W)
  (meet9_yxxxzzxxx_zzzyxxxzz) at(swap_xy, meet9_xyyyzzyyy_zzzxyyyzz, U, W)
  (meet9_yyyzxxxyy_zxxxyyxxx) at(cyc_xyz, meet9_xxxyzzzxx_yzzzxxzzz, U, W)
  (meet9_yyyzzyyyx_zzyyyxzzz) at(cyc_xyz, meet9_xxxyyxxxz_yyxxxzyyy, U, W)
  (meet9_yyzzzxyyy_zzzyyzzzx) at(cyc_xyz, meet9_xxyyyzxxx_yyyxxyyyz, U, W)

section The orbit of `xxxyyzzzy ~ zzyyyzxxx` under the twelve maps

ties
  -- `xxxyyzzzy ~ zzyyyzxxx`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxxyyzzzy_zzyyyzxxx): U, W in Word : [x x [x y [y z [z z [y U W]]]]] ~ [z z [y y [y z [x x [x U W]]]]]
  -- `xxxyzzzyy ~ zyyyzzxxx`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxxyzzzyy_zyyyzzxxx): U, W in Word : [x x [x y [z z [z y [y U W]]]]] ~ [z y [y y [z z [x x [x U W]]]]]
  -- `xxxzyyyzz ~ yzzzyyxxx`, in every context `U W` after it: `meet9_xxxyzzzyy_zyyyzzxxx` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxxzyyyzz_yzzzyyxxx): U, W in Word : [x x [x z [y y [y z [z U W]]]]] ~ [y z [z z [y y [x x [x U W]]]]]
  -- `xxxzzyyyz ~ yyzzzyxxx`, in every context `U W` after it: `meet9_xxxyyzzzy_zzyyyzxxx` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxxzzyyyz_yyzzzyxxx): U, W in Word : [x x [x z [z y [y y [z U W]]]]] ~ [y y [z z [z y [x x [x U W]]]]]
  -- `xxyyyxzzz ~ zzzyyxxxy`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xxyyyxzzz_zzzyyxxxy): U, W in Word : [x x [y y [y x [z z [z U W]]]]] ~ [z z [z y [y x [x x [y U W]]]]]
  -- `xxzzzxyyy ~ yyyzzxxxz`, in every context `U W` after it: `meet9_xxyyyxzzz_zzzyyxxxy` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xxzzzxyyy_yyyzzxxxz): U, W in Word : [x x [z z [z x [y y [y U W]]]]] ~ [y y [y z [z x [x x [z U W]]]]]
  -- `xyyyxxzzz ~ zzzyxxxyy`, in every context `U W` after it: 6 cube steps; the twin ties the pair too, and a cube
  -- passing a cube with the square does not (in a model)
  (meet9_xyyyxxzzz_zzzyxxxyy): U, W in Word : [x y [y y [x x [z z [z U W]]]]] ~ [z z [z y [x x [x y [y U W]]]]]
  -- `xzzzxxyyy ~ yyyzxxxzz`, in every context `U W` after it: `meet9_xyyyxxzzz_zzzyxxxyy` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (meet9_xzzzxxyyy_yyyzxxxzz): U, W in Word : [x z [z z [x x [y y [y U W]]]]] ~ [y y [y z [x x [x z [z U W]]]]]
  -- `yxxxyyzzz ~ zzzxyyyxx`, in every context `U W` after it: `meet9_xyyyxxzzz_zzzyxxxyy` read at the relabelling
  -- `swap_xy` (`x` and `y` exchanged), one application
  (meet9_yxxxyyzzz_zzzxyyyxx): U, W in Word : [y x [x x [y y [z z [z U W]]]]] ~ [z z [z x [y y [y x [x U W]]]]]
  -- `yyxxxyzzz ~ zzzxxyyyx`, in every context `U W` after it: `meet9_xxyyyxzzz_zzzyyxxxy` read at the relabelling
  -- `swap_xy` (`x` and `y` exchanged), one application
  (meet9_yyxxxyzzz_zzzxxyyyx): U, W in Word : [y y [x x [x y [z z [z U W]]]]] ~ [z z [z x [x y [y y [x U W]]]]]
  -- `yyyxxzzzx ~ zzxxxzyyy`, in every context `U W` after it: `meet9_xxxyyzzzy_zzyyyzxxx` read at the relabelling
  -- `swap_xy` (`x` and `y` exchanged), one application
  (meet9_yyyxxzzzx_zzxxxzyyy): U, W in Word : [y y [y x [x z [z z [x U W]]]]] ~ [z z [x x [x z [y y [y U W]]]]]
  -- `yyyxzzzxx ~ zxxxzzyyy`, in every context `U W` after it: `meet9_xxxyzzzyy_zyyyzzxxx` read at the relabelling
  -- `swap_xy` (`x` and `y` exchanged), one application
  (meet9_yyyxzzzxx_zxxxzzyyy): U, W in Word : [y y [y x [z z [z x [x U W]]]]] ~ [z x [x x [z z [y y [y U W]]]]]
proof
  (meet9_xxxyyzzzy_zzyyyzxxx) tie_meet(tie_F_zxxx([y z [z z [y U W]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, z, [z z [y U W]])), tie_meet(tie_N23_x(z, x, [x y z], [z z [y U W]]), tie_meet(tie_meet(tie_N23_x(z, z, [x x z], [z z [y U W]]), tie_cong(tie_refl(z), tie_F_zxxx(z), tie_refl([z z [y U W]]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, z, [z z [y U W]]), tie_refl([x [x x z] [z z [y U W]]])), tie_meet(tie_F_yxxx([z z [y U W]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, [y U W])), tie_meet(tie_N23_x(y, x, [x z z], [y U W]), tie_meet(tie_meet(tie_N23_x(y, y, [x x z], [y U W]), tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl([y U W]))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, [y U W]), tie_refl([x [x x z] [y U W]])), tie_meet(tie_F_yxxx([y U W]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_y(x, x, U, W)), tie_meet(tie_N23_x(y, x, [x y U], W), tie_meet(tie_meet(tie_N23_x(y, z, [x x U], W), tie_cong(tie_refl(y), tie_F_zxxx(U), tie_refl(W))), tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(x, x, U, W))))))))))))))))))
  (meet9_xxxyzzzyy_zyyyzzxxx) tie_meet(tie_F_zxxx([z z [z y [y U W]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_z(x, x, z, [z y [y U W]])), tie_meet(tie_N23_x(z, x, [x z z], [z y [y U W]]), tie_meet(tie_meet(tie_N23_x(z, y, [x x z], [z y [y U W]]), tie_cong(tie_refl(z), tie_F_yxxx(z), tie_refl([z y [y U W]]))), tie_cong(tie_refl(z), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, [z y [y U W]]), tie_refl([x [x x z] [z y [y U W]]])), tie_meet(tie_F_yxxx([z y [y U W]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, y, [y U W])), tie_meet(tie_N23_x(y, x, [x z y], [y U W]), tie_meet(tie_meet(tie_N23_x(y, y, [x x y], [y U W]), tie_cong(tie_refl(y), tie_F_yxxx(y), tie_refl([y U W]))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, y, [y U W]), tie_refl([x [x x y] [y U W]])), tie_meet(tie_F_zxxx([y U W]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, U, W)), tie_meet(tie_N23_x(z, x, [x y U], W), tie_meet(tie_meet(tie_N23_x(z, z, [x x U], W), tie_cong(tie_refl(z), tie_F_zxxx(U), tie_refl(W))), tie_cong(tie_refl(z), tie_refl(z), tie_N23_x(x, x, U, W))))))))))))))))))
  (meet9_xxxzyyyzz_yzzzyyxxx) at(swap_yz, meet9_xxxyzzzyy_zyyyzzxxx, U, W)
  (meet9_xxxzzyyyz_yyzzzyxxx) at(swap_yz, meet9_xxxyyzzzy_zzyyyzxxx, U, W)
  (meet9_xxyyyxzzz_zzzyyxxxy) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_meet(tie_F_yzzz([x x [y U W]]), tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(z, z, x, [y U W])), tie_meet(tie_N23_z(y, z, [z x x], [y U W]), tie_meet(tie_cong(tie_refl(y), tie_F_yzzz(x), tie_refl([y U W])), tie_N23_z(y, y, [z z x], [y U W]))))), tie_meet(tie_N23_z(z, z, x, [x x [y U W]]), tie_refl([z [z z x] [x x [y U W]]]))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_F_yzzz([y U W]), tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_N23_y(z, z, U, W)), tie_meet(tie_N23_z(y, z, [z y U], W), tie_meet(tie_cong(tie_refl(y), tie_F_xzzz(U), tie_refl(W)), tie_N23_z(y, x, [z z U], W))))), tie_meet(tie_N23_z(z, z, x, [y U W]), tie_refl([z [z z x] [y U W]]))), tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(z, z, U, W)))))), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, x, [x x [y U W]])), tie_meet(tie_N23_z(x, z, [z y x], [x x [y U W]]), tie_meet(tie_cong(tie_refl(x), tie_F_xzzz(x), tie_refl([x x [y U W]])), tie_N23_z(x, x, [z z x], [x x [y U W]])))), tie_F_xzzz([y x [x x [y U W]]])))
  (meet9_xxzzzxyyy_yyyzzxxxz) at(swap_yz, meet9_xxyyyxzzz_zzzyyxxxy, U, W)
  (meet9_xyyyxxzzz_zzzyxxxyy) tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_F_yzzz([x y [y U W]]), tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(z, z, y, [y U W])), tie_meet(tie_N23_z(y, z, [z x y], [y U W]), tie_meet(tie_cong(tie_refl(y), tie_F_yzzz(y), tie_refl([y U W])), tie_N23_z(y, y, [z z y], [y U W]))))), tie_meet(tie_N23_z(z, z, x, [x y [y U W]]), tie_refl([z [z z x] [x y [y U W]]]))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_F_xzzz([y U W]), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, U, W)), tie_meet(tie_N23_z(x, z, [z y U], W), tie_meet(tie_cong(tie_refl(x), tie_F_xzzz(U), tie_refl(W)), tie_N23_z(x, x, [z z U], W))))), tie_meet(tie_N23_z(z, z, y, [y U W]), tie_refl([z [z z y] [y U W]]))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_z(z, z, U, W)))))), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_x(z, z, x, [x y [y U W]])), tie_meet(tie_N23_z(x, z, [z x x], [x y [y U W]]), tie_meet(tie_cong(tie_refl(x), tie_F_yzzz(x), tie_refl([x y [y U W]])), tie_N23_z(x, y, [z z x], [x y [y U W]])))), tie_F_xzzz([x x [x y [y U W]]])))
  (meet9_xzzzxxyyy_yyyzxxxzz) at(swap_yz, meet9_xyyyxxzzz_zzzyxxxyy, U, W)
  (meet9_yxxxyyzzz_zzzxyyyxx) at(swap_xy, meet9_xyyyxxzzz_zzzyxxxyy, U, W)
  (meet9_yyxxxyzzz_zzzxxyyyx) at(swap_xy, meet9_xxyyyxzzz_zzzyyxxxy, U, W)
  (meet9_yyyxxzzzx_zzxxxzyyy) at(swap_xy, meet9_xxxyyzzzy_zzyyyzxxx, U, W)
  (meet9_yyyxzzzxx_zxxxzzyyy) at(swap_xy, meet9_xxxyzzzyy_zyyyzzxxx, U, W)
