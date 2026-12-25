-- T++ 0.1
module Q6
uses Prelude3

-- # The cube law's derived rules
--
-- Over `Prelude3`, which writes the word and the law, each rule a hypothesis over a relation `R`. Nothing here is assumed: every statement is a
-- theorem of those rules, each proof a chain read at the same relation and the same rules as its premises.
--
-- * The derived rules: `tie_back`, `tie_trans`, the lift at each letter `tie_lift_*`, `tie_push`.
-- * Each cube clause read the other way (`tie_F_*`, `tie_B_*` with the sides exchanged).
--
-- Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.

horn tie_back

horn tie_trans

horn tie_lift_x

horn tie_lift_y

horn tie_lift_z

horn tie_push

section The relabellings of the frame: each rule of the law read with its letters relabelled is a rule of the law, so a theorem read at a relabelling is one application

frame swap_yz: x, z, y
  image tie_N12_x := tie_N12_x
  image tie_N12_y := tie_N12_z
  image tie_N12_z := tie_N12_y
  image tie_N23_x := tie_N23_x
  image tie_N23_y := tie_N23_z
  image tie_N23_z := tie_N23_y
  image tie_F_yxxx := tie_F_zxxx
  image tie_F_zxxx := tie_F_yxxx
  image tie_F_xyyy := tie_F_xzzz
  image tie_F_zyyy := tie_F_yzzz
  image tie_F_xzzz := tie_F_xyyy
  image tie_F_yzzz := tie_F_zyyy
  image tie_B_yxxx := tie_B_zxxx
  image tie_B_zxxx := tie_B_yxxx
  image tie_B_xyyy := tie_B_xzzz
  image tie_B_zyyy := tie_B_yzzz
  image tie_B_xzzz := tie_B_xyyy
  image tie_B_yzzz := tie_B_zyyy
  image tie_SF_x_y := tie_SF_x_z
  image tie_SF_x_z := tie_SF_x_y
  image tie_SF_y_x := tie_SF_z_x
  image tie_SF_y_z := tie_SF_z_y
  image tie_SF_z_x := tie_SF_y_x
  image tie_SF_z_y := tie_SF_y_z
  image tie_SB_x_y := tie_SB_x_z
  image tie_SB_x_z := tie_SB_x_y
  image tie_SB_y_x := tie_SB_z_x
  image tie_SB_y_z := tie_SB_z_y
  image tie_SB_z_x := tie_SB_y_x
  image tie_SB_z_y := tie_SB_y_z

frame swap_xz: z, y, x
  image tie_N12_x := tie_N12_z
  image tie_N12_y := tie_N12_y
  image tie_N12_z := tie_N12_x
  image tie_N23_x := tie_N23_z
  image tie_N23_y := tie_N23_y
  image tie_N23_z := tie_N23_x
  image tie_F_yxxx := tie_F_yzzz
  image tie_F_zxxx := tie_F_xzzz
  image tie_F_xyyy := tie_F_zyyy
  image tie_F_zyyy := tie_F_xyyy
  image tie_F_xzzz := tie_F_zxxx
  image tie_F_yzzz := tie_F_yxxx
  image tie_B_yxxx := tie_B_yzzz
  image tie_B_zxxx := tie_B_xzzz
  image tie_B_xyyy := tie_B_zyyy
  image tie_B_zyyy := tie_B_xyyy
  image tie_B_xzzz := tie_B_zxxx
  image tie_B_yzzz := tie_B_yxxx
  image tie_SF_x_y := tie_SF_z_y
  image tie_SF_x_z := tie_SF_z_x
  image tie_SF_y_x := tie_SF_y_z
  image tie_SF_y_z := tie_SF_y_x
  image tie_SF_z_x := tie_SF_x_z
  image tie_SF_z_y := tie_SF_x_y
  image tie_SB_x_y := tie_SB_z_y
  image tie_SB_x_z := tie_SB_z_x
  image tie_SB_y_x := tie_SB_y_z
  image tie_SB_y_z := tie_SB_y_x
  image tie_SB_z_x := tie_SB_x_z
  image tie_SB_z_y := tie_SB_x_y

frame swap_xy: y, x, z
  image tie_N12_x := tie_N12_y
  image tie_N12_y := tie_N12_x
  image tie_N12_z := tie_N12_z
  image tie_N23_x := tie_N23_y
  image tie_N23_y := tie_N23_x
  image tie_N23_z := tie_N23_z
  image tie_F_yxxx := tie_F_xyyy
  image tie_F_zxxx := tie_F_zyyy
  image tie_F_xyyy := tie_F_yxxx
  image tie_F_zyyy := tie_F_zxxx
  image tie_F_xzzz := tie_F_yzzz
  image tie_F_yzzz := tie_F_xzzz
  image tie_B_yxxx := tie_B_xyyy
  image tie_B_zxxx := tie_B_zyyy
  image tie_B_xyyy := tie_B_yxxx
  image tie_B_zyyy := tie_B_zxxx
  image tie_B_xzzz := tie_B_yzzz
  image tie_B_yzzz := tie_B_xzzz
  image tie_SF_x_y := tie_SF_y_x
  image tie_SF_x_z := tie_SF_y_z
  image tie_SF_y_x := tie_SF_x_y
  image tie_SF_y_z := tie_SF_x_z
  image tie_SF_z_x := tie_SF_z_y
  image tie_SF_z_y := tie_SF_z_x
  image tie_SB_x_y := tie_SB_y_x
  image tie_SB_x_z := tie_SB_y_z
  image tie_SB_y_x := tie_SB_x_y
  image tie_SB_y_z := tie_SB_x_z
  image tie_SB_z_x := tie_SB_z_y
  image tie_SB_z_y := tie_SB_z_x

frame cyc_xyz: y, z, x
  image tie_N12_x := tie_N12_y
  image tie_N12_y := tie_N12_z
  image tie_N12_z := tie_N12_x
  image tie_N23_x := tie_N23_y
  image tie_N23_y := tie_N23_z
  image tie_N23_z := tie_N23_x
  image tie_F_yxxx := tie_F_zyyy
  image tie_F_zxxx := tie_F_xyyy
  image tie_F_xyyy := tie_F_yzzz
  image tie_F_zyyy := tie_F_xzzz
  image tie_F_xzzz := tie_F_yxxx
  image tie_F_yzzz := tie_F_zxxx
  image tie_B_yxxx := tie_B_zyyy
  image tie_B_zxxx := tie_B_xyyy
  image tie_B_xyyy := tie_B_yzzz
  image tie_B_zyyy := tie_B_xzzz
  image tie_B_xzzz := tie_B_yxxx
  image tie_B_yzzz := tie_B_zxxx
  image tie_SF_x_y := tie_SF_y_z
  image tie_SF_x_z := tie_SF_y_x
  image tie_SF_y_x := tie_SF_z_y
  image tie_SF_y_z := tie_SF_z_x
  image tie_SF_z_x := tie_SF_x_y
  image tie_SF_z_y := tie_SF_x_z
  image tie_SB_x_y := tie_SB_y_z
  image tie_SB_x_z := tie_SB_y_x
  image tie_SB_y_x := tie_SB_z_y
  image tie_SB_y_z := tie_SB_z_x
  image tie_SB_z_x := tie_SB_x_y
  image tie_SB_z_y := tie_SB_x_z

frame cyc_xzy: z, x, y
  image tie_N12_x := tie_N12_z
  image tie_N12_y := tie_N12_x
  image tie_N12_z := tie_N12_y
  image tie_N23_x := tie_N23_z
  image tie_N23_y := tie_N23_x
  image tie_N23_z := tie_N23_y
  image tie_F_yxxx := tie_F_xzzz
  image tie_F_zxxx := tie_F_yzzz
  image tie_F_xyyy := tie_F_zxxx
  image tie_F_zyyy := tie_F_yxxx
  image tie_F_xzzz := tie_F_zyyy
  image tie_F_yzzz := tie_F_xyyy
  image tie_B_yxxx := tie_B_xzzz
  image tie_B_zxxx := tie_B_yzzz
  image tie_B_xyyy := tie_B_zxxx
  image tie_B_zyyy := tie_B_yxxx
  image tie_B_xzzz := tie_B_zyyy
  image tie_B_yzzz := tie_B_xyyy
  image tie_SF_x_y := tie_SF_z_x
  image tie_SF_x_z := tie_SF_z_y
  image tie_SF_y_x := tie_SF_x_z
  image tie_SF_y_z := tie_SF_x_y
  image tie_SF_z_x := tie_SF_y_z
  image tie_SF_z_y := tie_SF_y_x
  image tie_SB_x_y := tie_SB_z_x
  image tie_SB_x_z := tie_SB_z_y
  image tie_SB_y_x := tie_SB_x_z
  image tie_SB_y_z := tie_SB_x_y
  image tie_SB_z_x := tie_SB_y_z
  image tie_SB_z_y := tie_SB_y_x

section P1 read the other way

ties
  (tie_F_xxxz): w in Word : [x x [x z w]] ~ [y x [x x w]]
  (tie_B_xxxz): w in Word : [[w x x] x z] ~ [[w y x] x x]
  -- `tie_F_xxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (tie_F_xxxy): w in Word : [x x [x y w]] ~ [z x [x x w]]
  -- `tie_B_xxxz` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (tie_B_xxxy): w in Word : [[w x x] x y] ~ [[w z x] x x]
  -- `tie_F_xxxz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (tie_F_yyyz): w in Word : [y y [y z w]] ~ [x y [y y w]]
  -- `tie_B_xxxz` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (tie_B_yyyz): w in Word : [[w y y] y z] ~ [[w x y] y y]
  -- `tie_F_xxxz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (tie_F_yyyx): w in Word : [y y [y x w]] ~ [z y [y y w]]
  -- `tie_B_xxxz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (tie_B_yyyx): w in Word : [[w y y] y x] ~ [[w z y] y y]
  -- `tie_F_xxxz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application
  (tie_F_zzzy): w in Word : [z z [z y w]] ~ [x z [z z w]]
  -- `tie_B_xxxz` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application
  (tie_B_zzzy): w in Word : [[w z z] z y] ~ [[w x z] z z]
  -- `tie_F_xxxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (tie_F_zzzx): w in Word : [z z [z x w]] ~ [y z [z z w]]
  -- `tie_B_xxxz` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (tie_B_zzzx): w in Word : [[w z z] z x] ~ [[w y z] z z]
proof
  (tie_F_xxxz) tie_back(tie_F_yxxx(w))
  (tie_B_xxxz) tie_back(tie_B_yxxx(w))
  (tie_F_xxxy) at(swap_yz, tie_F_xxxz, w)
  (tie_B_xxxy) at(swap_yz, tie_B_xxxz, w)
  (tie_F_yyyz) at(swap_xy, tie_F_xxxz, w)
  (tie_B_yyyz) at(swap_xy, tie_B_xxxz, w)
  (tie_F_yyyx) at(cyc_xyz, tie_F_xxxz, w)
  (tie_B_yyyx) at(cyc_xyz, tie_B_xxxz, w)
  (tie_F_zzzy) at(cyc_xzy, tie_F_xxxz, w)
  (tie_B_zzzy) at(cyc_xzy, tie_B_xxxz, w)
  (tie_F_zzzx) at(swap_xz, tie_F_xxxz, w)
  (tie_B_zzzx) at(swap_xz, tie_B_xxxz, w)
