-- T++ 0.1
module Q6
uses Prelude3

-- # The cube law's derived rules, the clauses behind, and the square
--
-- Over `Prelude3`, which writes the word and the law, each rule a hypothesis over a relation `R`. Nothing here is assumed: every statement is a
-- theorem of those rules, each proof a chain read at the same relation and the same rules as its premises.
--
-- * The derived rules: `tie_back`, `tie_trans`, the lift at each letter `tie_lift_*`, `tie_push`.
-- * **The six cube clauses behind every word** (`tie_B_*`): a doubled letter put behind both sides, the nesting at
--   letters, the front clause, and the pull-back along the doubled letter behind (D').
-- * Each cube clause read the other way (`tie_F_*`, `tie_B_*` with the sides exchanged).
-- * **The square at every pair of letters** (`tie_SF_*`, `tie_SB_*`), in front of every word and behind every word:
--   `a^4.p^6 ~ a^4.q^6` by nine cube steps that keep the word, `a` the third letter, then the pull-back along the doubled `a`
--   twice, in front (D) or behind (D'); each other pair by the reverse.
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
  image tie_pbF_x := tie_pbF_x
  image tie_pbF_y := tie_pbF_z
  image tie_pbF_z := tie_pbF_y
  image tie_pbB_x := tie_pbB_x
  image tie_pbB_y := tie_pbB_z
  image tie_pbB_z := tie_pbB_y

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
  image tie_pbF_x := tie_pbF_z
  image tie_pbF_y := tie_pbF_y
  image tie_pbF_z := tie_pbF_x
  image tie_pbB_x := tie_pbB_z
  image tie_pbB_y := tie_pbB_y
  image tie_pbB_z := tie_pbB_x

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
  image tie_pbF_x := tie_pbF_y
  image tie_pbF_y := tie_pbF_x
  image tie_pbF_z := tie_pbF_z
  image tie_pbB_x := tie_pbB_y
  image tie_pbB_y := tie_pbB_x
  image tie_pbB_z := tie_pbB_z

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
  image tie_pbF_x := tie_pbF_y
  image tie_pbF_y := tie_pbF_z
  image tie_pbF_z := tie_pbF_x
  image tie_pbB_x := tie_pbB_y
  image tie_pbB_y := tie_pbB_z
  image tie_pbB_z := tie_pbB_x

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
  image tie_pbF_x := tie_pbF_z
  image tie_pbF_y := tie_pbF_x
  image tie_pbF_z := tie_pbF_y
  image tie_pbB_x := tie_pbB_z
  image tie_pbB_y := tie_pbB_x
  image tie_pbB_z := tie_pbB_y

section P1 behind: the six cube clauses behind every word, from the front ones and the pull-back behind (D')

ties
  -- the cube clause behind every word, `w.y.xxx ~ w.xxx.z`: a doubled `x` put behind both sides, the nesting at letters, the front clause at `x`, and the pull-back along the doubled `x` behind
  (tie_B_yxxx): w in Word : [[w y x] x x] ~ [[w x x] x z]
  -- the cube clause behind every word, `w.z.xxx ~ w.xxx.y`: `tie_B_yxxx` read at the relabelling `swap_yz` (`y` and
  -- `z` exchanged), one application
  (tie_B_zxxx): w in Word : [[w z x] x x] ~ [[w x x] x y]
  -- the cube clause behind every word, `w.x.yyy ~ w.yyy.z`: `tie_B_yxxx` read at the relabelling `swap_xy` (`x` and
  -- `y` exchanged), one application
  (tie_B_xyyy): w in Word : [[w x y] y y] ~ [[w y y] y z]
  -- the cube clause behind every word, `w.z.yyy ~ w.yyy.x`: `tie_B_yxxx` read at the relabelling `cyc_xyz` (`x` read
  -- as `y`, `y` as `z`, `z` as `x`), one application
  (tie_B_zyyy): w in Word : [[w z y] y y] ~ [[w y y] y x]
  -- the cube clause behind every word, `w.x.zzz ~ w.zzz.y`: `tie_B_yxxx` read at the relabelling `cyc_xzy` (`x` read
  -- as `z`, `y` as `x`, `z` as `y`), one application
  (tie_B_xzzz): w in Word : [[w x z] z z] ~ [[w z z] z y]
  -- the cube clause behind every word, `w.y.zzz ~ w.zzz.x`: `tie_B_yxxx` read at the relabelling `swap_xz` (`x` and
  -- `z` exchanged), one application
  (tie_B_yzzz): w in Word : [[w y z] z z] ~ [[w z z] z x]
proof
  (tie_B_yxxx) tie_pbB_x(tie_meet(tie_meet(tie_cong(tie_refl(w), tie_F_yxxx(x), tie_refl(x)), tie_meet(tie_N12_x(w, y, [x x x], x), tie_meet(tie_N12_x([w y x], x, x, x), tie_refl([[[w y x] x x] x x])))), tie_meet(tie_N12_x(w, x, [x z x], x), tie_meet(tie_N12_z([w x x], x, x, x), tie_refl([[[w x x] x z] x x])))))
  (tie_B_zxxx) at(swap_yz, tie_B_yxxx, w)
  (tie_B_xyyy) at(swap_xy, tie_B_yxxx, w)
  (tie_B_zyyy) at(cyc_xyz, tie_B_yxxx, w)
  (tie_B_xzzz) at(cyc_xzy, tie_B_yxxx, w)
  (tie_B_yzzz) at(swap_xz, tie_B_yxxx, w)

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
  (tie_B_xxxz) tie_pbB_x(tie_meet(tie_meet(tie_N12_x(w, x, [x z x], x), tie_meet(tie_N12_z([w x x], x, x, x), tie_refl([[[w x x] x z] x x]))), tie_meet(tie_cong(tie_refl(w), tie_F_yxxx(x), tie_refl(x)), tie_meet(tie_N12_x(w, y, [x x x], x), tie_meet(tie_N12_x([w y x], x, x, x), tie_refl([[[w y x] x x] x x]))))))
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

section The square at every pair of letters, in front and behind: nine cube steps that keep the word, then the pull-back along a doubled letter twice (D in front, D' behind)

ties
  -- the square in front of every word: `yyyyyy ~ zzzzzz`, by `x.xxx.yyyyyy ~ x.xxx.zzzzzz` (9 cube steps, the word kept) and the pull-back along the pair `xx` twice
  (tie_SF_y_z): W in Word : [y y [y y [y y W]]] ~ [z z [z z [z z W]]]
  (tie_SF_z_y): W in Word : [z z [z z [z z W]]] ~ [y y [y y [y y W]]]
  -- the square behind every word: `yyyyyy ~ zzzzzz`, by `yyyyyy.xxx.x ~ zzzzzz.xxx.x` (9 cube steps, the word kept) and the pull-back along the pair `xx` twice
  (tie_SB_y_z): W in Word : [[[W y y] y y] y y] ~ [[[W z z] z z] z z]
  (tie_SB_z_y): W in Word : [[[W z z] z z] z z] ~ [[[W y y] y y] y y]
  -- the square in front of every word: `xxxxxx ~ zzzzzz`, by `y.yyy.xxxxxx ~ y.yyy.zzzzzz` (9 cube steps, the word kept) and the pull-back along the pair `yy` twice
  (tie_SF_x_z): W in Word : [x x [x x [x x W]]] ~ [z z [z z [z z W]]]
  (tie_SF_z_x): W in Word : [z z [z z [z z W]]] ~ [x x [x x [x x W]]]
  -- the square behind every word: `tie_SB_z_y` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as
  -- `x`), one application
  (tie_SB_x_z): W in Word : [[[W x x] x x] x x] ~ [[[W z z] z z] z z]
  -- `tie_SB_y_z` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (tie_SB_z_x): W in Word : [[[W z z] z z] z z] ~ [[[W x x] x x] x x]
  -- the square in front of every word: `tie_SF_x_z` read at the relabelling `swap_yz` (`y` and `z` exchanged), one
  -- application
  (tie_SF_x_y): W in Word : [x x [x x [x x W]]] ~ [y y [y y [y y W]]]
  -- `tie_SF_z_x` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (tie_SF_y_x): W in Word : [y y [y y [y y W]]] ~ [x x [x x [x x W]]]
  -- the square behind every word: `tie_SB_z_y` read at the relabelling `swap_xz` (`x` and `z` exchanged), one
  -- application
  (tie_SB_x_y): W in Word : [[[W x x] x x] x x] ~ [[[W y y] y y] y y]
  -- `tie_SB_y_z` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (tie_SB_y_x): W in Word : [[[W y y] y y] y y] ~ [[[W x x] x x] x x]
proof
  (tie_SF_y_z) tie_pbF_x(tie_pbF_x(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(x, x, y, [y y [y y W]])), tie_meet(tie_N23_x(x, x, [x y y], [y y [y y W]]), tie_meet(tie_meet(tie_N23_x(x, z, [x x y], [y y [y y W]]), tie_cong(tie_refl(x), tie_F_zxxx(y), tie_refl([y y [y y W]]))), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_F_zxxx([y y [y y W]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y W])), tie_meet(tie_N23_x(z, x, [x y y], [y y W]), tie_meet(tie_meet(tie_N23_x(z, z, [x x y], [y y W]), tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y W]))), tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_y(y, y, z, W), tie_refl([y [y y z] W])), tie_meet(tie_F_xyyy(W), tie_refl([x y [y y W]])))), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, W)), tie_meet(tie_N23_y(x, y, [y z z], W), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl(W)), tie_N23_y(x, x, [y y z], W)))), tie_F_xyyy([z z W]))), tie_meet(tie_N23_x(x, x, y, [y y W]), tie_refl([x [x x y] [y y W]])))), tie_meet(tie_N23_y(z, z, y, [y z [z z W]]), tie_refl([z [z y y] [y z [z z W]]]))))))), tie_meet(tie_N23_x(x, x, y, [y y [y y W]]), tie_refl([x [x x y] [y y [y y W]]])))), tie_meet(tie_N23_z(x, z, [z y y], [y z [z z W]]), tie_meet(tie_meet(tie_N23_z(x, x, [z z y], [y z [z z W]]), tie_cong(tie_refl(x), tie_F_xzzz(y), tie_refl([y z [z z W]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(z, z, y, [y z [z z W]]), tie_refl([z [z z y] [y z [z z W]]])), tie_meet(tie_F_xzzz([y z [z z W]]), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, z, [z z W])), tie_meet(tie_N23_z(x, z, [z y z], [z z W]), tie_meet(tie_meet(tie_N23_z(x, x, [z z z], [z z W]), tie_cong(tie_refl(x), tie_F_xzzz(z), tie_refl([z z W]))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_z(z, z, z, [z z W]))))))))))))))))
  (tie_SF_z_y) tie_pbF_x(tie_pbF_x(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_meet(tie_F_xzzz([y z [z z W]]), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, z, [z z W])), tie_meet(tie_N23_z(x, z, [z y z], [z z W]), tie_meet(tie_cong(tie_refl(x), tie_F_xzzz(z), tie_refl([z z W])), tie_N23_z(x, x, [z z z], [z z W]))))), tie_meet(tie_N23_z(z, z, y, [y z [z z W]]), tie_refl([z [z z y] [y z [z z W]]]))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_z(z, z, z, [z z W])))), tie_meet(tie_meet(tie_N23_z(x, z, [z y y], [y z [z z W]]), tie_meet(tie_cong(tie_refl(x), tie_F_xzzz(y), tie_refl([y z [z z W]])), tie_N23_z(x, x, [z z y], [y z [z z W]]))), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_meet(tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, W)), tie_meet(tie_N23_y(x, y, [y z z], W), tie_meet(tie_meet(tie_N23_y(x, x, [y y z], W), tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl(W))), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_F_xyyy(W), tie_refl([x y [y y W]])), tie_meet(tie_N23_y(y, y, z, W), tie_refl([y [y y z] W])))), tie_meet(tie_N23_x(x, x, y, [y y W]), tie_refl([x [x x y] [y y W]])))))), tie_F_xyyy([z z W]))), tie_meet(tie_meet(tie_F_zxxx([y y [y y W]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y W])), tie_meet(tie_N23_x(z, x, [x y y], [y y W]), tie_meet(tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y W])), tie_N23_x(z, z, [x x y], [y y W]))))), tie_meet(tie_N23_x(x, x, y, [y y [y y W]]), tie_refl([x [x x y] [y y [y y W]]])))), tie_meet(tie_N23_y(z, z, y, [y z [z z W]]), tie_refl([z [z y y] [y z [z z W]]])))), tie_meet(tie_meet(tie_N23_x(x, x, [x y y], [y y [y y W]]), tie_meet(tie_cong(tie_refl(x), tie_F_zxxx(y), tie_refl([y y [y y W]])), tie_N23_x(x, z, [x x y], [y y [y y W]]))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(x, x, y, [y y [y y W]]))))))))
  (tie_SB_y_z) tie_pbB_x(tie_pbB_x(tie_meet(tie_meet(tie_N23_y(W, y, y, [y y [y x [x x x]]]), tie_meet(tie_N12_y(W, y, y, [y y [y x [x x x]]]), tie_meet(tie_N23_y([W y y], y, y, [y x [x x x]]), tie_meet(tie_N12_y([W y y], y, y, [y x [x x x]]), tie_meet(tie_N23_y([[W y y] y y], y, x, [x x x]), tie_meet(tie_N12_y([[W y y] y y], y, x, [x x x]), tie_meet(tie_N23_x([[[W y y] y y] y y], x, x, x), tie_meet(tie_N12_x([[[W y y] y y] y y], x, x, x), tie_refl([[[[[W y y] y y] y y] x x] x x]))))))))), tie_meet(tie_cong(tie_refl(W), tie_refl(y), tie_meet(tie_meet(tie_N23_x(y, y, x, [x z [z z x]]), tie_refl([y [y x x] [x z [z z x]]])), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, x)), tie_meet(tie_N23_x(y, x, [x z z], x), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl(x)), tie_N23_x(y, y, [x x z], x)))), tie_F_yxxx([z z x])), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, x), tie_refl([x [x x z] x])), tie_meet(tie_F_yxxx(x), tie_refl([y x [x x x]])))))))), tie_meet(tie_N23_y(W, y, [y x x], [x z [z z x]]), tie_meet(tie_meet(tie_N23_y(W, z, [y y x], [x z [z z x]]), tie_cong(tie_refl(W), tie_F_zyyy(x), tie_refl([x z [z z x]]))), tie_meet(tie_cong(tie_refl(W), tie_refl(z), tie_meet(tie_meet(tie_F_zyyy([x z [z z x]]), tie_meet(tie_cong(tie_refl(z), tie_refl(y), tie_N23_x(y, y, z, [z z x])), tie_meet(tie_N23_y(z, y, [y x z], [z z x]), tie_meet(tie_meet(tie_N23_y(z, z, [y y z], [z z x]), tie_cong(tie_refl(z), tie_F_zyyy(z), tie_refl([z z x]))), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_y(y, y, z, [z z x]), tie_refl([y [y y z] [z z x]])), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_z(z, z, x, x), tie_refl([z [z z x] x])), tie_meet(tie_F_yzzz(x), tie_refl([y z [z z x]])))), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(z, z, x, x)), tie_meet(tie_N23_z(y, z, [z x x], x), tie_meet(tie_cong(tie_refl(y), tie_F_yzzz(x), tie_refl(x)), tie_N23_z(y, y, [z z x], x)))), tie_F_yzzz([x x x]))))))))), tie_meet(tie_N23_y(y, y, x, [x z [z z x]]), tie_refl([y [y y x] [x z [z z x]]])))), tie_meet(tie_N23_z(W, z, z, [z z [z x [x x x]]]), tie_meet(tie_N12_z(W, z, z, [z z [z x [x x x]]]), tie_meet(tie_N23_z([W z z], z, z, [z x [x x x]]), tie_meet(tie_N12_z([W z z], z, z, [z x [x x x]]), tie_meet(tie_N23_z([[W z z] z z], z, x, [x x x]), tie_meet(tie_N12_z([[W z z] z z], z, x, [x x x]), tie_meet(tie_N23_x([[[W z z] z z] z z], x, x, x), tie_meet(tie_N12_x([[[W z z] z z] z z], x, x, x), tie_refl([[[[[W z z] z z] z z] x x] x x]))))))))))))))))
  (tie_SB_z_y) tie_pbB_x(tie_pbB_x(tie_meet(tie_meet(tie_N12_z([W z z], z, [z z [x x x]], x), tie_meet(tie_N12_z([[W z z] z z], z, [x x x], x), tie_meet(tie_N12_x([[[W z z] z z] z z], x, x, x), tie_refl([[[[[W z z] z z] z z] x x] x x])))), tie_meet(tie_cong(tie_refl([W z z]), tie_meet(tie_meet(tie_N23_z(z, z, [z x x], x), tie_meet(tie_cong(tie_refl(z), tie_F_yzzz(x), tie_refl(x)), tie_N23_z(z, y, [z z x], x))), tie_cong(tie_refl(z), tie_refl(z), tie_N23_x(z, z, x, x))), tie_refl(x)), tie_meet(tie_N12_y([W z z], z, [z [z z x] x], x), tie_meet(tie_meet(tie_N23_z([[W z z] z y], y, [z z x], x), tie_cong(tie_refl([[W z z] z y]), tie_meet(tie_meet(tie_F_yzzz(x), tie_refl([y z [z z x]])), tie_meet(tie_N23_z(z, z, x, x), tie_refl([z [z z x] x]))), tie_refl(x))), tie_meet(tie_cong(tie_refl([[W z z] z y]), tie_refl(y), tie_meet(tie_meet(tie_F_yzzz(x), tie_refl([y z [z z x]])), tie_meet(tie_N23_z(z, z, x, x), tie_refl([z [z z x] x])))), tie_meet(tie_meet(tie_N23_z(W, z, [y y [y x z]], [z z x]), tie_meet(tie_N12_z(W, z, [y y [y x z]], [z z x]), tie_meet(tie_cong(tie_refl([W z z]), tie_F_zyyy(z), tie_refl([z z x])), tie_meet(tie_N12_y([W z z], z, [y y z], [z z x]), tie_N23_y([[W z z] z y], y, z, [z z x]))))), tie_meet(tie_cong(tie_refl(W), tie_refl(z), tie_meet(tie_meet(tie_N23_y(y, y, x, [x z [z z x]]), tie_refl([y [y y x] [x z [z z x]]])), tie_meet(tie_F_zyyy([x z [z z x]]), tie_meet(tie_cong(tie_refl(z), tie_refl(y), tie_N23_x(y, y, z, [z z x])), tie_meet(tie_N23_y(z, y, [y x z], [z z x]), tie_refl([z [y y [y x z]] [z z x]])))))), tie_meet(tie_meet(tie_cong(tie_refl(W), tie_F_zyyy(x), tie_refl([x z [z z x]])), tie_N23_y(W, z, [y y x], [x z [z z x]])), tie_meet(tie_meet(tie_N23_x([W y y], y, x, [x z [z z x]]), tie_N12_y(W, y, [y x x], [x z [z z x]])), tie_meet(tie_cong(tie_refl([W y y]), tie_refl(y), tie_F_yxxx([z z x])), tie_meet(tie_N23_y([W y y], y, x, [x x [z z x]]), tie_meet(tie_N12_y([W y y], y, x, [x x [z z x]]), tie_meet(tie_cong(tie_refl([[W y y] y y]), tie_refl(x), tie_N23_z(x, x, z, x)), tie_meet(tie_N23_x([[W y y] y y], x, [x z z], x), tie_meet(tie_meet(tie_N23_x([[W y y] y y], y, [x x z], x), tie_cong(tie_refl([[W y y] y y]), tie_F_yxxx(z), tie_refl(x))), tie_meet(tie_cong(tie_refl([[W y y] y y]), tie_refl(y), tie_meet(tie_meet(tie_F_yxxx(x), tie_refl([y x [x x x]])), tie_meet(tie_N23_x(x, x, z, x), tie_refl([x [x x z] x])))), tie_meet(tie_N23_y([[W y y] y y], y, x, [x x x]), tie_meet(tie_N12_y([[W y y] y y], y, x, [x x x]), tie_meet(tie_N23_x([[[W y y] y y] y y], x, x, x), tie_meet(tie_N12_x([[[W y y] y y] y y], x, x, x), tie_refl([[[[[W y y] y y] y y] x x] x x])))))))))))))))))))))))
  (tie_SF_x_z) tie_pbF_y(tie_pbF_y(tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_F_yxxx([z x [x x W]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, x, [x x W])), tie_meet(tie_N23_x(y, x, [x z x], [x x W]), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(x), tie_refl([x x W])), tie_N23_x(y, y, [x x x], [x x W]))))), tie_meet(tie_N23_x(x, x, z, [z x [x x W]]), tie_refl([x [x x z] [z x [x x W]]]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, x, [x x W])))), tie_meet(tie_meet(tie_N23_x(y, x, [x z z], [z x [x x W]]), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl([z x [x x W]])), tie_N23_x(y, y, [x x z], [z x [x x W]]))), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(z, z, x, W)), tie_meet(tie_N23_z(y, z, [z x x], W), tie_meet(tie_meet(tie_N23_z(y, y, [z z x], W), tie_cong(tie_refl(y), tie_F_yzzz(x), tie_refl(W))), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_F_yzzz(W), tie_refl([y z [z z W]])), tie_meet(tie_N23_z(z, z, x, W), tie_refl([z [z z x] W])))), tie_meet(tie_N23_y(y, y, z, [z z W]), tie_refl([y [y y z] [z z W]])))))), tie_F_yzzz([x x W]))), tie_meet(tie_meet(tie_F_xyyy([z z [z z W]]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, [z z W])), tie_meet(tie_N23_y(x, y, [y z z], [z z W]), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl([z z W])), tie_N23_y(x, x, [y y z], [z z W]))))), tie_meet(tie_N23_y(y, y, z, [z z [z z W]]), tie_refl([y [y y z] [z z [z z W]]])))), tie_meet(tie_N23_z(x, x, z, [z x [x x W]]), tie_refl([x [x z z] [z x [x x W]]])))), tie_meet(tie_meet(tie_N23_y(y, y, [y z z], [z z [z z W]]), tie_meet(tie_cong(tie_refl(y), tie_F_xyyy(z), tie_refl([z z [z z W]])), tie_N23_y(y, x, [y y z], [z z [z z W]]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_z(y, y, z, [z z [z z W]]))))))))
  (tie_SF_z_x) tie_pbF_y(tie_pbF_y(tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_N23_z(y, y, z, [z z [z z W]])), tie_meet(tie_N23_y(y, y, [y z z], [z z [z z W]]), tie_meet(tie_meet(tie_N23_y(y, x, [y y z], [z z [z z W]]), tie_cong(tie_refl(y), tie_F_xyyy(z), tie_refl([z z [z z W]]))), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_meet(tie_meet(tie_F_xyyy([z z [z z W]]), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_N23_z(y, y, z, [z z W])), tie_meet(tie_N23_y(x, y, [y z z], [z z W]), tie_meet(tie_meet(tie_N23_y(x, x, [y y z], [z z W]), tie_cong(tie_refl(x), tie_F_xyyy(z), tie_refl([z z W]))), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_z(z, z, x, W), tie_refl([z [z z x] W])), tie_meet(tie_F_yzzz(W), tie_refl([y z [z z W]])))), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(z, z, x, W)), tie_meet(tie_N23_z(y, z, [z x x], W), tie_meet(tie_cong(tie_refl(y), tie_F_yzzz(x), tie_refl(W)), tie_N23_z(y, y, [z z x], W)))), tie_F_yzzz([x x W]))), tie_meet(tie_N23_y(y, y, z, [z z W]), tie_refl([y [y y z] [z z W]])))), tie_meet(tie_N23_z(x, x, z, [z x [x x W]]), tie_refl([x [x z z] [z x [x x W]]]))))))), tie_meet(tie_N23_y(y, y, z, [z z [z z W]]), tie_refl([y [y y z] [z z [z z W]]])))), tie_meet(tie_N23_x(y, x, [x z z], [z x [x x W]]), tie_meet(tie_meet(tie_N23_x(y, y, [x x z], [z x [x x W]]), tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl([z x [x x W]]))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, [z x [x x W]]), tie_refl([x [x x z] [z x [x x W]]])), tie_meet(tie_F_yxxx([z x [x x W]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, x, [x x W])), tie_meet(tie_N23_x(y, x, [x z x], [x x W]), tie_meet(tie_meet(tie_N23_x(y, y, [x x x], [x x W]), tie_cong(tie_refl(y), tie_F_yxxx(x), tie_refl([x x W]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, x, [x x W]))))))))))))))))
  (tie_SB_x_z) at(cyc_xyz, tie_SB_z_y, W)
  (tie_SB_z_x) at(cyc_xyz, tie_SB_y_z, W)
  (tie_SF_x_y) at(swap_yz, tie_SF_x_z, W)
  (tie_SF_y_x) at(swap_yz, tie_SF_z_x, W)
  (tie_SB_x_y) at(swap_xz, tie_SB_z_y, W)
  (tie_SB_y_x) at(swap_xz, tie_SB_y_z, W)
