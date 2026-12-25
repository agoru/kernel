-- T++ 0.1
module Q6Colour
uses Q6

-- # The colour: the law at the frame of the cubes `(x^3, y^3, z^3)`, closed ties
--
-- Over `Q6`, whose law is in `Prelude3` (the side's cube clauses and the demand, assumed there). Nothing here is
-- assumed.
--
-- The frame `(x^3, y^3, z^3)` writes each letter `a` as its cube `[a a a]`, the act of `a`, which carries the other two
-- letters across it, each turned into the other (`b.aaa ~ aaa.c`). Read at that frame, a word is sent to a word in the
-- cubes: its colour, the cube map `a -> aaa`, which reads each letter as the act that exchanges the two others.
-- Here, each rule of the square law at that frame is a closed tie of the law at `(x, y, z)` (at the pull law, the
-- clauses behind and the square are theorems of `Q6`):
--
-- * **The nesting at the words** `xxx`, `yyy`, `zzz` (`colour_N12_<a>`, `colour_N23_<a>`), from the nesting at the
--   letters: a cube in a middle place opened and closed again by the lift.
-- * **The six cube clauses** (`colour_F_<b><a>`, `colour_B_<b><a>`): `bbb.(aaa)^3 ~ (aaa)^3.ccc`, in front of every word
--   and behind it, each by nine cube steps (every letter of `bbb` crosses the three cubes of `(aaa)^3`, turned at each).
--   P1 alone.
-- * **The square** (`colour_SF_<a>_<b>`, `colour_SB_<a>_<b>`): `(aaa)^6 ~ (bbb)^6`, in front of every word and behind
--   it, by three square steps.
--
-- So every relation `R` that holds the square law at `(x, y, z)` holds it at `(x^3, y^3, z^3)`: each of that law's
-- rules there is one of these theorems: the colour is a push-forward that keeps the ties, one theorem per rule
-- and no statement at every word. At the pull law, a theorem read at that frame (a frame entry) also needs the image
-- of each pull-back along a doubled letter, the pull-back along a doubled cube, a derived rule from its premise; it is
-- not written here, so no frame is declared here and no theorem is read at it.
--
-- * **The cubes on the turns** (`twine_<a>_<b><b>`): `aaa.bb ~ cc.aaa`, the act of `a` carries the turn of `b` to the
--   turn of `c`: the intertwiner carries one cycle's turn to another's; the turn `aa` is sent to `(aaa)^2 = a^6`,
--   the centre, by the colour.
--
-- **What is not here.** That the colour has exactly three images at each count (the cubes at an odd count; the centre,
-- the turn `xxx.yyy` and its mirror at an even count), that the words of one image and one count, read with their place
-- in the tree of the turns, are one class (the pull back is exact), and every count of classes: separations, not stated here.
-- The images at counts 2 and 3 are closed ties already (`hub6_*` of `Q6Rows`, `hub9_*` of `Q6Hub`), each saying that its
-- pair holds, and no more.
--
-- Each proof is a chain of single steps that a search on strings found outside Lean, written step by step; a lift or a
-- nesting at a written word is written out as steps at letters. Each tie says that its pair holds, and no more.
--
-- Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
--

section The nesting at the words of the frame of the cubes, from the nesting at the letters

ties
  -- the nesting at the word `xxx`: `[[a b xxx] d e] ~ [a [b xxx d] e]`
  (colour_N12_x): a, b, d, e in Word : [[a b [x x x]] d e] ~ [a [b [x x x] d] e]
  -- the nesting at the word `yyy`: `colour_N12_x` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (colour_N12_y): a, b, d, e in Word : [[a b [y y y]] d e] ~ [a [b [y y y] d] e]
  -- the nesting at the word `zzz`: `colour_N12_x` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`,
  -- `z` as `y`), one application
  (colour_N12_z): a, b, d, e in Word : [[a b [z z z]] d e] ~ [a [b [z z z] d] e]
  -- the nesting at the word `xxx`: `[a [b xxx d] e] ~ [a b [xxx d e]]`
  (colour_N23_x): a, b, d, e in Word : [a [b [x x x] d] e] ~ [a b [[x x x] d e]]
  -- the nesting at the word `yyy`: `colour_N23_x` read at the relabelling `swap_xy` (`x` and `y` exchanged), one
  -- application
  (colour_N23_y): a, b, d, e in Word : [a [b [y y y] d] e] ~ [a b [[y y y] d e]]
  -- the nesting at the word `zzz`: `colour_N23_x` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`,
  -- `z` as `y`), one application
  (colour_N23_z): a, b, d, e in Word : [a [b [z z z] d] e] ~ [a b [[z z z] d e]]
proof
  (colour_N12_x) tie_meet(tie_meet(tie_N12_x(a, [b x x], d, e), tie_cong(tie_N23_x(a, b, x, x), tie_refl(d), tie_refl(e))), tie_cong(tie_refl(a), tie_N12_x(b, x, x, d), tie_refl(e)))
  (colour_N12_y) at(swap_xy, colour_N12_x, a, b, d, e)
  (colour_N12_z) at(cyc_xzy, colour_N12_x, a, b, d, e)
  (colour_N23_x) tie_meet(tie_meet(tie_N23_x(a, b, [x x d], e), tie_cong(tie_refl(a), tie_meet(tie_N23_x(b, x, x, d), tie_refl([b [x x x] d])), tie_refl(e))), tie_cong(tie_refl(a), tie_refl(b), tie_meet(tie_N12_x(x, x, d, e), tie_refl([[x x x] d e]))))
  (colour_N23_y) at(swap_xy, colour_N23_x, a, b, d, e)
  (colour_N23_z) at(cyc_xzy, colour_N23_x, a, b, d, e)

section The six cube clauses at the frame of the cubes, in front of every word

ties
  -- the cube clause `y.xxx ~ xxx.z` with every letter written as its cube: `yyy.(xxx)^3 ~ (xxx)^3.zzz`, in front of every word (9 cube steps)
  (colour_F_yx): w in Word : [[y y y] [x x x] [[x x x] [x x x] w]] ~ [[x x x] [x x x] [[x x x] [z z z] w]]
  -- the cube clause `z.xxx ~ xxx.y` with every letter written as its cube: `colour_F_yx` read at the relabelling
  -- `swap_yz` (`y` and `z` exchanged), one application
  (colour_F_zx): w in Word : [[z z z] [x x x] [[x x x] [x x x] w]] ~ [[x x x] [x x x] [[x x x] [y y y] w]]
  -- the cube clause `x.yyy ~ yyy.z` with every letter written as its cube: `colour_F_yx` read at the relabelling
  -- `swap_xy` (`x` and `y` exchanged), one application
  (colour_F_xy): w in Word : [[x x x] [y y y] [[y y y] [y y y] w]] ~ [[y y y] [y y y] [[y y y] [z z z] w]]
  -- the cube clause `z.yyy ~ yyy.x` with every letter written as its cube: `colour_F_yx` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (colour_F_zy): w in Word : [[z z z] [y y y] [[y y y] [y y y] w]] ~ [[y y y] [y y y] [[y y y] [x x x] w]]
  -- the cube clause `x.zzz ~ zzz.y` with every letter written as its cube: `colour_F_yx` read at the relabelling
  -- `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application
  (colour_F_xz): w in Word : [[x x x] [z z z] [[z z z] [z z z] w]] ~ [[z z z] [z z z] [[z z z] [y y y] w]]
  -- the cube clause `y.zzz ~ zzz.x` with every letter written as its cube: `colour_F_yx` read at the relabelling
  -- `swap_xz` (`x` and `z` exchanged), one application
  (colour_F_yz): w in Word : [[y y y] [z z z] [[z z z] [z z z] w]] ~ [[z z z] [z z z] [[z z z] [x x x] w]]
proof
  (colour_F_yx) tie_meet(tie_meet(tie_N23_y(y, y, [x x x], [[x x x] [x x x] w]), tie_meet(tie_N12_y(y, y, [x x x], [[x x x] [x x x] w]), tie_refl([[y y y] [x x x] [[x x x] [x x x] w]]))), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_F_yxxx([x [x x x] [x x w]]), tie_cong(tie_refl(y), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_N12_x(x, x, x, [x x w]), tie_meet(tie_N23_x([x x x], x, x, w), tie_refl([[x x x] [x x x] w])))))), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_N23_x(x, x, [x y x], [x x w]), tie_meet(tie_cong(tie_refl(x), tie_F_zxxx(x), tie_refl([x x w])), tie_N23_x(x, z, [x x x], [x x w])))), tie_meet(tie_N23_x(x, x, x, [x [x y x] [x x w]]), tie_refl([x [x x x] [x [x y x] [x x w]]])))), tie_meet(tie_N23_x(y, x, x, [[x x x] [x x x] w]), tie_refl([y [x x x] [[x x x] [x x x] w]])))), tie_meet(tie_meet(tie_N23_x(y, x, [x z x], [x x [y x [x x w]]]), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(x), tie_N23_y(x, x, x, [x x w])), tie_N23_x(y, y, [x x x], [x [x y x] [x x w]]))), tie_meet(tie_meet(tie_F_yxxx([x [x x y] [y x [x x w]]]), tie_cong(tie_refl(y), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_F_zxxx([y x [x x w]]), tie_refl([z x [x x [y x [x x w]]]])), tie_meet(tie_N23_x(x, x, y, [y x [x x w]]), tie_refl([x [x x y] [y x [x x w]]])))), tie_meet(tie_N23_z(x, x, x, [x x [y x [x x w]]]), tie_refl([x [x z x] [x x [y x [x x w]]]]))))), tie_meet(tie_N23_x(x, x, z, [x [x x y] [y x [x x w]]]), tie_meet(tie_N12_x(x, x, z, [x [x x y] [y x [x x w]]]), tie_meet(tie_meet(tie_N23_y([x x x], [x x x], y, [x x [x z w]]), tie_meet(tie_cong(tie_refl([x x x]), tie_meet(tie_meet(tie_F_zxxx(y), tie_refl([z x [x x y]])), tie_meet(tie_N23_x(x, x, y, y), tie_meet(tie_N12_x(x, x, y, y), tie_refl([[x x x] y y])))), tie_F_yxxx(w)), tie_N23_x([x x x], z, [x x y], [y x [x x w]]))), tie_cong(tie_refl([x x x]), tie_refl([x x x]), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, z, w)), tie_meet(tie_meet(tie_F_yxxx([z z w]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, w)), tie_meet(tie_N23_x(y, x, [x z z], w), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl(w)), tie_N23_x(y, y, [x x z], w))))), tie_meet(tie_N23_x(x, x, z, [z z w]), tie_meet(tie_N12_x(x, x, z, [z z w]), tie_meet(tie_N23_z([x x x], z, z, w), tie_refl([[x x x] [z z z] w]))))))))))))))
  (colour_F_zx) at(swap_yz, colour_F_yx, w)
  (colour_F_xy) at(swap_xy, colour_F_yx, w)
  (colour_F_zy) at(cyc_xyz, colour_F_yx, w)
  (colour_F_xz) at(cyc_xzy, colour_F_yx, w)
  (colour_F_yz) at(swap_xz, colour_F_yx, w)

section The six cube clauses at the frame of the cubes, behind every word

ties
  -- the cube clause `y.xxx ~ xxx.z` with every letter written as its cube, behind every word (9 cube steps)
  (colour_B_yx): w in Word : [[w [y y y] [x x x]] [x x x] [x x x]] ~ [[w [x x x] [x x x]] [x x x] [z z z]]
  -- the cube clause `z.xxx ~ xxx.y` with every letter written as its cube, behind every word (9 cube steps):
  -- `colour_B_yx` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (colour_B_zx): w in Word : [[w [z z z] [x x x]] [x x x] [x x x]] ~ [[w [x x x] [x x x]] [x x x] [y y y]]
  -- the cube clause `x.yyy ~ yyy.z` with every letter written as its cube, behind every word (9 cube steps):
  -- `colour_B_yx` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (colour_B_xy): w in Word : [[w [x x x] [y y y]] [y y y] [y y y]] ~ [[w [y y y] [y y y]] [y y y] [z z z]]
  -- the cube clause `z.yyy ~ yyy.x` with every letter written as its cube, behind every word (9 cube steps):
  -- `colour_B_yx` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (colour_B_zy): w in Word : [[w [z z z] [y y y]] [y y y] [y y y]] ~ [[w [y y y] [y y y]] [y y y] [x x x]]
  -- the cube clause `x.zzz ~ zzz.y` with every letter written as its cube, behind every word (9 cube steps):
  -- `colour_B_yx` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application
  (colour_B_xz): w in Word : [[w [x x x] [z z z]] [z z z] [z z z]] ~ [[w [z z z] [z z z]] [z z z] [y y y]]
  -- the cube clause `y.zzz ~ zzz.x` with every letter written as its cube, behind every word (9 cube steps):
  -- `colour_B_yx` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (colour_B_yz): w in Word : [[w [y y y] [z z z]] [z z z] [z z z]] ~ [[w [z z z] [z z z]] [z z z] [x x x]]
proof
  (colour_B_yx) tie_trans(tie_cong(tie_back(tie_lift_x(w, [y y y], x, x)), tie_refl(_), tie_refl(_)), tie_trans(tie_cong(tie_cong(tie_back(tie_N12_y(w, y, y, x)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_x([[w y y] y x], x, [x x x], [x x x]), tie_trans(tie_lift_x([w y y], y, x, [x [x x x] [x x x]]), tie_trans(tie_lift_y(w, y, y, [x x [x [x x x] [x x x]]]), tie_trans(tie_push(tie_push(tie_push(tie_N23_x(x, x, x, [x x x])))), tie_trans(tie_back(tie_push(tie_lift_x(y, y, x, [x x [x x [x x x]]]))), tie_trans(tie_back(tie_push(tie_lift_x([y y x], x, x, [x x [x x x]]))), tie_trans(tie_push(tie_cong(tie_B_yxxx(y), tie_refl(_), tie_refl(_))), tie_trans(tie_push(tie_lift_z([y x x], x, x, [x x [x x x]])), tie_trans(tie_push(tie_lift_x(y, x, x, [z x [x x [x x x]]])), tie_trans(tie_push(tie_F_yxxx(_)), tie_trans(tie_back(tie_lift_x(w, y, x, [x z [z x [x x [x x x]]]])), tie_trans(tie_back(tie_lift_x([w y x], x, z, [z x [x x [x x x]]])), tie_trans(tie_cong(tie_B_yxxx(w), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_z([w x x], x, z, [z x [x x [x x x]]]), tie_trans(tie_lift_x(w, x, x, [z z [z x [x x [x x x]]]]), tie_trans(tie_push(tie_push(tie_push(tie_F_zxxx(_)))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_push(tie_lift_x(x, y, x, x)))))), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_B_yxxx(x))))), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_lift_x(x, x, x, z))))), tie_trans(tie_back(tie_push(tie_push(tie_lift_x(z, z, x, [x x [x x z]])))), tie_trans(tie_back(tie_push(tie_push(tie_lift_x([z z x], x, x, [x x z])))), tie_trans(tie_push(tie_push(tie_cong(tie_B_zxxx(z), tie_refl(_), tie_refl(_)))), tie_trans(tie_push(tie_push(tie_lift_y([z x x], x, x, [x x z]))), tie_trans(tie_push(tie_push(tie_lift_x(z, x, x, [y x [x x z]]))), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_F_yxxx(_))))), tie_trans(tie_push(tie_push(tie_F_zxxx(_))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_lift_x(x, y, x, [x z z]))))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_lift_x([x y x], x, z, z))))), tie_trans(tie_push(tie_push(tie_push(tie_cong(tie_B_yxxx(x), tie_refl(_), tie_refl(_))))), tie_trans(tie_push(tie_push(tie_push(tie_lift_z([x x x], x, z, z)))), tie_trans(tie_push(tie_push(tie_push(tie_lift_x(x, x, x, [z z z])))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_N23_x(x, x, x, [z z z]))))), tie_trans(tie_back(tie_lift_x(w, x, x, [x x [x [x x x] [z z z]]])), tie_trans(tie_back(tie_lift_x([w x x], x, x, [x [x x x] [z z z]])), tie_trans(tie_back(tie_lift_x([[w x x] x x], x, [x x x], [z z z])), tie_trans(tie_back(tie_cong(tie_cong(tie_back(tie_N12_x(w, x, x, x)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_))), tie_back(tie_cong(tie_back(tie_lift_x(w, [x x x], x, x)), tie_refl(_), tie_refl(_)))))))))))))))))))))))))))))))))))))))))
  (colour_B_zx) at(swap_yz, colour_B_yx, w)
  (colour_B_xy) at(swap_xy, colour_B_yx, w)
  (colour_B_zy) at(cyc_xyz, colour_B_yx, w)
  (colour_B_xz) at(cyc_xzy, colour_B_yx, w)
  (colour_B_yz) at(swap_xz, colour_B_yx, w)

section The square at the frame of the cubes, in front of every word and behind

ties
  -- the square `(xxx)^6 ~ (yyy)^6`, in front of every word (three square steps)
  (colour_SF_x_y): W in Word : [[x x x] [x x x] [[x x x] [x x x] [[x x x] [x x x] W]]] ~ [[y y y] [y y y] [[y y y] [y y y] [[y y y] [y y y] W]]]
  -- the square `(yyy)^6 ~ (zzz)^6`, in front of every word (three square steps)
  (colour_SF_y_z): W in Word : [[y y y] [y y y] [[y y y] [y y y] [[y y y] [y y y] W]]] ~ [[z z z] [z z z] [[z z z] [z z z] [[z z z] [z z z] W]]]
  -- the square `(xxx)^6 ~ (yyy)^6`, behind every word (three square steps)
  (colour_SB_x_y): W in Word : [[[W [x x x] [x x x]] [x x x] [x x x]] [x x x] [x x x]] ~ [[[W [y y y] [y y y]] [y y y] [y y y]] [y y y] [y y y]]
  -- the square `(yyy)^6 ~ (zzz)^6`, behind every word (three square steps)
  (colour_SB_y_z): W in Word : [[[W [y y y] [y y y]] [y y y] [y y y]] [y y y] [y y y]] ~ [[[W [z z z] [z z z]] [z z z] [z z z]] [z z z] [z z z]]
proof
  (colour_SF_x_y) tie_meet(tie_meet(tie_N23_x(x, x, [x x x], [[x x x] [x x x] [[x x x] [x x x] W]]), tie_meet(tie_N12_x(x, x, [x x x], [[x x x] [x x x] [[x x x] [x x x] W]]), tie_refl([[x x x] [x x x] [[x x x] [x x x] [[x x x] [x x x] W]]]))), tie_meet(tie_meet(tie_SF_x_y([x x [x x [x x [y y [y y [y y W]]]]]]), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_x(x, x, [x x x], [[x x x] [x x x] W]), tie_meet(tie_N12_x(x, x, [x x x], [[x x x] [x x x] W]), tie_refl([[x x x] [x x x] [[x x x] [x x x] W]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_x(x, x, x, [[x x x] [x x x] W]), tie_refl([x [x x x] [[x x x] [x x x] W]])), tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_N23_x(x, x, x, W)), tie_meet(tie_N23_x(x, x, [x x x], W), tie_meet(tie_N12_x(x, x, [x x x], W), tie_refl([[x x x] [x x x] W])))), tie_SF_x_y(W))))))))), tie_meet(tie_N23_x(x, x, x, [[x x x] [x x x] [[x x x] [x x x] W]]), tie_refl([x [x x x] [[x x x] [x x x] [[x x x] [x x x] W]]]))))), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_y(y, y, y, [[y y y] [y y y] [[y y y] [y y y] W]]), tie_refl([y [y y y] [[y y y] [y y y] [[y y y] [y y y] W]]])), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_y(y, y, y, [[y y y] [y y y] W]), tie_refl([y [y y y] [[y y y] [y y y] W]])), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_y(y, y, [y y y], W), tie_meet(tie_N12_y(y, y, [y y y], W), tie_refl([[y y y] [y y y] W]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_y(y, y, y, W))))))), tie_meet(tie_N23_y(y, y, [y y y], [[y y y] [y y y] W]), tie_meet(tie_N12_y(y, y, [y y y], [[y y y] [y y y] W]), tie_refl([[y y y] [y y y] [[y y y] [y y y] W]])))), tie_meet(tie_SF_x_y([y y [y y [y y W]]]), tie_refl([x x [x x [x x [y y [y y [y y W]]]]]]))))))), tie_meet(tie_N23_y(y, y, [y y y], [[y y y] [y y y] [[y y y] [y y y] W]]), tie_meet(tie_N12_y(y, y, [y y y], [[y y y] [y y y] [[y y y] [y y y] W]]), tie_refl([[y y y] [y y y] [[y y y] [y y y] [[y y y] [y y y] W]]]))))))
  (colour_SF_y_z) tie_meet(tie_meet(tie_N23_y(y, y, [y y y], [[y y y] [y y y] [[y y y] [y y y] W]]), tie_meet(tie_N12_y(y, y, [y y y], [[y y y] [y y y] [[y y y] [y y y] W]]), tie_refl([[y y y] [y y y] [[y y y] [y y y] [[y y y] [y y y] W]]]))), tie_meet(tie_meet(tie_SF_y_z([y y [y y [y y [z z [z z [z z W]]]]]]), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_y(y, y, [y y y], [[y y y] [y y y] W]), tie_meet(tie_N12_y(y, y, [y y y], [[y y y] [y y y] W]), tie_refl([[y y y] [y y y] [[y y y] [y y y] W]]))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_y(y, y, y, [[y y y] [y y y] W]), tie_refl([y [y y y] [[y y y] [y y y] W]])), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_N23_y(y, y, y, W)), tie_meet(tie_N23_y(y, y, [y y y], W), tie_meet(tie_N12_y(y, y, [y y y], W), tie_refl([[y y y] [y y y] W])))), tie_SF_y_z(W))))))))), tie_meet(tie_N23_y(y, y, y, [[y y y] [y y y] [[y y y] [y y y] W]]), tie_refl([y [y y y] [[y y y] [y y y] [[y y y] [y y y] W]]]))))), tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_z(z, z, z, [[z z z] [z z z] [[z z z] [z z z] W]]), tie_refl([z [z z z] [[z z z] [z z z] [[z z z] [z z z] W]]])), tie_cong(tie_refl(z), tie_refl(z), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_z(z, z, z, [[z z z] [z z z] W]), tie_refl([z [z z z] [[z z z] [z z z] W]])), tie_cong(tie_refl(z), tie_refl(z), tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_z(z, z, [z z z], W), tie_meet(tie_N12_z(z, z, [z z z], W), tie_refl([[z z z] [z z z] W]))), tie_cong(tie_refl(z), tie_refl(z), tie_N23_z(z, z, z, W))))))), tie_meet(tie_N23_z(z, z, [z z z], [[z z z] [z z z] W]), tie_meet(tie_N12_z(z, z, [z z z], [[z z z] [z z z] W]), tie_refl([[z z z] [z z z] [[z z z] [z z z] W]])))), tie_meet(tie_SF_y_z([z z [z z [z z W]]]), tie_refl([y y [y y [y y [z z [z z [z z W]]]]]]))))))), tie_meet(tie_N23_z(z, z, [z z z], [[z z z] [z z z] [[z z z] [z z z] W]]), tie_meet(tie_N12_z(z, z, [z z z], [[z z z] [z z z] [[z z z] [z z z] W]]), tie_refl([[z z z] [z z z] [[z z z] [z z z] [[z z z] [z z z] W]]]))))))
  (colour_SB_x_y) tie_trans(tie_cong(tie_back(tie_lift_x([W [x x x] [x x x]], [x x x], x, x)), tie_refl(_), tie_refl(_)), tie_trans(tie_cong(tie_cong(tie_back(tie_N12_x([W [x x x] [x x x]], x, x, x)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_trans(tie_cong(tie_cong(tie_cong(tie_cong(tie_back(tie_lift_x(W, [x x x], x, x)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_trans(tie_cong(tie_cong(tie_cong(tie_cong(tie_cong(tie_back(tie_N12_x(W, x, x, x)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_x([[[[[W x x] x x] x x] x x] x x], x, [x x x], [x x x]), tie_trans(tie_lift_x([[[[W x x] x x] x x] x x], x, x, [x [x x x] [x x x]]), tie_trans(tie_lift_x([[[W x x] x x] x x], x, x, [x x [x [x x x] [x x x]]]), tie_trans(tie_lift_x([[W x x] x x], x, x, [x x [x x [x [x x x] [x x x]]]]), tie_trans(tie_lift_x([W x x], x, x, [x x [x x [x x [x [x x x] [x x x]]]]]), tie_trans(tie_lift_x(W, x, x, [x x [x x [x x [x x [x [x x x] [x x x]]]]]]), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_N23_x(x, x, x, [x x x]))))))), tie_trans(tie_back(tie_lift_x(W, x, x, [x x [x x [x x [x x [x x [x x [x x x]]]]]]])), tie_trans(tie_back(tie_lift_x([W x x], x, x, [x x [x x [x x [x x [x x [x x x]]]]]])), tie_trans(tie_back(tie_lift_x([[W x x] x x], x, x, [x x [x x [x x [x x [x x x]]]]])), tie_trans(tie_cong(tie_SB_x_y(W), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([[W y y] y y], y, x, [x x [x x [x x [x x [x x x]]]]]), tie_trans(tie_lift_y([W y y], y, y, [y x [x x [x x [x x [x x [x x x]]]]]]), tie_trans(tie_lift_y(W, y, y, [y y [y x [x x [x x [x x [x x [x x x]]]]]]]), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_lift_x(y, x, x, [x x [x x [x x [x x x]]]]))))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_lift_x([y x x], x, x, [x x [x x [x x x]]]))))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_lift_x([[y x x] x x], x, x, [x x [x x x]]))))), tie_trans(tie_push(tie_push(tie_push(tie_cong(tie_SB_x_y(y), tie_refl(_), tie_refl(_))))), tie_trans(tie_push(tie_push(tie_push(tie_lift_y([[y y y] y y], y, x, [x x [x x x]])))), tie_trans(tie_push(tie_push(tie_push(tie_lift_y([y y y], y, y, [y x [x x [x x x]]])))), tie_trans(tie_push(tie_push(tie_push(tie_lift_y(y, y, y, [y y [y x [x x [x x x]]]])))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_lift_x(y, x, x, [x x x])))))))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_lift_x([y x x], x, x, x)))))))), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_SB_x_y(y))))))), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_lift_y([y y y], y, y, y))))))), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_lift_y(y, y, y, [y y y]))))))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_N23_y(y, y, y, [y y y])))))))), tie_trans(tie_back(tie_lift_y(W, y, y, [y y [y y [y y [y y [y [y y y] [y y y]]]]]])), tie_trans(tie_back(tie_lift_y([W y y], y, y, [y y [y y [y y [y [y y y] [y y y]]]]])), tie_trans(tie_back(tie_lift_y([[W y y] y y], y, y, [y y [y y [y [y y y] [y y y]]]])), tie_trans(tie_back(tie_lift_y([[[W y y] y y] y y], y, y, [y y [y [y y y] [y y y]]])), tie_trans(tie_back(tie_lift_y([[[[W y y] y y] y y] y y], y, y, [y [y y y] [y y y]])), tie_trans(tie_back(tie_lift_y([[[[[W y y] y y] y y] y y] y y], y, [y y y], [y y y])), tie_trans(tie_back(tie_cong(tie_cong(tie_cong(tie_cong(tie_cong(tie_back(tie_N12_y(W, y, y, y)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_))), tie_trans(tie_back(tie_cong(tie_cong(tie_cong(tie_cong(tie_back(tie_lift_y(W, [y y y], y, y)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_))), tie_trans(tie_back(tie_cong(tie_cong(tie_back(tie_N12_y([W [y y y] [y y y]], y, y, y)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_))), tie_back(tie_cong(tie_back(tie_lift_y([W [y y y] [y y y]], [y y y], y, y)), tie_refl(_), tie_refl(_)))))))))))))))))))))))))))))))))))))))))))
  (colour_SB_y_z) tie_trans(tie_cong(tie_back(tie_lift_y([W [y y y] [y y y]], [y y y], y, y)), tie_refl(_), tie_refl(_)), tie_trans(tie_cong(tie_cong(tie_back(tie_N12_y([W [y y y] [y y y]], y, y, y)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_trans(tie_cong(tie_cong(tie_cong(tie_cong(tie_back(tie_lift_y(W, [y y y], y, y)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_trans(tie_cong(tie_cong(tie_cong(tie_cong(tie_cong(tie_back(tie_N12_y(W, y, y, y)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_y([[[[[W y y] y y] y y] y y] y y], y, [y y y], [y y y]), tie_trans(tie_lift_y([[[[W y y] y y] y y] y y], y, y, [y [y y y] [y y y]]), tie_trans(tie_lift_y([[[W y y] y y] y y], y, y, [y y [y [y y y] [y y y]]]), tie_trans(tie_lift_y([[W y y] y y], y, y, [y y [y y [y [y y y] [y y y]]]]), tie_trans(tie_lift_y([W y y], y, y, [y y [y y [y y [y [y y y] [y y y]]]]]), tie_trans(tie_lift_y(W, y, y, [y y [y y [y y [y y [y [y y y] [y y y]]]]]]), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_N23_y(y, y, y, [y y y]))))))), tie_trans(tie_back(tie_lift_y(W, y, y, [y y [y y [y y [y y [y y [y y [y y y]]]]]]])), tie_trans(tie_back(tie_lift_y([W y y], y, y, [y y [y y [y y [y y [y y [y y y]]]]]])), tie_trans(tie_back(tie_lift_y([[W y y] y y], y, y, [y y [y y [y y [y y [y y y]]]]])), tie_trans(tie_cong(tie_SB_y_z(W), tie_refl(_), tie_refl(_)), tie_trans(tie_lift_z([[W z z] z z], z, y, [y y [y y [y y [y y [y y y]]]]]), tie_trans(tie_lift_z([W z z], z, z, [z y [y y [y y [y y [y y [y y y]]]]]]), tie_trans(tie_lift_z(W, z, z, [z z [z y [y y [y y [y y [y y [y y y]]]]]]]), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_lift_y(z, y, y, [y y [y y [y y [y y y]]]]))))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_lift_y([z y y], y, y, [y y [y y [y y y]]]))))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_lift_y([[z y y] y y], y, y, [y y [y y y]]))))), tie_trans(tie_push(tie_push(tie_push(tie_cong(tie_SB_y_z(z), tie_refl(_), tie_refl(_))))), tie_trans(tie_push(tie_push(tie_push(tie_lift_z([[z z z] z z], z, y, [y y [y y y]])))), tie_trans(tie_push(tie_push(tie_push(tie_lift_z([z z z], z, z, [z y [y y [y y y]]])))), tie_trans(tie_push(tie_push(tie_push(tie_lift_z(z, z, z, [z z [z y [y y [y y y]]]])))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_lift_y(z, y, y, [y y y])))))))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_lift_y([z y y], y, y, y)))))))), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_SB_y_z(z))))))), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_lift_z([z z z], z, z, z))))))), tie_trans(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_lift_z(z, z, z, [z z z]))))))), tie_trans(tie_back(tie_push(tie_push(tie_push(tie_push(tie_push(tie_push(tie_N23_z(z, z, z, [z z z])))))))), tie_trans(tie_back(tie_lift_z(W, z, z, [z z [z z [z z [z z [z [z z z] [z z z]]]]]])), tie_trans(tie_back(tie_lift_z([W z z], z, z, [z z [z z [z z [z [z z z] [z z z]]]]])), tie_trans(tie_back(tie_lift_z([[W z z] z z], z, z, [z z [z z [z [z z z] [z z z]]]])), tie_trans(tie_back(tie_lift_z([[[W z z] z z] z z], z, z, [z z [z [z z z] [z z z]]])), tie_trans(tie_back(tie_lift_z([[[[W z z] z z] z z] z z], z, z, [z [z z z] [z z z]])), tie_trans(tie_back(tie_lift_z([[[[[W z z] z z] z z] z z] z z], z, [z z z], [z z z])), tie_trans(tie_back(tie_cong(tie_cong(tie_cong(tie_cong(tie_cong(tie_back(tie_N12_z(W, z, z, z)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_))), tie_trans(tie_back(tie_cong(tie_cong(tie_cong(tie_cong(tie_back(tie_lift_z(W, [z z z], z, z)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_))), tie_trans(tie_back(tie_cong(tie_cong(tie_back(tie_N12_z([W [z z z] [z z z]], z, z, z)), tie_refl(_), tie_refl(_)), tie_refl(_), tie_refl(_))), tie_back(tie_cong(tie_back(tie_lift_z([W [z z z] [z z z]], [z z z], z, z)), tie_refl(_), tie_refl(_)))))))))))))))))))))))))))))))))))))))))))

section The intertwiners on the turns: each cube carries the turn of each other letter to the turn of the third

ties
  -- `xxx.yy ~ zz.xxx`: the cube of `x` carries the turn `yy` to the turn `zz` (2 cube steps)
  (twine_x_yy): P, W in Word : [x x [x y [y P W]]] ~ [z z [x x [x P W]]]
  -- `xxx.zz ~ yy.xxx`: `twine_x_yy` read at the relabelling `swap_yz` (`y` and `z` exchanged), one application
  (twine_x_zz): P, W in Word : [x x [x z [z P W]]] ~ [y y [x x [x P W]]]
  -- `yyy.xx ~ zz.yyy`: `twine_x_yy` read at the relabelling `swap_xy` (`x` and `y` exchanged), one application
  (twine_y_xx): P, W in Word : [y y [y x [x P W]]] ~ [z z [y y [y P W]]]
  -- `yyy.zz ~ xx.yyy`: `twine_x_yy` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one
  -- application
  (twine_y_zz): P, W in Word : [y y [y z [z P W]]] ~ [x x [y y [y P W]]]
  -- `zzz.xx ~ yy.zzz`: `twine_x_yy` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one
  -- application
  (twine_z_xx): P, W in Word : [z z [z x [x P W]]] ~ [y y [z z [z P W]]]
  -- `zzz.yy ~ xx.zzz`: `twine_x_yy` read at the relabelling `swap_xz` (`x` and `z` exchanged), one application
  (twine_z_yy): P, W in Word : [z z [z y [y P W]]] ~ [x x [z z [z P W]]]
proof
  (twine_x_yy) tie_meet(tie_F_zxxx([y P W]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, P, W)), tie_meet(tie_N23_x(z, x, [x y P], W), tie_meet(tie_meet(tie_N23_x(z, z, [x x P], W), tie_cong(tie_refl(z), tie_F_zxxx(P), tie_refl(W))), tie_cong(tie_refl(z), tie_refl(z), tie_N23_x(x, x, P, W))))))
  (twine_x_zz) at(swap_yz, twine_x_yy, P, W)
  (twine_y_xx) at(swap_xy, twine_x_yy, P, W)
  (twine_y_zz) at(cyc_xyz, twine_x_yy, P, W)
  (twine_z_xx) at(cyc_xzy, twine_x_yy, P, W)
  (twine_z_yy) at(swap_xz, twine_x_yy, P, W)
