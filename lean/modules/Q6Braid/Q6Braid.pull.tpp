-- T++ 0.1
module Q6Braid
uses Q6

-- # The braid and the trefoil relations hold in the cube law, closed ties
--
-- Closed ties in every context (a word `W` after an even count of letters, two words `P W` after an odd one),
-- each written as its own chain of cube steps and square steps. At the square law two links of the square are rules
-- of `Prelude3` and its other links theorems of `Q6`; at the pull law all are theorems of `Q6`. Every statement here
-- holds at every `R` that holds the rules it names, which are in `Prelude3`: assumed, not derived from the act or the prelude's text. The proofs of
-- the braid ties and of `trefoil_half` take six front clauses each, nested at letters (`braid_yz` and `braid_zx`
-- read `braid_xy` at relabellings of the letters): no cube step behind a word, no pull-back and no square. That of
-- `trefoil_centre` also takes the square in front of a word once (`tie_SF_y_x`), and that of `trefoil_mirror` the
-- square behind a word once (`tie_SB_y_x`); neither takes a cube step behind a word.
--
-- * **The braid relation**: `aaa.bbb.aaa ~ bbb.aaa.bbb` for the three pairs of cubes. Each side is also tied to the ninth
--   power of the third letter in `Q6Hub` (`xxx.yyy.xxx ~ z^9`); here the two sides are tied by a chain of their own.
--   The cubes crossing, `aaa.bbb ~ ccc.aaa`, follow from `Q6Rows` already (its hub classes at count 6, those of `T` and
--   `T'`).
-- * **The trefoil relation**: with the half twist `d = xxx.yyy.xxx` and the turn `T = xxx.yyy`, `d.d ~ T.T.T`, the
--   relation `u^2 = v^3` of the trefoil group with `u = d` and `v = T`; and `d.d ~ x^18`, both at the centre three times
--   (`T.T.T ~ x^18` is `turn_cubed_P` of `Q6Rows`). The mirror turn `T' = yyy.xxx` three times is `x^18` too.
--
-- What these ties say, and no more: the relation of the Artin group of type A2 (the braid group of three strands) holds
-- among the cubes of Q6. The trefoil group is the same group, presented by `u = aba` and `v = ab`, so `d.d ~ T.T.T` is the
-- image of a relation that already holds there; what Q6 adds is that both are the centre three times. Q6 does not present
-- A2. The braid monoid of three strands, its two generators sent to `xxx` and `yyy`, maps onto the monoid that the two
-- cubes generate in Q6, and that image is a proper quotient: there the two squares are tied (`xxx.xxx ~ yyy.yyy`, the
-- shared square), while in the braid monoid no relation applies to the square of a generator, so it is alone in its
-- class, and in the braid group the two squares are apart too. Those are separations, read outside the kernel
-- (`tests/braid.py`), not here. The levels of the rows of three (the cubes, the nine, the nine', the
-- palindromes) are a reading of the rows, also read outside the kernel (`tests/braid.py`), not theorems.
--
-- Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.

section The braid relation of three strands holds among the cubes

ties
  -- `xxx.yyy.xxx ~ yyy.xxx.yyy`: the braid relation at the cubes `xxx` and `yyy`, by six front clauses nested at
  -- letters
  (braid_xy): P, W in Word : [x x [x y [y y [x x [x P W]]]]] ~ [y y [y x [x x [y y [y P W]]]]]
  -- `yyy.zzz.yyy ~ zzz.yyy.zzz`: `braid_xy` read at the relabelling `swap_xz` (`x` read as `z`, `z` as `x`), its two
  -- sides exchanged (`tie_back`)
  (braid_yz): P, W in Word : [y y [y z [z z [y y [y P W]]]]] ~ [z z [z y [y y [z z [z P W]]]]]
  -- `zzz.xxx.zzz ~ xxx.zzz.xxx`: `braid_yz` read at the relabelling `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as
  -- `x`), one application
  (braid_zx): P, W in Word : [z z [z x [x x [z z [z P W]]]]] ~ [x x [x z [z z [x x [x P W]]]]]
proof
  (braid_xy) tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_N23_x(y, x, [x y P], W), tie_meet(tie_cong(tie_refl(y), tie_F_zxxx(P), tie_refl(W)), tie_N23_x(y, z, [x x P], W)))), tie_meet(tie_N23_y(y, y, x, [x [x y P] W]), tie_refl([y [y y x] [x [x y P] W]]))), tie_meet(tie_F_xyyy([x [x x P] W]), tie_cong(tie_refl(x), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, P, W)))))), tie_meet(tie_meet(tie_N23_y(x, y, [y z x], [x x [y P W]]), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(x), tie_N23_y(x, x, P, W)), tie_N23_y(x, x, [y y x], [x [x y P] W]))), tie_meet(tie_meet(tie_F_xyyy([x [x x y] [y P W]]), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_F_zxxx([y P W]), tie_refl([z x [x x [y P W]]])), tie_meet(tie_N23_x(x, x, y, [y P W]), tie_refl([x [x x y] [y P W]])))), tie_meet(tie_N23_z(y, y, x, [x x [y P W]]), tie_refl([y [y z x] [x x [y P W]]]))))), tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(y, x, [x y y], [y P W]), tie_meet(tie_cong(tie_refl(y), tie_F_zxxx(y), tie_refl([y P W])), tie_N23_x(y, z, [x x y], [y P W]))), tie_cong(tie_refl(y), tie_refl(x), tie_N23_y(x, x, y, [y P W])))))))
  (braid_yz) tie_back(at(swap_xz, braid_xy, P, W))
  (braid_zx) at(cyc_xyz, braid_yz, P, W)

section The trefoil relation holds: the half twist twice is the turn three times, the centre three times

ties
  -- the half twist `d = xxx.yyy.xxx` twice is the turn `T = xxx.yyy` three times: `d.d ~ T.T.T`, by six front clauses
  -- nested at letters
  (trefoil_half): W in Word : [x x [x y [y y [x x [x x [x x [y y [y x [x x W]]]]]]]]] ~ [x x [x y [y y [x x [x y [y y [x x [x y [y y W]]]]]]]]]
  -- and the centre three times: `d.d ~ x^18`
  (trefoil_centre): W in Word : [x x [x y [y y [x x [x x [x x [y y [y x [x x W]]]]]]]]] ~ [x x [x x [x x [x x [x x [x x [x x [x x [x x W]]]]]]]]]
  -- the mirror turn `T' = yyy.xxx` three times is the centre three times: `T'.T'.T' ~ x^18`
  (trefoil_mirror): W in Word : [y y [y x [x x [y y [y x [x x [y y [y x [x x W]]]]]]]]] ~ [x x [x x [x x [x x [x x [x x [x x [x x [x x W]]]]]]]]]
proof
  (trefoil_half) tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(y), tie_cong(tie_refl(y), tie_refl(y), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_meet(tie_N23_y(x, y, [y z x], [x x W]), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(x), tie_refl([x x W])), tie_N23_y(x, x, [y y x], [x x W]))), tie_meet(tie_meet(tie_F_xyyy([x x [x y W]]), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_F_zxxx(W)), tie_meet(tie_N23_z(y, y, x, [x x W]), tie_refl([y [y z x] [x x W]]))))), tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_N23_x(y, x, [x y y], W), tie_meet(tie_cong(tie_refl(y), tie_F_zxxx(y), tie_refl(W)), tie_N23_x(y, z, [x x y], W))), tie_cong(tie_refl(y), tie_refl(x), tie_N23_y(x, x, y, W))), tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(x, x, y, W)))), tie_meet(tie_N23_y(y, y, x, [x x [y y W]]), tie_refl([y [y y x] [x x [y y W]]]))))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_y(y, y, x, [x x W])))), tie_meet(tie_meet(tie_N23_y(x, y, [y z x], [x x [y y W]]), tie_meet(tie_cong(tie_refl(x), tie_F_xyyy(x), tie_refl([x x [y y W]])), tie_N23_y(x, x, [y y x], [x x [y y W]]))), tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_z(y, y, x, [x x [y y W]]), tie_refl([y [y z x] [x x [y y W]]])), tie_cong(tie_refl(y), tie_refl(y), tie_F_zxxx([y y W]))))))))))
  (trefoil_centre) tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_cong(tie_refl(x), tie_refl(z), tie_F_zxxx([y y [y x [x x W]]]))), tie_meet(tie_F_yxxx([z x [x x [y y [y x [x x W]]]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, x, [x x [y y [y x [x x W]]]])), tie_meet(tie_N23_x(y, x, [x z x], [x x [y y [y x [x x W]]]]), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(x), tie_refl([x x [y y [y x [x x W]]]])), tie_N23_x(y, y, [x x x], [x x [y y [y x [x x W]]]])))))), tie_meet(tie_N23_x(x, x, z, [x x [x y [y y [y x [x x W]]]]]), tie_refl([x [x x z] [x x [x y [y y [y x [x x W]]]]]]))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_x(x, x, x, [x x [y y [y x [x x W]]]])))), tie_meet(tie_meet(tie_N23_x(x, x, [x z z], [x x [x y [y y [y x [x x W]]]]]), tie_meet(tie_cong(tie_refl(x), tie_F_yxxx(z), tie_refl([x x [x y [y y [y x [x x W]]]]])), tie_N23_x(x, y, [x x z], [x x [x y [y y [y x [x x W]]]]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(x, x, z, [x x [x y [y y [y x [x x W]]]]]), tie_refl([x [x z z] [x x [x y [y y [y x [x x W]]]]]])), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_N23_x(x, x, y, [y y [y x [x x W]]])), tie_meet(tie_meet(tie_F_zxxx([y y [y y [y x [x x W]]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y [y x [x x W]]])), tie_meet(tie_N23_x(z, x, [x y y], [y y [y x [x x W]]]), tie_meet(tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y [y x [x x W]]])), tie_N23_x(z, z, [x x y], [y y [y x [x x W]]]))))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(y), tie_meet(tie_meet(tie_N23_y(y, y, [y y x], [x x W]), tie_refl([y [y y [y y x]] [x x W]])), tie_cong(tie_refl(y), tie_refl(y), tie_N23_y(y, y, x, [x x W])))), tie_meet(tie_meet(tie_N23_x(x, x, [x x [x x x]], [x x W]), tie_meet(tie_cong(tie_refl(x), tie_SF_y_x(x), tie_refl([x x W])), tie_N23_y(x, y, [y y [y y x]], [x x W]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_x(x, x, [x x x], [x x W]), tie_refl([x [x x [x x x]] [x x W]])), tie_cong(tie_refl(x), tie_refl(x), tie_N23_x(x, x, x, [x x W])))))))))))))))
  (trefoil_mirror) tie_meet(tie_cong(tie_refl(y), tie_refl(y), tie_meet(tie_meet(tie_N23_x(x, x, z, [y y [y x [x x [y y [y x [x x W]]]]]]), tie_refl([x [x x z] [y y [y x [x x [y y [y x [x x W]]]]]]])), tie_meet(tie_F_yxxx([y y [y x [x x [y y [y x [x x W]]]]]]), tie_refl([y x [x x [y y [y x [x x [y y [y x [x x W]]]]]]]])))), tie_meet(tie_meet(tie_F_yxxx([z z [y y [y x [x x [y y [y x [x x W]]]]]]]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, [y y [y x [x x [y y [y x [x x W]]]]]])), tie_meet(tie_N23_x(y, x, [x z z], [y y [y x [x x [y y [y x [x x W]]]]]]), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl([y y [y x [x x [y y [y x [x x W]]]]]])), tie_N23_x(y, y, [x x z], [y y [y x [x x [y y [y x [x x W]]]]]]))))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, y, [y x [x x [y y [y x [x x W]]]]])), tie_meet(tie_N23_z(x, z, [z y y], [y x [x x [y y [y x [x x W]]]]]), tie_meet(tie_meet(tie_N23_z(x, x, [z z y], [y x [x x [y y [y x [x x W]]]]]), tie_cong(tie_refl(x), tie_F_xzzz(y), tie_refl([y x [x x [y y [y x [x x W]]]]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(z, z, y, [y x [x x [y y [y x [x x W]]]]]), tie_refl([z [z z y] [y x [x x [y y [y x [x x W]]]]]])), tie_meet(tie_F_xzzz([y x [x x [y y [y x [x x W]]]]]), tie_meet(tie_cong(tie_refl(x), tie_refl(z), tie_N23_y(z, z, x, [x x [y y [y x [x x W]]]])), tie_meet(tie_N23_z(x, z, [z y x], [x x [y y [y x [x x W]]]]), tie_meet(tie_meet(tie_N23_z(x, x, [z z x], [x x [y y [y x [x x W]]]]), tie_cong(tie_refl(x), tie_F_xzzz(x), tie_refl([x x [y y [y x [x x W]]]]))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_meet(tie_N23_z(z, z, x, [x x [y y [y x [x x W]]]]), tie_refl([z [z z x] [x x [y y [y x [x x W]]]]])), tie_meet(tie_cong(tie_refl(z), tie_refl(z), tie_meet(tie_meet(tie_N23_x(x, x, y, [y y [y x [x x W]]]), tie_refl([x [x x y] [y y [y x [x x W]]]])), tie_meet(tie_F_zxxx([y y [y x [x x W]]]), tie_refl([z x [x x [y y [y x [x x W]]]]])))), tie_meet(tie_meet(tie_F_zxxx([y y [y y [y x [x x W]]]]), tie_meet(tie_cong(tie_refl(z), tie_refl(x), tie_N23_y(x, x, y, [y y [y x [x x W]]])), tie_meet(tie_N23_x(z, x, [x y y], [y y [y x [x x W]]]), tie_meet(tie_cong(tie_refl(z), tie_F_zxxx(y), tie_refl([y y [y x [x x W]]])), tie_N23_x(z, z, [x x y], [y y [y x [x x W]]]))))), tie_cong(tie_refl(x), tie_refl(x), tie_meet(tie_N23_y(x, y, y, [y y [y x [x x W]]]), tie_meet(tie_N12_y(x, y, y, [y y [y x [x x W]]]), tie_meet(tie_N23_y([x y y], y, y, [y x [x x W]]), tie_meet(tie_N12_y([x y y], y, y, [y x [x x W]]), tie_meet(tie_N23_y([[x y y] y y], y, x, [x x W]), tie_meet(tie_meet(tie_N12_x(x, x, x, [x x [x x [x x W]]]), tie_meet(tie_N23_x([x x x], x, x, [x x [x x W]]), tie_meet(tie_N12_x([x x x], x, x, [x x [x x W]]), tie_meet(tie_N23_x([[x x x] x x], x, x, [x x W]), tie_meet(tie_N12_x([[x x x] x x], x, x, [x x W]), tie_meet(tie_cong(tie_SB_y_x(x), tie_refl(x), tie_refl([x x W])), tie_N12_y([[x y y] y y], y, x, [x x W]))))))), tie_N23_x(x, x, x, [x x [x x [x x W]]]))))))))))))))))))))))))
