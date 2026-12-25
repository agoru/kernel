-- T++ 0.1
module Q6Quot
uses Q6

-- # The law of M read at the merged frame: its rules and the kernel's pull-back there
--
-- Over `Q6`, whose law is in `Prelude3` (the side's cube clauses and the demand, assumed there). Nothing here is
-- assumed.
--
-- **The reading.** M' is the kernel's relation `R` read at the merged frame `X = [x x z]`, `Y = [y y x]`, `Z = [z z y]`: a word
-- of M written in its letters is read with each letter as its merged word, and two such words are tied in M' when `R`
-- ties their readings. Nothing is added to the law: no relation of M's own, no map listed, no pull-back into `R`.
-- So M' is the relation induced on the words of M by the kernel's law at the merge, written with no assumption.
--
-- * **M's law at the merged frame** (`mq_F1`, `mq_F2`, `mq_B1`, `mq_B2`, `mq_N12_*`, `mq_N23_*`): each rule of M restated
--   at its frame's letters (the form, the nesting at the three letters, M's four centre clauses) read at `(X, Y, Z)`, a
--   closed tie of `R`. The form (`tie_refl`, `tie_meet`, `tie_cong`) is `R`'s own. So every theorem of M over those 13
--   rules holds at M' by one application, its rules passed as these ties: M is inside M'.
-- * **M's nesting at the image of its centre** (`mq_N12_XYZ`, `mq_N23_XYZ`): the nesting at `[X Y Z]`, the merged
--   reading of M's centre `[x y z]`, by nine steps of the nesting at letters. At each word the
--   frame writes, the nesting is a chain of such steps; at a variable word it is not stated.
-- * **The kernel's pull-back at the merged frame** (`mq_pbF_*`, `mq_pbB_*`): from `[C C u] ~ [C C v]`, `u ~ v`, and from
--   `[u C C] ~ [v C C]`, `u ~ v`, at each merged letter `C`, derived rules. They are the kernel's undo and odnu read at the frame,
--   and no rule of M's law gives them (that M's law does not is read in a model). Each is a chain through
--   named steps, closed ties of `R` (`mq_pbF_<C>_<k>`, `mq_pbB_<C>_<k>`).
--
-- So M' holds M's law and, beyond it, the read-back at its doubled letters: as a law of rules, M' is more than M.
-- Its closed ties are M's exactly when the merge adds none, which is a family of separations, not proved here.
--
-- Each chain was found by a search on strings and on trees outside Lean, and is written step by step. Each tie says that
-- its pair holds, and no more.
--
-- Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.

section The four centre clauses of M at the merged frame

ties
  -- `[Y X w] ~ [X Z w]`: M's first front clause `yx ~ xz` at the merged frame
  (mq_F1): w in Word : [[y y x] [x x z] w] ~ [[x x z] [z z y] w]
  -- `[X Z w] ~ [Z Y w]`: `mq_F1` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one
  -- application
  (mq_F2): w in Word : [[x x z] [z z y] w] ~ [[z z y] [y y x] w]
  -- `[w Y X] ~ [w X Z]`: M's first back clause at the merged frame
  (mq_B1): w in Word : [w [y y x] [x x z]] ~ [w [x x z] [z z y]]
  -- `[w X Z] ~ [w Z Y]`: `mq_B1` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one
  -- application
  (mq_B2): w in Word : [w [x x z] [z z y]] ~ [w [z z y] [y y x]]
proof
  (mq_F1) tie_meet(tie_meet(tie_cong(tie_refl(x), tie_refl(x), tie_F_xzzz(w)), tie_meet(tie_F_yxxx([z z w]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, w)), tie_meet(tie_N23_x(y, x, [x z z], w), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl(w)), tie_meet(tie_N12_x(y, y, [x x z], w), tie_refl([[y y x] [x x z] w]))))))), tie_meet(tie_N23_z(x, x, z, [z y w]), tie_meet(tie_N12_z(x, x, z, [z y w]), tie_meet(tie_N23_z([x x z], z, y, w), tie_refl([[x x z] [z z y] w])))))
  (mq_F2) at(cyc_xzy, mq_F1, w)
  (mq_B1) tie_pbB_x(tie_meet(tie_meet(tie_N12_z(w, [[y y x] x x], x, x), tie_cong(tie_N23_x(w, [y y x], x, z), tie_refl(x), tie_refl(x))), tie_meet(tie_cong(tie_refl(w), tie_meet(tie_F_yxxx([z z x]), tie_meet(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, x)), tie_meet(tie_N23_x(y, x, [x z z], x), tie_meet(tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl(x)), tie_meet(tie_N12_x(y, y, [x x z], x), tie_meet(tie_N12_x([y y x], x, z, x), tie_refl([[[y y x] x x] z x]))))))), tie_refl(x)), tie_meet(tie_meet(tie_cong(tie_refl([w x x]), tie_F_xzzz(x), tie_refl(x)), tie_N12_x(w, x, [x z [z z x]], x)), tie_meet(tie_N12_z([w x x], z, [z y x], x), tie_meet(tie_N12_y([[w x x] z z], z, x, x), tie_cong(tie_meet(tie_meet(tie_N23_z([w x x], z, z, y), tie_meet(tie_N12_z([w x x], z, z, y), tie_refl([[[w x x] z z] z y]))), tie_N12_x(w, x, z, [z z y])), tie_refl(x), tie_refl(x))))))))
  (mq_B2) at(cyc_xzy, mq_B1, w)

section The nesting of M at the three merged letters

ties
  -- M's first nesting at the merged letter `X`: the nesting at its three letters
  (mq_N12_X): a, b, d, e in Word : [[a b [x x z]] d e] ~ [a [b [x x z] d] e]
  -- M's second nesting at the merged letter `X`: the nesting at its three letters
  (mq_N23_X): a, b, d, e in Word : [a [b [x x z] d] e] ~ [a b [[x x z] d e]]
  -- M's first nesting at the merged letter `Y`: `mq_N12_X` read at the relabelling `cyc_xyz` (`x` read as `y`, `y`
  -- as `z`, `z` as `x`), one application
  (mq_N12_Y): a, b, d, e in Word : [[a b [y y x]] d e] ~ [a [b [y y x] d] e]
  -- M's second nesting at the merged letter `Y`: `mq_N23_X` read at the relabelling `cyc_xyz` (`x` read as `y`, `y`
  -- as `z`, `z` as `x`), one application
  (mq_N23_Y): a, b, d, e in Word : [a [b [y y x] d] e] ~ [a b [[y y x] d e]]
  -- M's first nesting at the merged letter `Z`: `mq_N12_X` read at the relabelling `cyc_xzy` (`x` read as `z`, `y`
  -- as `x`, `z` as `y`), one application
  (mq_N12_Z): a, b, d, e in Word : [[a b [z z y]] d e] ~ [a [b [z z y] d] e]
  -- M's second nesting at the merged letter `Z`: `mq_N23_X` read at the relabelling `cyc_xzy` (`x` read as `z`, `y`
  -- as `x`, `z` as `y`), one application
  (mq_N23_Z): a, b, d, e in Word : [a [b [z z y] d] e] ~ [a b [[z z y] d e]]
proof
  (mq_N12_X) tie_meet(tie_meet(tie_N12_z(a, [b x x], d, e), tie_cong(tie_N23_x(a, b, x, z), tie_refl(d), tie_refl(e))), tie_cong(tie_refl(a), tie_N12_x(b, x, z, d), tie_refl(e)))
  (mq_N23_X) tie_meet(tie_meet(tie_N23_x(a, b, [x z d], e), tie_cong(tie_refl(a), tie_meet(tie_N23_x(b, x, z, d), tie_refl([b [x x z] d])), tie_refl(e))), tie_cong(tie_refl(a), tie_refl(b), tie_meet(tie_N12_z(x, x, d, e), tie_refl([[x x z] d e]))))
  (mq_N12_Y) at(cyc_xyz, mq_N12_X, a, b, d, e)
  (mq_N23_Y) at(cyc_xyz, mq_N23_X, a, b, d, e)
  (mq_N12_Z) at(cyc_xzy, mq_N12_X, a, b, d, e)
  (mq_N23_Z) at(cyc_xzy, mq_N23_X, a, b, d, e)

section The nesting of M at the image of its centre [x y z], by the nesting at letters

ties
  -- the nesting `[[a b C] d e] ~ [a [b C d] e]` at `C = [X Y Z]`, the image of the centre `[x y z]`: nine steps of
  -- the nesting at letters
  (mq_N12_XYZ): a, b, d, e in Word : [[a b [[x x z] [y y x] [z z y]]] d e] ~ [a [b [[x x z] [y y x] [z z y]] d] e]
  -- the nesting `[a [b C d] e] ~ [a b [C d e]]` at `C = [X Y Z]`, the image of the centre `[x y z]`: nine steps of
  -- the nesting at letters
  (mq_N23_XYZ): a, b, d, e in Word : [a [b [[x x z] [y y x] [z z y]] d] e] ~ [a b [[[x x z] [y y x] [z z y]] d e]]
proof
  (mq_N12_XYZ) tie_meet(tie_meet(tie_N12_y(a, [[b x [x z [y y x]]] z z], d, e), tie_cong(tie_meet(tie_meet(tie_N23_x(a, b, [x z [y y x]], [z z y]), tie_meet(tie_N23_z(a, [b x [x z [y y x]]], z, y), tie_refl([a [[b x [x z [y y x]]] z z] y]))), tie_cong(tie_refl(a), tie_refl(b), tie_meet(tie_N12_z(x, x, [y y x], [z z y]), tie_refl([[x x z] [y y x] [z z y]])))), tie_refl(d), tie_refl(e))), tie_cong(tie_refl(a), tie_meet(tie_meet(tie_N12_z([b x [x z [y y x]]], z, y, d), tie_refl([[[b x [x z [y y x]]] z z] y d])), tie_meet(tie_meet(tie_N12_x(b, [[x x z] y y], [z z y], d), tie_cong(tie_meet(tie_meet(tie_N23_y(b, [x x z], y, x), tie_refl([b [[x x z] y y] x])), tie_N23_x(b, x, z, [y y x])), tie_refl([z z y]), tie_refl(d))), tie_cong(tie_refl(b), tie_N12_y([x x z], y, x, [z z y]), tie_refl(d)))), tie_refl(e)))
  (mq_N23_XYZ) tie_meet(tie_meet(tie_N23_x(a, b, [x z [y [y x [z z y]] d]], e), tie_cong(tie_refl(a), tie_meet(tie_N23_x(b, x, z, [y [y x [z z y]] d]), tie_meet(tie_N23_y(b, [x x z], [y x [z z y]], d), tie_cong(tie_refl(b), tie_meet(tie_N23_y([x x z], y, x, [z z y]), tie_refl([[x x z] [y y x] [z z y]])), tie_refl(d)))), tie_refl(e))), tie_cong(tie_refl(a), tie_refl(b), tie_meet(tie_N12_z(x, x, [y [y x [z z y]] d], e), tie_meet(tie_cong(tie_refl([x x z]), tie_meet(tie_meet(tie_N12_z([y y x], z, y, d), tie_refl([[[y y x] z z] y d])), tie_N12_x(y, y, [z z y], d)), tie_refl(e)), tie_meet(tie_N12_y([x x z], [[y y x] z z], d, e), tie_cong(tie_N23_z([x x z], [y y x], z, y), tie_refl(d), tie_refl(e)))))))

section the kernel's pull-back at the merged frame: derived rules, each a chain from its one premise

ties
  -- `xxzxxz` before the tail `W` as a comb of letters, by the nesting alone: a step of `mq_pbF_X`
  (mq_pbF_X_1): W in Word : [[x x z] [x x z] W] ~ [x x [z x [x z W]]]
  -- `zzzxxz` ~ `yyzzzz` before the tail `W`, by cube clauses and nestings: a step of `mq_pbF_X`
  (mq_pbF_X_2): W in Word : [z z [z x [x z W]]] ~ [y y [z z [z z W]]]
  -- `yyxyyx` before the tail `W` as a comb of letters, by the nesting alone: `mq_pbF_X_1` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (mq_pbF_Y_1): W in Word : [[y y x] [y y x] W] ~ [y y [x y [y x W]]]
  -- `xxxyyx` ~ `zzxxxx` before the tail `W`, by cube clauses and nestings: `mq_pbF_X_2` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (mq_pbF_Y_2): W in Word : [x x [x y [y x W]]] ~ [z z [x x [x x W]]]
  -- `zzyzzy` before the tail `W` as a comb of letters, by the nesting alone: `mq_pbF_X_1` read at the relabelling
  -- `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application
  (mq_pbF_Z_1): W in Word : [[z z y] [z z y] W] ~ [z z [y z [z y W]]]
  -- `yyyzzy` ~ `xxyyyy` before the tail `W`, by cube clauses and nestings: `mq_pbF_X_2` read at the relabelling
  -- `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application
  (mq_pbF_Z_2): W in Word : [y y [y z [z y W]]] ~ [x x [y y [y y W]]]
  -- `xxzxxzzz` ~ `zzzyyzyy` after the head `W`, by cube clauses in front, nestings and the pull-back behind once: a
  -- step of `mq_pbB_X`
  (mq_pbB_X_1): W in Word : [[W [x x z] [x x z]] z z] ~ [[[[W z z] z y] y z] y y]
  -- `zzzyyz` ~ `xxzzzz` after the head `W`, by cube clauses in front, nestings and the pull-back behind once: a step
  -- of `mq_pbB_X`
  (mq_pbB_X_2): W in Word : [[[W z z] z y] y z] ~ [[[W x x] z z] z z]
  -- `yyxyyxxx` ~ `yyxxxxzz` after the head `W`, by cube clauses in front, nestings and the pull-back behind once: a
  -- step of `mq_pbB_Y`
  (mq_pbB_Y_1): W in Word : [[W [y y x] [y y x]] x x] ~ [[[[W y y] x x] x x] z z]
  -- `zzyzzyyy` ~ `yyyxxyxx` after the head `W`, by cube clauses in front, nestings and the pull-back behind once:
  -- `mq_pbB_X_1` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application
  (mq_pbB_Z_1): W in Word : [[W [z z y] [z z y]] y y] ~ [[[[W y y] y x] x y] x x]
  -- `yyyxxy` ~ `zzyyyy` after the head `W`, by cube clauses in front, nestings and the pull-back behind once:
  -- `mq_pbB_X_2` read at the relabelling `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application
  (mq_pbB_Z_2): W in Word : [[[W y y] y x] x y] ~ [[[W z z] y y] y y]
  -- the pull-back along a doubled `X` in front (undo at the merged letter)
  (mq_pbF_X): u, v in Word, [[x x z] [x x z] u] ~ [[x x z] [x x z] v] : u ~ v
  -- the pull-back along a doubled `X` behind (odnu at the merged letter)
  (mq_pbB_X): u, v in Word, [u [x x z] [x x z]] ~ [v [x x z] [x x z]] : u ~ v
  -- the pull-back along a doubled `Y` in front (undo at the merged letter): `mq_pbF_X` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (mq_pbF_Y): u, v in Word, [[y y x] [y y x] u] ~ [[y y x] [y y x] v] : u ~ v
  -- the pull-back along a doubled `Y` behind (odnu at the merged letter)
  (mq_pbB_Y): u, v in Word, [u [y y x] [y y x]] ~ [v [y y x] [y y x]] : u ~ v
  -- the pull-back along a doubled `Z` in front (undo at the merged letter): `mq_pbF_X` read at the relabelling
  -- `cyc_xzy` (`x` read as `z`, `y` as `x`, `z` as `y`), one application
  (mq_pbF_Z): u, v in Word, [[z z y] [z z y] u] ~ [[z z y] [z z y] v] : u ~ v
  -- the pull-back along a doubled `Z` behind (odnu at the merged letter): `mq_pbB_Y` read at the relabelling
  -- `cyc_xyz` (`x` read as `y`, `y` as `z`, `z` as `x`), one application
  (mq_pbB_Z): u, v in Word, [u [z z y] [z z y]] ~ [v [z z y] [z z y]] : u ~ v
proof
  (mq_pbF_X_1) tie_meet(tie_meet(tie_N23_z(x, x, [x x z], W), tie_meet(tie_N12_z(x, x, [x x z], W), tie_refl([[x x z] [x x z] W]))), tie_cong(tie_refl(x), tie_refl(x), tie_N23_x(z, x, z, W)))
  (mq_pbF_X_2) tie_meet(tie_F_yzzz([x z W]), tie_meet(tie_cong(tie_refl(y), tie_refl(z), tie_N23_x(z, z, z, W)), tie_meet(tie_N23_z(y, z, [z x z], W), tie_meet(tie_meet(tie_N23_z(y, y, [z z z], W), tie_cong(tie_refl(y), tie_F_yzzz(z), tie_refl(W))), tie_cong(tie_refl(y), tie_refl(y), tie_N23_z(z, z, z, W))))))
  (mq_pbF_Y_1) at(cyc_xyz, mq_pbF_X_1, W)
  (mq_pbF_Y_2) at(cyc_xyz, mq_pbF_X_2, W)
  (mq_pbF_Z_1) at(cyc_xzy, mq_pbF_X_1, W)
  (mq_pbF_Z_2) at(cyc_xzy, mq_pbF_X_2, W)
  (mq_pbB_X_1) tie_pbB_z(tie_meet(tie_meet(tie_N12_z([W [x x z] [x x z]], z, z, z), tie_refl([[[W [x x z] [x x z]] z z] z z])), tie_meet(tie_meet(tie_cong(tie_refl([W [x x z] x]), tie_F_xzzz(z), tie_refl(z)), tie_meet(tie_N12_z([W [x x z] x], x, [z z z], z), tie_cong(tie_meet(tie_meet(tie_N12_x(W, [x x z], x, z), tie_refl([[W [x x z] x] x z])), tie_N23_x(W, [x x z], x, z)), tie_refl([z z z]), tie_refl(z)))), tie_meet(tie_N12_z([W [x x z] x], z, [z y z], z), tie_meet(tie_N12_y([[W [x x z] x] z z], z, z, z), tie_meet(tie_meet(tie_N12_y(W, [[[x x z] x z] z z], z, z), tie_cong(tie_meet(tie_N12_z(W, [[x x z] x z], z, y), tie_cong(tie_meet(tie_N12_x(W, [x x z], z, z), tie_refl([[W [x x z] x] z z])), tie_refl(z), tie_refl(y))), tie_refl(z), tie_refl(z))), tie_meet(tie_cong(tie_refl(W), tie_meet(tie_meet(tie_N12_z(x, z, [z y [z y y]], z), tie_meet(tie_N12_y([x z z], z, [z y y], z), tie_meet(tie_N12_y([[x z z] z y], z, y, z), tie_refl([[[[x z z] z y] z y] y z])))), tie_meet(tie_cong(tie_refl(x), tie_F_xzzz([z y y]), tie_refl(z)), tie_meet(tie_N12_z(x, x, [z z [z y y]], z), tie_meet(tie_cong(tie_refl([x x z]), tie_F_xzzz(y), tie_refl(z)), tie_meet(tie_N12_z([x x z], x, [z z y], z), tie_meet(tie_N12_z([[x x z] x z], z, y, z), tie_refl([[[[x x z] x z] z z] y z]))))))), tie_refl(z)), tie_meet(tie_N12_y(W, [[[x z z] z y] z y], z, z), tie_cong(tie_meet(tie_N12_z(W, [[x z z] z y], y, y), tie_cong(tie_meet(tie_N12_z(W, [x z z], y, z), tie_meet(tie_meet(tie_cong(tie_refl(W), tie_F_xzzz(y), tie_refl(z)), tie_meet(tie_N12_z(W, x, [z z y], z), tie_meet(tie_N12_z([W x z], z, y, z), tie_cong(tie_N12_z(W, x, z, z), tie_refl(y), tie_refl(z))))), tie_meet(tie_N12_z(W, z, [z y y], z), tie_meet(tie_N12_y([W z z], z, y, z), tie_refl([[[W z z] z y] y z]))))), tie_refl(y), tie_refl(y))), tie_refl(z), tie_refl(z))))))))))
  (mq_pbB_X_2) tie_pbB_z(tie_meet(tie_meet(tie_N12_z(W, [[x z z] z y], z, z), tie_cong(tie_meet(tie_meet(tie_cong(tie_refl(W), tie_F_xzzz(y), tie_refl(z)), tie_meet(tie_N12_z(W, x, [z z y], z), tie_meet(tie_meet(tie_cong(tie_N12_z(W, x, z, z), tie_refl(y), tie_refl(z)), tie_N12_z([W x z], z, y, z)), tie_N12_z(W, [x z z], y, z)))), tie_meet(tie_N12_z(W, z, [z y y], z), tie_meet(tie_N12_y([W z z], z, y, z), tie_refl([[[W z z] z y] y z])))), tie_refl(z), tie_refl(z))), tie_meet(tie_cong(tie_refl(W), tie_meet(tie_meet(tie_cong(tie_refl(x), tie_F_xzzz(z), tie_refl(z)), tie_meet(tie_N12_z(x, x, [z z z], z), tie_meet(tie_N12_z([x x z], z, z, z), tie_refl([[[x x z] z z] z z])))), tie_meet(tie_N12_z(x, z, [z y z], z), tie_meet(tie_N12_y([x z z], z, z, z), tie_refl([[[x z z] z y] z z])))), tie_refl(z)), tie_meet(tie_N12_z(W, [[x x z] z z], z, z), tie_cong(tie_meet(tie_N12_z(W, [x x z], z, z), tie_cong(tie_meet(tie_N12_x(W, x, z, z), tie_refl([[W x x] z z])), tie_refl(z), tie_refl(z))), tie_refl(z), tie_refl(z))))))
  (mq_pbB_Y_1) tie_pbB_x(tie_meet(tie_meet(tie_N12_x([W [y y x] [y y x]], x, x, x), tie_refl([[[W [y y x] [y y x]] x x] x x])), tie_meet(tie_meet(tie_cong(tie_refl([[W y y] x y]), tie_F_yxxx(x), tie_refl(x)), tie_meet(tie_N12_x([[W y y] x y], y, [x x x], x), tie_cong(tie_meet(tie_meet(tie_N23_y([W y y], x, y, x), tie_meet(tie_N12_y([W y y], x, y, x), tie_refl([[[W y y] x y] y x]))), tie_N12_y(W, y, x, [y y x])), tie_refl([x x x]), tie_refl(x)))), tie_meet(tie_N12_x([[W y y] x y], x, [x z x], x), tie_meet(tie_N12_z([[[W y y] x y] x x], x, x, x), tie_meet(tie_meet(tie_N12_z([W y y], [[x y x] x x], x, x), tie_cong(tie_meet(tie_N12_x([W y y], [x y x], x, z), tie_cong(tie_meet(tie_N12_y([W y y], x, x, x), tie_refl([[[W y y] x y] x x])), tie_refl(x), tie_refl(z))), tie_refl(x), tie_refl(x))), tie_meet(tie_cong(tie_refl([W y y]), tie_meet(tie_meet(tie_N12_x(x, x, [x z z], x), tie_meet(tie_N12_z([x x x], x, z, x), tie_refl([[[x x x] x z] z x]))), tie_meet(tie_cong(tie_refl(x), tie_F_yxxx(z), tie_refl(x)), tie_meet(tie_N12_x(x, y, [x x z], x), tie_meet(tie_N12_x([x y x], x, z, x), tie_refl([[[x y x] x x] z x]))))), tie_refl(x)), tie_meet(tie_N12_z([W y y], [[x x x] x z], x, x), tie_cong(tie_meet(tie_N12_x([W y y], [x x x], z, z), tie_cong(tie_meet(tie_N12_x([W y y], x, x, x), tie_refl([[[W y y] x x] x x])), tie_refl(z), tie_refl(z))), tie_refl(x), tie_refl(x))))))))))
  (mq_pbB_Z_1) at(cyc_xzy, mq_pbB_X_1, W)
  (mq_pbB_Z_2) at(cyc_xzy, mq_pbB_X_2, W)
  (mq_pbF_X) tie_pbF_z(tie_pbF_z(tie_pbF_y(tie_trans(tie_back(mq_pbF_X_2(u)), tie_trans(tie_push(tie_pbF_x(tie_trans(tie_back(mq_pbF_X_1(u)), tie_trans(premise(1), mq_pbF_X_1(v))))), mq_pbF_X_2(v))))))
  (mq_pbB_X) tie_pbB_x(tie_pbB_z(tie_pbB_z(tie_trans(tie_back(mq_pbB_X_2(u)), tie_trans(tie_pbB_y(tie_trans(tie_back(mq_pbB_X_1(u)), tie_trans(tie_cong(premise(1), tie_refl(z), tie_refl(z)), mq_pbB_X_1(v)))), mq_pbB_X_2(v))))))
  (mq_pbF_Y) at(cyc_xyz, mq_pbF_X, premise(1))
  (mq_pbB_Y) tie_pbB_y(tie_pbB_x(tie_pbB_x(tie_pbB_z(tie_trans(tie_back(mq_pbB_Y_1(u)), tie_trans(tie_cong(premise(1), tie_refl(x), tie_refl(x)), mq_pbB_Y_1(v)))))))
  (mq_pbF_Z) at(cyc_xzy, mq_pbF_X, premise(1))
  (mq_pbB_Z) at(cyc_xyz, mq_pbB_Y, premise(1))
