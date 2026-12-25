-- T++ 0.1
module Q6Quot
uses Q6

-- # The law of M read at the merged frame: its rules there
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
--   reading of M's centre `[x y z]`, from the nesting at the three merged letters, one step each. At each word the
--   frame writes, the nesting is a chain of such steps; at a variable word it is not stated.
--
-- At the square law no rule has a premise: it has no pull-back, so the kernel's read-back at the merged frame is not written here.
-- The pull law's module writes it.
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
  (mq_F1) tie_trans(tie_N12_x(y, y, [x x z], w), tie_trans(tie_cong(tie_refl(y), tie_F_yxxx(z), tie_refl(w)), tie_trans(tie_N23_x(y, x, [x z z], w), tie_trans(tie_cong(tie_refl(y), tie_refl(x), tie_N23_z(x, x, z, w)), tie_trans(tie_F_yxxx([z z w]), tie_trans(tie_cong(tie_refl(x), tie_refl(x), tie_F_xzzz(w)), tie_trans(tie_back(tie_N23_z(x, x, z, [z y w])), tie_trans(tie_back(tie_N12_z(x, x, z, [z y w])), tie_back(tie_N23_z([x x z], z, y, w))))))))))
  (mq_F2) at(cyc_xzy, mq_F1, w)
  (mq_B1) tie_trans(tie_back(tie_N23_x(w, [y y x], x, z)), tie_trans(tie_cong(tie_refl(w), tie_B_yxxx(y), tie_refl(z)), tie_trans(tie_back(tie_N12_x(w, [y x x], z, z)), tie_trans(tie_cong(tie_back(tie_N12_x(w, y, x, x)), tie_refl(z), tie_refl(z)), tie_trans(tie_cong(tie_B_yxxx(w), tie_refl(z), tie_refl(z)), tie_trans(tie_B_xzzz([w x x]), tie_trans(tie_N12_z([w x x], z, z, y), tie_trans(tie_N23_z([w x x], z, z, y), tie_N12_x(w, x, z, [z z y])))))))))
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
  (mq_N12_X) tie_trans(tie_trans(tie_cong(tie_back(tie_N23_x(a, b, x, z)), tie_refl(d), tie_refl(e)), tie_N12_z(a, [b x x], d, e)), tie_cong(tie_refl(a), tie_N12_x(b, x, z, d), tie_refl(e)))
  (mq_N23_X) tie_trans(tie_trans(tie_cong(tie_refl(a), tie_N23_x(b, x, z, d), tie_refl(e)), tie_N23_x(a, b, [x z d], e)), tie_cong(tie_refl(a), tie_refl(b), tie_back(tie_N12_z(x, x, d, e))))
  (mq_N12_Y) at(cyc_xyz, mq_N12_X, a, b, d, e)
  (mq_N23_Y) at(cyc_xyz, mq_N23_X, a, b, d, e)
  (mq_N12_Z) at(cyc_xzy, mq_N12_X, a, b, d, e)
  (mq_N23_Z) at(cyc_xzy, mq_N23_X, a, b, d, e)

section The nesting of M at the image of its centre [x y z], from the nesting at the merged letters

ties
  -- the nesting `[[a b C] d e] ~ [a [b C d] e]` at `C = [X Y Z]`, the image of the centre `[x y z]`: the nesting at `X`, `Z` and `Y`, one step each
  (mq_N12_XYZ): a, b, d, e in Word : [[a b [[x x z] [y y x] [z z y]]] d e] ~ [a [b [[x x z] [y y x] [z z y]] d] e]
  -- the nesting `[a [b C d] e] ~ [a b [C d e]]` at `C = [X Y Z]`, the image of the centre `[x y z]`: the nesting at `Y`, `X` and `Z`, one step each
  (mq_N23_XYZ): a, b, d, e in Word : [a [b [[x x z] [y y x] [z z y]] d] e] ~ [a b [[[x x z] [y y x] [z z y]] d e]]
proof
  (mq_N12_XYZ) tie_trans(tie_cong(tie_back(mq_N23_X(a, b, [y y x], [z z y])), tie_refl(d), tie_refl(e)), tie_trans(mq_N12_Z(a, [b [x x z] [y y x]], d, e), tie_cong(tie_refl(a), mq_N12_Y(b, [x x z], [z z y], d), tie_refl(e))))
  (mq_N23_XYZ) tie_trans(tie_cong(tie_refl(a), mq_N23_Y(b, [x x z], [z z y], d), tie_refl(e)), tie_trans(mq_N23_X(a, b, [[y y x] [z z y] d], e), tie_push(tie_back(mq_N12_Z([x x z], [y y x], d, e)))))
