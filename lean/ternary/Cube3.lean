module

prelude
public import Tri3

/-!
# The cubes and the rows bsa: each completes the other to the lap

Over `Tri3`. `x`, `y`, `z` are any three words, the legs of the TriStar; at each leg `s`, `a` is the next leg and `b`
the one before, in the turn `x -> y -> z -> x`: `(s, a, b)` is `(x, y, z)`, `(y, z, x)` or `(z, x, y)`. The tie is
the centre tie `TTie x y z` alone: the rules of the positive tie with `yx ~ xz ~ zy` before every word and at the
back. Nothing is read back, and no other tie is added: no closing clause of a shell (those are `Flat3`, `Twelve3`).

**The rows.** A row of legs `m1 m2 ... mn` (`n` even) followed by a word `W` is the right comb
`[m1 m2 [m3 m4 [... [m(n-1) mn W]]]]`, every place read alike, as in `NF3` and `Move3`. So the lap
`yx.yx.yx` is `[y x [y x [y x W]]]`, as in `Tri3`. Every statement below is written out with its legs and its laps,
at each of the three legs.

**What is proved here.**
- `cube_row_x`, `cube_row_y`, `cube_row_z`: `xxx.zxy`, `yyy.xyz`, `zzz.yzx` are each the lap: the cube `sss` and then
  the row `bsa` (the leg with the two others round it, the centre `ba` with `s` put between) are three steps of the
  centre.
- `row_cube_x`, `row_cube_y`, `row_cube_z`: the same in the other order, `bsa.sss ~ lap`.
- `six_rows_x`, `six_rows_y`, `six_rows_z`: `xxxxxx.zxy.zxy`, `yyyyyy.xyz.xyz`, `zzzzzz.yzx.yzx` are each two laps.

Each proof is a chain of moves of the monoid `<x, y, z | yx = xz = zy>` (the shortest, found by a search, written
out step by step and checked here): a move at an odd place is a front clause of the centre tie carried in by
`tpush`, one at an even place a back clause across two acts (`tbpair`). The chains have
5, 5, 19 moves at `x`, and as many at `y` and `z`.
The identities were checked first, exactly, by a union-find of the ties over every row of 6 and of 12 legs, with the
other orders of the row `bsa` as controls (none of them is tied to the lap): `lean/gen_close.py`, which writes this
file and `Flat3`, `Twelve3`, runs that check before it writes.

That the cube of a leg alone is not the lap, and the other controls, are facts of the free model, not theorems: a
statement that two rows are not tied would be a denial.

Under `prelude`: no inductive type, no recursor, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Tristar3

section
variable {x y z : Word}

/-- `xxx.zxy ~ lap`: the cube of `x` and then the row `zxy` are the lap, before every word -/
theorem cube_row_x (W : Word) :
    TTie x y z (Word.tri x x (Word.tri x z (Word.tri x y W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tpush (tF_xz_zy _))
    (ttrans (tbpair (tB_xz_zy x))
    (ttrans (tF_xz_yx _)
    (ttrans (tpush (tbpair (tB_yx_xz y)))
    (tpush (tpush (tF_zy_yx _))))))

/-- `zxy.xxx ~ lap`: the row `zxy` and then the cube of `x` are the lap, before every word -/
theorem row_cube_x (W : Word) :
    TTie x y z (Word.tri z x (Word.tri y x (Word.tri x x W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tpush (tF_yx_zy _))
    (ttrans (tbpair (tB_xz_yx z))
    (ttrans (tF_zy_yx _)
    (ttrans (tpush (tbpair (tB_yx_zy x)))
    (tpush (tF_xz_yx _)))))

/-- `yyy.xyz ~ lap`: the cube of `y` and then the row `xyz` are the lap, before every word -/
theorem cube_row_y (W : Word) :
    TTie x y z (Word.tri y y (Word.tri y x (Word.tri y z W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tpush (tF_yx_xz _))
    (ttrans (tbpair (tB_yx_xz y))
    (ttrans (tpush (tbpair (tB_zy_yx z)))
    (ttrans (tpush (tF_zy_yx _))
    (tpush (tpush (tF_xz_yx _))))))

/-- `xyz.yyy ~ lap`: the row `xyz` and then the cube of `y` are the lap, before every word -/
theorem row_cube_y (W : Word) :
    TTie x y z (Word.tri x y (Word.tri z y (Word.tri y y W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tpush (tF_zy_xz _))
    (ttrans (tbpair (tB_yx_zy x))
    (ttrans (tF_xz_yx _)
    (ttrans (tpush (tbpair (tB_zy_xz y)))
    (tpush (tpush (tF_zy_yx _))))))

/-- `zzz.yzx ~ lap`: the cube of `z` and then the row `yzx` are the lap, before every word -/
theorem cube_row_z (W : Word) :
    TTie x y z (Word.tri z z (Word.tri z y (Word.tri z x W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tpush (tF_zy_yx _))
    (ttrans (tbpair (tB_zy_yx z))
    (ttrans (tF_zy_yx _)
    (ttrans (tpush (tbpair (tB_xz_zy x)))
    (tpush (tF_xz_yx _)))))

/-- `yzx.zzz ~ lap`: the row `yzx` and then the cube of `z` are the lap, before every word -/
theorem row_cube_z (W : Word) :
    TTie x y z (Word.tri y z (Word.tri x z (Word.tri z z W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tpush (tF_xz_yx _))
    (ttrans (tbpair (tB_zy_xz y))
    (ttrans (tpush (tbpair (tB_xz_yx z)))
    (ttrans (tpush (tF_zy_yx _))
    (tpush (tpush (tF_xz_yx _))))))

/-- `xxxxxx.zxy.zxy ~ lap.lap`: six legs `x` and then the row `zxy` twice are two laps, before every word -/
theorem six_rows_x (W : Word) :
    TTie x y z (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri z x (Word.tri y z (Word.tri x y W))))))
      (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x W)))))) :=
  ttrans (tpush (tpush (tbpair (tB_xz_zy x))))
    (ttrans (tpush (tpush (tF_xz_zy _)))
    (ttrans (tpush (tbpair (tB_xz_zy x)))
    (ttrans (tpush (tF_xz_zy _))
    (ttrans (tbpair (tB_xz_zy x))
    (ttrans (tF_xz_yx _)
    (ttrans (tpush (tpush (tpush (tF_yx_xz _))))
    (ttrans (tpush (tpush (tbpair (tB_yx_xz y))))
    (ttrans (tpush (tpush (tF_yx_xz _)))
    (ttrans (tpush (tbpair (tB_yx_xz y)))
    (ttrans (tpush (tpush (tpush (tbpair (tB_zy_yx z)))))
    (ttrans (tpush (tpush (tpush (tF_zy_yx _))))
    (ttrans (tpush (tpush (tbpair (tB_zy_yx z))))
    (ttrans (tpush (tpush (tF_zy_yx _)))
    (ttrans (tpush (tpush (tpush (tpush (tF_xz_zy _)))))
    (ttrans (tpush (tpush (tpush (tbpair (tB_xz_zy x)))))
    (ttrans (tpush (tpush (tpush (tF_xz_yx _))))
    (ttrans (tpush (tpush (tpush (tpush (tbpair (tB_yx_xz y))))))
    (tpush (tpush (tpush (tpush (tpush (tF_zy_yx _)))))))))))))))))))))))

/-- `yyyyyy.xyz.xyz ~ lap.lap`: six legs `y` and then the row `xyz` twice are two laps, before every word -/
theorem six_rows_y (W : Word) :
    TTie x y z (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri x y (Word.tri z x (Word.tri y z W))))))
      (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x W)))))) :=
  ttrans (tpush (tpush (tbpair (tB_yx_xz y))))
    (ttrans (tpush (tpush (tF_yx_xz _)))
    (ttrans (tpush (tbpair (tB_yx_xz y)))
    (ttrans (tpush (tF_yx_xz _))
    (ttrans (tbpair (tB_yx_xz y))
    (ttrans (tpush (tpush (tpush (tF_zy_yx _))))
    (ttrans (tpush (tpush (tbpair (tB_zy_yx z))))
    (ttrans (tpush (tpush (tF_zy_yx _)))
    (ttrans (tpush (tbpair (tB_zy_yx z)))
    (ttrans (tpush (tF_zy_yx _))
    (ttrans (tpush (tpush (tpush (tbpair (tB_xz_zy x)))))
    (ttrans (tpush (tpush (tpush (tF_xz_zy _))))
    (ttrans (tpush (tpush (tbpair (tB_xz_zy x))))
    (ttrans (tpush (tpush (tF_xz_yx _)))
    (ttrans (tpush (tpush (tpush (tpush (tF_yx_xz _)))))
    (ttrans (tpush (tpush (tpush (tbpair (tB_yx_xz y)))))
    (ttrans (tpush (tpush (tpush (tpush (tbpair (tB_zy_yx z))))))
    (ttrans (tpush (tpush (tpush (tpush (tF_zy_yx _)))))
    (tpush (tpush (tpush (tpush (tpush (tF_xz_yx _)))))))))))))))))))))))

/-- `zzzzzz.yzx.yzx ~ lap.lap`: six legs `z` and then the row `yzx` twice are two laps, before every word -/
theorem six_rows_z (W : Word) :
    TTie x y z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri y z (Word.tri x y (Word.tri z x W))))))
      (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x W)))))) :=
  ttrans (tpush (tpush (tbpair (tB_zy_yx z))))
    (ttrans (tpush (tpush (tF_zy_yx _)))
    (ttrans (tpush (tbpair (tB_zy_yx z)))
    (ttrans (tpush (tF_zy_yx _))
    (ttrans (tbpair (tB_zy_yx z))
    (ttrans (tF_zy_yx _)
    (ttrans (tpush (tpush (tpush (tF_xz_zy _))))
    (ttrans (tpush (tpush (tbpair (tB_xz_zy x))))
    (ttrans (tpush (tpush (tF_xz_zy _)))
    (ttrans (tpush (tbpair (tB_xz_zy x)))
    (ttrans (tpush (tF_xz_yx _))
    (ttrans (tpush (tpush (tpush (tbpair (tB_yx_xz y)))))
    (ttrans (tpush (tpush (tpush (tF_yx_xz _))))
    (ttrans (tpush (tpush (tbpair (tB_yx_xz y))))
    (ttrans (tpush (tpush (tpush (tpush (tF_zy_yx _)))))
    (ttrans (tpush (tpush (tpush (tbpair (tB_zy_yx z)))))
    (ttrans (tpush (tpush (tpush (tF_zy_yx _))))
    (ttrans (tpush (tpush (tpush (tpush (tbpair (tB_xz_zy x))))))
    (tpush (tpush (tpush (tpush (tF_xz_yx _))))))))))))))))))))))

end

end Tristar3

#print axioms Tristar3.cube_row_x
#print axioms Tristar3.row_cube_x
#print axioms Tristar3.cube_row_y
#print axioms Tristar3.row_cube_y
#print axioms Tristar3.cube_row_z
#print axioms Tristar3.row_cube_z
#print axioms Tristar3.six_rows_x
#print axioms Tristar3.six_rows_y
#print axioms Tristar3.six_rows_z
