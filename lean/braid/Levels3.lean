module

prelude
public import Tri3
public import NF3

/-!
# The levels: the turns, the rotation of the frame, the level map at the three transpositions, and the lap shift

Over `Tri3` and `NF3`, in the plain writing: every place of the act read alike, the nesting tie, the centre of
`M = <x, y, z | yx = xz = zy>` written plainly before and after every word.

**What is proved here.**
- `pturn_y`, `pturn_x`, `pturn_z`: the centre `yx` turns the loads, `yxy ~ xyx`, `yxx ~ zyx`, `yxz ~ yyx`.
- `prot`: the tie is kept by the rotation of the frame, the tie at `(y, z, x)` inside the tie at `(x, y, z)`. No place
  singles out a load: the self-dual load is not read differently from the two others.
- At each of the three transpositions `s` of the loads, with `d` the centre written at the frame, the level map
  `E(a) = s(a) d d`: the four clauses of the tie at the frame `(E x, E y, E z)` hold in the tie at `(x, y, z)`
  (`plvl_*`), so the tie of the next level, all of it, is inside the tie of this one (`plain_rung2_xy`, `_xz`, `_yz`):
  read as the 3+1 at each level. The loads of the next level are rows of five, each written as its right comb.
- `plap_x`, `plap_y`, `plap_z`, `plap_central`: the lap `xzxzxz` in front of a word written from the loads is the lap
  behind it (`pl3`, `pr3`), at each load and then at every written word, by the nesting tie (`pleft_out3`,
  `pright_in3`, `pleft_mid3`, `pright_out3`, at any pair).
- `plap_shift`: if a frame `(X, Y, Z)` of written words carries the tie, that is, the tie at `(X, Y, Z)` lies inside
  the tie at `(x, y, z)`, then the frame with the lap of the letters behind each load, `(pr3 X, pr3 Y, pr3 Z)`, carries
  it too. Its instances, with `prot` and `plain_rung2_*`, give the level map `E(a) = s(a) d^k` at the levels
  `k = 0, 2, 3, 5, 6`: at `k = 0` modulo 3, `s` a rotation of the loads (`prot` at `k = 0`; `plain_rung3`,
  `plain_rung3_rot`, `plain_rung3_rot2` at `k = 3`; `plain_rung6`, the identity, at `k = 6`, by two instances); at
  `k = 2` modulo 3, `s` a transposition (`plain_rung2_xy`, `_xz`, `_yz` at `k = 2`; `plain_rung5_xy`, `_xz`, `_yz` at
  `k = 5`). No statement here ranges over `k`: that the map holds at every `k = 0` and `k = 2` modulo 3 is an
  induction on `k` by `plap_shift`, not made in Lean.

Each tie between two rows is proved by the nesting tie and a shortest chain of moves of `M`; the lap shift and its
instances are written out.

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Tristar3

/-! ## The centre turns the loads -/

section
variable {x y z : Word}

/-- `yxy ~ xyx`: the centre `yx` turns `y` into `x` -/
theorem pturn_y :
    TTie x y z (Word.tri y x y)
      (Word.tri x y x) :=
  ttrans (tF_yx_xz _)
    (tB_zy_yx x)

/-- `yxx ~ zyx`: the centre `yx` turns `x` into `z` -/
theorem pturn_x :
    TTie x y z (Word.tri y x x)
      (Word.tri z y x) :=
  tF_yx_zy _

/-- `yxz ~ yyx`: the centre `yx` turns `z` into `y` -/
theorem pturn_z :
    TTie x y z (Word.tri y x z)
      (Word.tri y y x) :=
  tB_xz_yx y

/-- the tie is kept by the rotation of the frame: the tie at `(y, z, x)` is inside the tie at `(x, y, z)` -/
theorem prot {u v : Word} (h : TTie y z x u v) : TTie x y z u v :=
  h (TTie x y z) trefl tmeet tcong tN12 tN23
    (fun w => tback (ttrans (tF1 w) (tF2 w))) (fun w => tF1 w) (fun w => tback (ttrans (tB1 w) (tB2 w)))
    (fun w => tB1 w)

end

/-! ## The level at the transposition `xy`: the frame `(yyxyx, xyxyx, zyxyx)` -/

section
variable {x y z : Word}

/-- the first front clause of the tie at the frame `(yyxyx, xyxyx, zyxyx)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_xy_f1 (w : Word) :
    TTie x y z (Word.tri (Word.tri x y (Word.tri x y x)) (Word.tri y y (Word.tri x y x)) w)
      (Word.tri (Word.tri y y (Word.tri x y x)) (Word.tri z y (Word.tri x y x)) w) :=
  ttrans (tlift x y (Word.tri x y x) (Word.tri y y (Word.tri x y x)) w)
    (ttrans (tpush (tlift x y x (Word.tri y y (Word.tri x y x)) w))
    (ttrans (tpush (tpush (tN23 x y y (Word.tri x y x) w)))
    (ttrans (tpush (tpush (tpush (tN23 y x y x w))))
    (ttrans (tbpair (tB_yx_zy x))
    (ttrans (tF_xz_yx _)
    (ttrans (tpush (tbpair (tB_yx_xz y)))
    (ttrans (tpush (tF_yx_zy _))
    (ttrans (tbpair (tB_xz_yx y))
    (ttrans (tpush (tpush (tF_zy_xz _)))
    (ttrans (tback (tpush (tpush (tpush (tN23 y x y x w)))))
    (ttrans (tback (tpush (tpush (tN23 x z y (Word.tri x y x) w))))
    (ttrans (tback (tpush (tlift x y x (Word.tri z y (Word.tri x y x)) w)))
    (tback (tlift y y (Word.tri x y x) (Word.tri z y (Word.tri x y x)) w))))))))))))))

/-- the second front clause of the tie at the frame `(yyxyx, xyxyx, zyxyx)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_xy_f2 (w : Word) :
    TTie x y z (Word.tri (Word.tri y y (Word.tri x y x)) (Word.tri z y (Word.tri x y x)) w)
      (Word.tri (Word.tri z y (Word.tri x y x)) (Word.tri x y (Word.tri x y x)) w) :=
  ttrans (tlift y y (Word.tri x y x) (Word.tri z y (Word.tri x y x)) w)
    (ttrans (tpush (tlift x y x (Word.tri z y (Word.tri x y x)) w))
    (ttrans (tpush (tpush (tN23 x z y (Word.tri x y x) w)))
    (ttrans (tpush (tpush (tpush (tN23 y x y x w))))
    (ttrans (tbpair (tB_yx_xz y))
    (ttrans (tF_yx_zy _)
    (ttrans (tpush (tF_zy_xz _))
    (ttrans (tpush (tpush (tF_xz_yx _)))
    (ttrans (tpush (tbpair (tB_zy_yx x)))
    (ttrans (tback (tpush (tpush (tpush (tN23 y x y x w)))))
    (ttrans (tback (tpush (tpush (tN23 x x y (Word.tri x y x) w))))
    (ttrans (tback (tpush (tlift x y x (Word.tri x y (Word.tri x y x)) w)))
    (tback (tlift z y (Word.tri x y x) (Word.tri x y (Word.tri x y x)) w)))))))))))))

/-- the first back clause of the tie at the frame `(yyxyx, xyxyx, zyxyx)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_xy_b1 (w : Word) :
    TTie x y z (Word.tri w (Word.tri x y (Word.tri x y x)) (Word.tri y y (Word.tri x y x)))
      (Word.tri w (Word.tri y y (Word.tri x y x)) (Word.tri z y (Word.tri x y x))) :=
  ttrans (tN23 w x y (Word.tri x y x) (Word.tri y y (Word.tri x y x)))
    (ttrans (tpush (tN23 y x y x (Word.tri y y (Word.tri x y x))))
    (ttrans (tpush (tF_yx_zy _))
    (ttrans (tbpair (tB_xz_yx w))
    (ttrans (tpush (tpush (tF_yx_xz _)))
    (ttrans (tpush (tbpair (tB_yx_zy x)))
    (ttrans (tpush (tF_xz_yx _))
    (ttrans (tpush (tpush (tbpair (tB_zy_xz y))))
    (ttrans (tback (tpush (tN23 y x y x (Word.tri z y (Word.tri x y x)))))
    (tback (tN23 w y y (Word.tri x y x) (Word.tri z y (Word.tri x y x))))))))))))

/-- the second back clause of the tie at the frame `(yyxyx, xyxyx, zyxyx)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_xy_b2 (w : Word) :
    TTie x y z (Word.tri w (Word.tri y y (Word.tri x y x)) (Word.tri z y (Word.tri x y x)))
      (Word.tri w (Word.tri z y (Word.tri x y x)) (Word.tri x y (Word.tri x y x))) :=
  ttrans (tN23 w y y (Word.tri x y x) (Word.tri z y (Word.tri x y x)))
    (ttrans (tpush (tN23 y x y x (Word.tri z y (Word.tri x y x))))
    (ttrans (tpush (tF_yx_xz _))
    (ttrans (tbpair (tB_yx_zy w))
    (ttrans (tpush (tbpair (tB_zy_xz y)))
    (ttrans (tpush (tpush (tbpair (tB_xz_yx z))))
    (ttrans (tpush (tpush (tF_zy_yx _)))
    (ttrans (tback (tpush (tN23 y x y x (Word.tri x y (Word.tri x y x)))))
    (tback (tN23 w z y (Word.tri x y x) (Word.tri x y (Word.tri x y x)))))))))))

/-- the level map at the transposition `xy`: the tie at the frame `(yyxyx, xyxyx, zyxyx)`, all four of its clauses, is
inside the tie at `(x, y, z)` -/
theorem plain_rung2_xy {u v : Word}
    (h : TTie (Word.tri y y (Word.tri x y x)) (Word.tri x y (Word.tri x y x)) (Word.tri z y (Word.tri x y x)) u v) :
    TTie x y z u v :=
  h (TTie x y z) trefl tmeet tcong tN12 tN23 plvl_xy_f1 plvl_xy_f2 plvl_xy_b1 plvl_xy_b2

end

/-! ## The level at the transposition `xz`: the frame `(zzyzy, yzyzy, xzyzy)` -/

section
variable {x y z : Word}

/-- the first front clause of the tie at the frame `(zzyzy, yzyzy, xzyzy)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_xz_f1 (w : Word) :
    TTie x y z (Word.tri (Word.tri y z (Word.tri y z y)) (Word.tri z z (Word.tri y z y)) w)
      (Word.tri (Word.tri z z (Word.tri y z y)) (Word.tri x z (Word.tri y z y)) w) :=
  ttrans (tlift y z (Word.tri y z y) (Word.tri z z (Word.tri y z y)) w)
    (ttrans (tpush (tlift y z y (Word.tri z z (Word.tri y z y)) w))
    (ttrans (tpush (tpush (tN23 y z z (Word.tri y z y) w)))
    (ttrans (tpush (tpush (tpush (tN23 z y z y w))))
    (ttrans (tbpair (tB_zy_xz y))
    (ttrans (tF_yx_zy _)
    (ttrans (tpush (tbpair (tB_zy_yx z)))
    (ttrans (tpush (tF_zy_xz _))
    (ttrans (tbpair (tB_yx_zy z))
    (ttrans (tpush (tpush (tF_xz_yx _)))
    (ttrans (tback (tpush (tpush (tpush (tN23 z y z y w)))))
    (ttrans (tback (tpush (tpush (tN23 y x z (Word.tri y z y) w))))
    (ttrans (tback (tpush (tlift y z y (Word.tri x z (Word.tri y z y)) w)))
    (tback (tlift z z (Word.tri y z y) (Word.tri x z (Word.tri y z y)) w))))))))))))))

/-- the second front clause of the tie at the frame `(zzyzy, yzyzy, xzyzy)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_xz_f2 (w : Word) :
    TTie x y z (Word.tri (Word.tri z z (Word.tri y z y)) (Word.tri x z (Word.tri y z y)) w)
      (Word.tri (Word.tri x z (Word.tri y z y)) (Word.tri y z (Word.tri y z y)) w) :=
  ttrans (tlift z z (Word.tri y z y) (Word.tri x z (Word.tri y z y)) w)
    (ttrans (tpush (tlift y z y (Word.tri x z (Word.tri y z y)) w))
    (ttrans (tpush (tpush (tN23 y x z (Word.tri y z y) w)))
    (ttrans (tpush (tpush (tpush (tN23 z y z y w))))
    (ttrans (tbpair (tB_zy_yx z))
    (ttrans (tF_zy_xz _)
    (ttrans (tpush (tF_xz_yx _))
    (ttrans (tpush (tpush (tF_yx_zy _)))
    (ttrans (tpush (tbpair (tB_xz_zy y)))
    (ttrans (tback (tpush (tpush (tpush (tN23 z y z y w)))))
    (ttrans (tback (tpush (tpush (tN23 y y z (Word.tri y z y) w))))
    (ttrans (tback (tpush (tlift y z y (Word.tri y z (Word.tri y z y)) w)))
    (tback (tlift x z (Word.tri y z y) (Word.tri y z (Word.tri y z y)) w)))))))))))))

/-- the first back clause of the tie at the frame `(zzyzy, yzyzy, xzyzy)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_xz_b1 (w : Word) :
    TTie x y z (Word.tri w (Word.tri y z (Word.tri y z y)) (Word.tri z z (Word.tri y z y)))
      (Word.tri w (Word.tri z z (Word.tri y z y)) (Word.tri x z (Word.tri y z y))) :=
  ttrans (tN23 w y z (Word.tri y z y) (Word.tri z z (Word.tri y z y)))
    (ttrans (tpush (tN23 z y z y (Word.tri z z (Word.tri y z y))))
    (ttrans (tpush (tF_zy_xz _))
    (ttrans (tbpair (tB_yx_zy w))
    (ttrans (tpush (tpush (tF_zy_yx _)))
    (ttrans (tpush (tbpair (tB_zy_xz y)))
    (ttrans (tpush (tF_yx_zy _))
    (ttrans (tpush (tpush (tbpair (tB_xz_yx z))))
    (ttrans (tback (tpush (tN23 z y z y (Word.tri x z (Word.tri y z y)))))
    (tback (tN23 w z z (Word.tri y z y) (Word.tri x z (Word.tri y z y))))))))))))

/-- the second back clause of the tie at the frame `(zzyzy, yzyzy, xzyzy)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_xz_b2 (w : Word) :
    TTie x y z (Word.tri w (Word.tri z z (Word.tri y z y)) (Word.tri x z (Word.tri y z y)))
      (Word.tri w (Word.tri x z (Word.tri y z y)) (Word.tri y z (Word.tri y z y))) :=
  ttrans (tN23 w z z (Word.tri y z y) (Word.tri x z (Word.tri y z y)))
    (ttrans (tpush (tN23 z y z y (Word.tri x z (Word.tri y z y))))
    (ttrans (tpush (tF_zy_yx _))
    (ttrans (tbpair (tB_zy_xz w))
    (ttrans (tpush (tbpair (tB_xz_yx z)))
    (ttrans (tpush (tpush (tbpair (tB_yx_zy x))))
    (ttrans (tpush (tpush (tF_xz_zy _)))
    (ttrans (tback (tpush (tN23 z y z y (Word.tri y z (Word.tri y z y)))))
    (tback (tN23 w x z (Word.tri y z y) (Word.tri y z (Word.tri y z y)))))))))))

/-- the level map at the transposition `xz`: the tie at the frame `(zzyzy, yzyzy, xzyzy)`, all four of its clauses, is
inside the tie at `(x, y, z)` -/
theorem plain_rung2_xz {u v : Word}
    (h : TTie (Word.tri z z (Word.tri y z y)) (Word.tri y z (Word.tri y z y)) (Word.tri x z (Word.tri y z y)) u v) :
    TTie x y z u v :=
  h (TTie x y z) trefl tmeet tcong tN12 tN23 plvl_xz_f1 plvl_xz_f2 plvl_xz_b1 plvl_xz_b2

end

/-! ## The level at the transposition `yz`: the frame `(xxzxz, zxzxz, yxzxz)` -/

section
variable {x y z : Word}

/-- the first front clause of the tie at the frame `(xxzxz, zxzxz, yxzxz)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_yz_f1 (w : Word) :
    TTie x y z (Word.tri (Word.tri z x (Word.tri z x z)) (Word.tri x x (Word.tri z x z)) w)
      (Word.tri (Word.tri x x (Word.tri z x z)) (Word.tri y x (Word.tri z x z)) w) :=
  ttrans (tlift z x (Word.tri z x z) (Word.tri x x (Word.tri z x z)) w)
    (ttrans (tpush (tlift z x z (Word.tri x x (Word.tri z x z)) w))
    (ttrans (tpush (tpush (tN23 z x x (Word.tri z x z) w)))
    (ttrans (tpush (tpush (tpush (tN23 x z x z w))))
    (ttrans (tbpair (tB_xz_yx z))
    (ttrans (tF_zy_xz _)
    (ttrans (tpush (tbpair (tB_xz_zy x)))
    (ttrans (tpush (tF_xz_yx _))
    (ttrans (tbpair (tB_zy_xz x))
    (ttrans (tpush (tpush (tF_yx_zy _)))
    (ttrans (tback (tpush (tpush (tpush (tN23 x z x z w)))))
    (ttrans (tback (tpush (tpush (tN23 z y x (Word.tri z x z) w))))
    (ttrans (tback (tpush (tlift z x z (Word.tri y x (Word.tri z x z)) w)))
    (tback (tlift x x (Word.tri z x z) (Word.tri y x (Word.tri z x z)) w))))))))))))))

/-- the second front clause of the tie at the frame `(xxzxz, zxzxz, yxzxz)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_yz_f2 (w : Word) :
    TTie x y z (Word.tri (Word.tri x x (Word.tri z x z)) (Word.tri y x (Word.tri z x z)) w)
      (Word.tri (Word.tri y x (Word.tri z x z)) (Word.tri z x (Word.tri z x z)) w) :=
  ttrans (tlift x x (Word.tri z x z) (Word.tri y x (Word.tri z x z)) w)
    (ttrans (tpush (tlift z x z (Word.tri y x (Word.tri z x z)) w))
    (ttrans (tpush (tpush (tN23 z y x (Word.tri z x z) w)))
    (ttrans (tpush (tpush (tpush (tN23 x z x z w))))
    (ttrans (tbpair (tB_xz_zy x))
    (ttrans (tF_xz_yx _)
    (ttrans (tpush (tF_yx_zy _))
    (ttrans (tpush (tpush (tF_zy_xz _)))
    (ttrans (tpush (tbpair (tB_yx_xz z)))
    (ttrans (tback (tpush (tpush (tpush (tN23 x z x z w)))))
    (ttrans (tback (tpush (tpush (tN23 z z x (Word.tri z x z) w))))
    (ttrans (tback (tpush (tlift z x z (Word.tri z x (Word.tri z x z)) w)))
    (tback (tlift y x (Word.tri z x z) (Word.tri z x (Word.tri z x z)) w)))))))))))))

/-- the first back clause of the tie at the frame `(xxzxz, zxzxz, yxzxz)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_yz_b1 (w : Word) :
    TTie x y z (Word.tri w (Word.tri z x (Word.tri z x z)) (Word.tri x x (Word.tri z x z)))
      (Word.tri w (Word.tri x x (Word.tri z x z)) (Word.tri y x (Word.tri z x z))) :=
  ttrans (tN23 w z x (Word.tri z x z) (Word.tri x x (Word.tri z x z)))
    (ttrans (tpush (tN23 x z x z (Word.tri x x (Word.tri z x z))))
    (ttrans (tpush (tF_xz_yx _))
    (ttrans (tbpair (tB_zy_xz w))
    (ttrans (tpush (tpush (tF_xz_zy _)))
    (ttrans (tpush (tbpair (tB_xz_yx z)))
    (ttrans (tpush (tF_zy_xz _))
    (ttrans (tpush (tpush (tbpair (tB_yx_zy x))))
    (ttrans (tback (tpush (tN23 x z x z (Word.tri y x (Word.tri z x z)))))
    (tback (tN23 w x x (Word.tri z x z) (Word.tri y x (Word.tri z x z))))))))))))

/-- the second back clause of the tie at the frame `(xxzxz, zxzxz, yxzxz)`, in the tie at `(x, y, z)`, at every word -/
theorem plvl_yz_b2 (w : Word) :
    TTie x y z (Word.tri w (Word.tri x x (Word.tri z x z)) (Word.tri y x (Word.tri z x z)))
      (Word.tri w (Word.tri y x (Word.tri z x z)) (Word.tri z x (Word.tri z x z))) :=
  ttrans (tN23 w x x (Word.tri z x z) (Word.tri y x (Word.tri z x z)))
    (ttrans (tpush (tN23 x z x z (Word.tri y x (Word.tri z x z))))
    (ttrans (tpush (tF_xz_zy _))
    (ttrans (tbpair (tB_xz_yx w))
    (ttrans (tpush (tbpair (tB_yx_zy x)))
    (ttrans (tpush (tpush (tbpair (tB_zy_xz y))))
    (ttrans (tpush (tpush (tF_yx_xz _)))
    (ttrans (tback (tpush (tN23 x z x z (Word.tri z x (Word.tri z x z)))))
    (tback (tN23 w y x (Word.tri z x z) (Word.tri z x (Word.tri z x z)))))))))))

/-- the level map at the transposition `yz`: the tie at the frame `(xxzxz, zxzxz, yxzxz)`, all four of its clauses, is
inside the tie at `(x, y, z)` -/
theorem plain_rung2_yz {u v : Word}
    (h : TTie (Word.tri x x (Word.tri z x z)) (Word.tri z x (Word.tri z x z)) (Word.tri y x (Word.tri z x z)) u v) :
    TTie x y z u v :=
  h (TTie x y z) trefl tmeet tcong tN12 tN23 plvl_yz_f1 plvl_yz_f2 plvl_yz_b1 plvl_yz_b2

end

/-! ## The lap of the letters appended to a frame -/

/-- three steps of the centre `xz` in front of a word: the lap in front -/
noncomputable def pl3 (x z w : Word) : Word := Word.tri x z (Word.tri x z (Word.tri x z w))

/-- three steps of the centre `xz` behind a word: the lap behind -/
noncomputable def pr3 (x z w : Word) : Word := Word.tri (Word.tri (Word.tri w x z) x z) x z

section
variable {x y z : Word}

theorem spelled_x : Spelled x y z x := fun _ h _ => h x load_x

theorem spelled_y : Spelled x y z y := fun _ h _ => h y load_y

theorem spelled_z : Spelled x y z z := fun _ h _ => h z load_z

theorem spelled_tri {u c v : Word} (hu : Spelled x y z u) (hc : Spelled x y z c) (hv : Spelled x y z v) :
    Spelled x y z (Word.tri u c v) :=
  fun Q h t => t u c v (hu Q h t) (hc Q h t) (hv Q h t)

/-- the lap in front of `x` is the lap behind it -/
theorem plap_x :
    TTie x y z (Word.tri x z (Word.tri x z (Word.tri x z x)))
      (Word.tri (Word.tri (Word.tri x x z) x z) x z) :=
  ttrans (tpush (tF_xz_yx _))
    (ttrans (tbpair (tB_zy_xz x))
    (ttrans (tpush (tpush (tF_xz_zy _)))
    (ttrans (tpush (tpush (tB_yx_xz z)))
    (ttrans (tback (tlift x x z x (Word.tri z x z)))
    (tback (tlift (Word.tri x x z) x z x z))))))

/-- the lap in front of `y` is the lap behind it -/
theorem plap_y :
    TTie x y z (Word.tri x z (Word.tri x z (Word.tri x z y)))
      (Word.tri (Word.tri (Word.tri y x z) x z) x z) :=
  ttrans (tF_xz_yx _)
    (ttrans (tpush (tF_xz_zy _))
    (ttrans (tpush (tbpair (tB_yx_xz z)))
    (ttrans (tpush (tpush (tB_zy_xz z)))
    (ttrans (tback (tlift y x z x (Word.tri z x z)))
    (tback (tlift (Word.tri y x z) x z x z))))))

/-- the lap in front of `z` is the lap behind it -/
theorem plap_z :
    TTie x y z (Word.tri x z (Word.tri x z (Word.tri x z z)))
      (Word.tri (Word.tri (Word.tri z x z) x z) x z) :=
  ttrans (tF_xz_zy _)
    (ttrans (tbpair (tB_yx_xz z))
    (ttrans (tpush (tpush (tF_xz_yx _)))
    (ttrans (tpush (tbpair (tB_zy_xz z)))
    (ttrans (tback (tlift z x z x (Word.tri z x z)))
    (tback (tlift (Word.tri z x z) x z x z))))))

end

/-! Three pairs `a b` pass across a triplet, by the nesting tie alone, at any pair -/

/-- three pairs leave the first place -/
theorem pleft_out3 (a b u c v : Word) :
    ETie (pl3 a b (Word.tri u c v)) (Word.tri (pl3 a b u) c v) :=
  etrans (econg (erefl a) (erefl b) (econg (erefl a) (erefl b) (eback (elift a b u c v))))
    (etrans (econg (erefl a) (erefl b) (eback (elift a b (Word.tri a b u) c v)))
      (eback (elift a b (Word.tri a b (Word.tri a b u)) c v)))

/-- three pairs pass from the end of the first place to the front of the middle place -/
theorem pright_in3 (a b u c v : Word) :
    ETie (Word.tri (pr3 a b u) c v) (Word.tri u (pl3 a b c) v) :=
  etrans (eN12 (Word.tri (Word.tri u a b) a b) a b c v)
    (etrans (eN12 (Word.tri u a b) a b (Word.tri a b c) v) (eN12 u a b (Word.tri a b (Word.tri a b c)) v))

/-- three pairs pass from the end of the middle place to the front of the last place -/
theorem pleft_mid3 (a b u c v : Word) :
    ETie (Word.tri u (pr3 a b c) v) (Word.tri u c (pl3 a b v)) :=
  etrans (eN23 u (Word.tri (Word.tri c a b) a b) a b v)
    (etrans (eN23 u (Word.tri c a b) a b (Word.tri a b v)) (eN23 u c a b (Word.tri a b (Word.tri a b v))))

/-- three pairs leave the last place -/
theorem pright_out3 (a b u c v : Word) :
    ETie (Word.tri u c (pr3 a b v)) (pr3 a b (Word.tri u c v)) :=
  etrans (eback (elift u c (Word.tri (Word.tri v a b) a b) a b))
    (etrans (econg (eback (elift u c (Word.tri v a b) a b)) (erefl a) (erefl b))
      (econg (econg (eback (elift u c v a b)) (erefl a) (erefl b)) (erefl a) (erefl b)))

section
variable {x y z : Word}

/-- the lap in front of a word written from the loads is the lap behind it -/
theorem plap_central {w : Word} (hw : Spelled x y z w) : TTie x y z (pl3 x z w) (pr3 x z w) :=
  hw (fun w => TTie x y z (pl3 x z w) (pr3 x z w))
    (fun _ hl => hl (fun l => TTie x y z (pl3 x z l) (pr3 x z l)) plap_x plap_y plap_z)
    (fun u c v hu hc hv =>
      ttrans (etie (pleft_out3 x z u c v))
        (ttrans (tcong hu (trefl c) (trefl v))
          (ttrans (etie (pright_in3 x z u c v))
            (ttrans (tcong (trefl u) hc (trefl v))
              (ttrans (etie (pleft_mid3 x z u c v))
                (ttrans (tcong (trefl u) (trefl c) hv) (etie (pright_out3 x z u c v))))))))

theorem pl3_cong {u v : Word} (h : TTie x y z u v) : TTie x y z (pl3 x z u) (pl3 x z v) :=
  tpush (tpush (tpush h))

theorem pr3_cong {u v : Word} (h : TTie x y z u v) : TTie x y z (pr3 x z u) (pr3 x z v) :=
  tcong (tcong (tcong h (trefl x) (trefl z)) (trefl x) (trefl z)) (trefl x) (trefl z)

/-- the lap behind each of two written words, before a word, is two laps in front of the three -/
theorem front_lap {p q : Word} (hp : Spelled x y z p) (hq : Spelled x y z q) (w : Word) :
    TTie x y z (Word.tri (pr3 x z p) (pr3 x z q) w) (pl3 x z (pl3 x z (Word.tri p q w))) :=
  ttrans (tcong (tback (plap_central hp)) (trefl _) (trefl w))
    (ttrans (tback (etie (pleft_out3 x z p (pr3 x z q) w)))
      (pl3_cong
        (ttrans (tcong (trefl p) (tback (plap_central hq)) (trefl w))
          (ttrans (tback (etie (pright_in3 x z p q w)))
            (ttrans (tcong (tback (plap_central hp)) (trefl q) (trefl w))
              (tback (etie (pleft_out3 x z p q w))))))))

/-- the lap behind each of two words, after a word, is two laps behind the three, the second word written -/
theorem back_lap {q : Word} (p : Word) (hq : Spelled x y z q) (w : Word) :
    TTie x y z (Word.tri w (pr3 x z p) (pr3 x z q)) (pr3 x z (pr3 x z (Word.tri w p q))) :=
  ttrans (etie (pright_out3 x z w (pr3 x z p) q))
    (pr3_cong
      (ttrans (etie (pleft_mid3 x z w p q))
        (ttrans (tcong (trefl w) (trefl p) (plap_central hq))
          (etie (pright_out3 x z w p q)))))

/-- the lap shift: if a frame of written words carries the tie, the same frame with the lap of the letters behind
each load carries it too -/
theorem plap_shift {X Y Z u v : Word} (hX : Spelled x y z X) (hY : Spelled x y z Y) (hZ : Spelled x y z Z)
    (h0 : ∀ (u v : Word), TTie X Y Z u v → TTie x y z u v)
    (h : TTie (pr3 x z X) (pr3 x z Y) (pr3 x z Z) u v) : TTie x y z u v :=
  h (TTie x y z) trefl tmeet tcong tN12 tN23
    (fun w => ttrans (front_lap hY hX w)
      (ttrans (pl3_cong (pl3_cong (h0 _ _ (tF1 w)))) (tback (front_lap hX hZ w))))
    (fun w => ttrans (front_lap hX hZ w)
      (ttrans (pl3_cong (pl3_cong (h0 _ _ (tF2 w)))) (tback (front_lap hZ hY w))))
    (fun w => ttrans (back_lap Y hX w)
      (ttrans (pr3_cong (pr3_cong (h0 _ _ (tB1 w)))) (tback (back_lap X hZ w))))
    (fun w => ttrans (back_lap X hZ w)
      (ttrans (pr3_cong (pr3_cong (h0 _ _ (tB2 w)))) (tback (back_lap Z hY w))))

end

/-! ## The level map at `k = 3, 5, 6`: instances of the lap shift -/

section
variable {x y z : Word}

/-- the loads followed by the lap carry the tie: the identity at `k = 3` -/
theorem plain_rung3 {u v : Word}
    (h : TTie (pr3 x z x)
      (pr3 x z y)
      (pr3 x z z) u v) :
    TTie x y z u v :=
  plap_shift
    spelled_x
    spelled_y
    spelled_z
    (fun _ _ k => k) h

/-- the rotation `(y, z, x)` of the loads followed by the lap carries the tie (`k = 3`) -/
theorem plain_rung3_rot {u v : Word}
    (h : TTie (pr3 x z y)
      (pr3 x z z)
      (pr3 x z x) u v) :
    TTie x y z u v :=
  plap_shift
    spelled_y
    spelled_z
    spelled_x
    (fun _ _ k => prot k) h

/-- the rotation `(z, x, y)` of the loads followed by the lap carries the tie (`k = 3`) -/
theorem plain_rung3_rot2 {u v : Word}
    (h : TTie (pr3 x z z)
      (pr3 x z x)
      (pr3 x z y) u v) :
    TTie x y z u v :=
  plap_shift
    spelled_z
    spelled_x
    spelled_y
    (fun _ _ k => prot (prot k)) h

/-- the level map at the transposition `xy` at `k = 5`: the frame of `plain_rung2_xy` with the lap behind each load
carries the tie -/
theorem plain_rung5_xy {u v : Word}
    (h : TTie (pr3 x z (Word.tri y y (Word.tri x y x)))
      (pr3 x z (Word.tri x y (Word.tri x y x)))
      (pr3 x z (Word.tri z y (Word.tri x y x))) u v) :
    TTie x y z u v :=
  plap_shift
    (spelled_tri spelled_y spelled_y (spelled_tri spelled_x spelled_y spelled_x))
    (spelled_tri spelled_x spelled_y (spelled_tri spelled_x spelled_y spelled_x))
    (spelled_tri spelled_z spelled_y (spelled_tri spelled_x spelled_y spelled_x))
    (fun _ _ k => plain_rung2_xy k) h

/-- the level map at the transposition `xz` at `k = 5`: the frame of `plain_rung2_xz` with the lap behind each load
carries the tie -/
theorem plain_rung5_xz {u v : Word}
    (h : TTie (pr3 x z (Word.tri z z (Word.tri y z y)))
      (pr3 x z (Word.tri y z (Word.tri y z y)))
      (pr3 x z (Word.tri x z (Word.tri y z y))) u v) :
    TTie x y z u v :=
  plap_shift
    (spelled_tri spelled_z spelled_z (spelled_tri spelled_y spelled_z spelled_y))
    (spelled_tri spelled_y spelled_z (spelled_tri spelled_y spelled_z spelled_y))
    (spelled_tri spelled_x spelled_z (spelled_tri spelled_y spelled_z spelled_y))
    (fun _ _ k => plain_rung2_xz k) h

/-- the level map at the transposition `yz` at `k = 5`: the frame of `plain_rung2_yz` with the lap behind each load
carries the tie -/
theorem plain_rung5_yz {u v : Word}
    (h : TTie (pr3 x z (Word.tri x x (Word.tri z x z)))
      (pr3 x z (Word.tri z x (Word.tri z x z)))
      (pr3 x z (Word.tri y x (Word.tri z x z))) u v) :
    TTie x y z u v :=
  plap_shift
    (spelled_tri spelled_x spelled_x (spelled_tri spelled_z spelled_x spelled_z))
    (spelled_tri spelled_z spelled_x (spelled_tri spelled_z spelled_x spelled_z))
    (spelled_tri spelled_y spelled_x (spelled_tri spelled_z spelled_x spelled_z))
    (fun _ _ k => plain_rung2_yz k) h

/-- the loads followed by two laps carry the tie: the identity at `k = 6`, by two instances of the lap shift -/
theorem plain_rung6 {u v : Word}
    (h : TTie (pr3 x z (pr3 x z x))
      (pr3 x z (pr3 x z y))
      (pr3 x z (pr3 x z z)) u v) :
    TTie x y z u v :=
  plap_shift
    (spelled_tri (spelled_tri (spelled_tri spelled_x spelled_x spelled_z) spelled_x spelled_z) spelled_x spelled_z)
    (spelled_tri (spelled_tri (spelled_tri spelled_y spelled_x spelled_z) spelled_x spelled_z) spelled_x spelled_z)
    (spelled_tri (spelled_tri (spelled_tri spelled_z spelled_x spelled_z) spelled_x spelled_z) spelled_x spelled_z)
    (fun _ _ k => plain_rung3 k) h

end

end Tristar3

#print axioms Tristar3.pturn_y
#print axioms Tristar3.pturn_x
#print axioms Tristar3.pturn_z
#print axioms Tristar3.prot
#print axioms Tristar3.plvl_xy_f1
#print axioms Tristar3.plvl_xy_f2
#print axioms Tristar3.plvl_xy_b1
#print axioms Tristar3.plvl_xy_b2
#print axioms Tristar3.plain_rung2_xy
#print axioms Tristar3.plvl_xz_f1
#print axioms Tristar3.plvl_xz_f2
#print axioms Tristar3.plvl_xz_b1
#print axioms Tristar3.plvl_xz_b2
#print axioms Tristar3.plain_rung2_xz
#print axioms Tristar3.plvl_yz_f1
#print axioms Tristar3.plvl_yz_f2
#print axioms Tristar3.plvl_yz_b1
#print axioms Tristar3.plvl_yz_b2
#print axioms Tristar3.plain_rung2_yz
#print axioms Tristar3.spelled_x
#print axioms Tristar3.spelled_y
#print axioms Tristar3.spelled_z
#print axioms Tristar3.spelled_tri
#print axioms Tristar3.plap_x
#print axioms Tristar3.plap_y
#print axioms Tristar3.plap_z
#print axioms Tristar3.pleft_out3
#print axioms Tristar3.pright_in3
#print axioms Tristar3.pleft_mid3
#print axioms Tristar3.pright_out3
#print axioms Tristar3.plap_central
#print axioms Tristar3.pl3_cong
#print axioms Tristar3.pr3_cong
#print axioms Tristar3.front_lap
#print axioms Tristar3.back_lap
#print axioms Tristar3.plap_shift
#print axioms Tristar3.plain_rung3
#print axioms Tristar3.plain_rung3_rot
#print axioms Tristar3.plain_rung3_rot2
#print axioms Tristar3.plain_rung5_xy
#print axioms Tristar3.plain_rung5_xz
#print axioms Tristar3.plain_rung5_yz
#print axioms Tristar3.plain_rung6
