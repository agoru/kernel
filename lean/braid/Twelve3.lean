module

prelude
public import Cube3

/-!
# The closing of twelve loads: the row bsa twice tied to six loads gives twelve loads to two laps

Over `Tri3` and `Cube3`. At each load `s`, with `a` the next load and `b` the one before in the turn
`x -> y -> z -> x`, the closing ties the row `bsa` taken twice to the load taken six times:

    zxy.zxy ~ xxxxxx        xyz.xyz ~ yyyyyy        yzx.yzx ~ zzzzzz

Each side is a row of six loads, not a word, so the closing is written as the centre tie writes its pairs: before
every word `w`, as the comb `[m1 m2 [m3 m4 [m5 m6 w]]]`, and after every word, as `[w m1 [m2 m3 [m4 m5 m6]]]`,
every place read alike. The closings after a word are the duals of those before a
word: the duality exchanges the closings at `x` and `z` and keeps the one at `y`. `TwelveTie x y z` is the centre tie
`TTie x y z` with these six clauses. The closings are premises of the shell: clauses of its tie, not derived from the
centre tie. Nothing is read back, and no neutral is written.

**What is proved here.**
- the rules of `TwelveTie` as theorems, `wpush`, and `wtie`: the centre tie is inside it; the clauses `wF1`, `wF2`,
  `wB1`, `wB2` are numbered as `tF1`, `tF2`, `tB1`, `tB2` of `Tri3`, so `wB1` is the dual of `wF2` read backwards and
  `wB2` that of `wF1`;
- `wclose_dual_*`, `wclose_comb_*`: the duality of the frame takes each side of a closing before a word to a row read
  backwards after the dual word, which the lift reads as the side of the closing after a word at the dual load: the
  six clauses are one family, closed under the duality as the centre tie is;
- `twelve_x`, `twelve_y`, `twelve_z`: twelve loads `s` are two laps, `yx.yx.yx.yx.yx.yx`, before every word. The last
  six loads are closed to the row `bsa` twice, and six loads `s` followed by `bsa.bsa` are two laps in the centre tie
  alone (`six_rows_*` of `Cube3`).

Under `prelude`: no inductive type declared, no recursor named, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Tristar3

/-- the centre tie of the frame `(x, y, z)` with the closing of twelve loads: at each load `s`, the row `bsa` twice is
tied to six loads `s`, `zxy.zxy ~ xxxxxx`, `xyz.xyz ~ yyyyyy`, `yzx.yzx ~ zzzzzz`, before every word and after every
word. The closings are premises of the shell, clauses of this tie, not derived from the centre tie -/
def TwelveTie (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop),
    (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    (∀ (a b c d e : Word), R (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e))) →
    (∀ (w : Word), R (Word.tri y x w) (Word.tri x z w)) →
    (∀ (w : Word), R (Word.tri x z w) (Word.tri z y w)) →
    (∀ (w : Word), R (Word.tri w y x) (Word.tri w x z)) →
    (∀ (w : Word), R (Word.tri w x z) (Word.tri w z y)) →
    (∀ (w : Word), R (Word.tri z x (Word.tri y z (Word.tri x y w)))
      (Word.tri x x (Word.tri x x (Word.tri x x w)))) →
    (∀ (w : Word), R (Word.tri x y (Word.tri z x (Word.tri y z w)))
      (Word.tri y y (Word.tri y y (Word.tri y y w)))) →
    (∀ (w : Word), R (Word.tri y z (Word.tri x y (Word.tri z x w)))
      (Word.tri z z (Word.tri z z (Word.tri z z w)))) →
    (∀ (w : Word), R (Word.tri w z (Word.tri x y (Word.tri z x y)))
      (Word.tri w x (Word.tri x x (Word.tri x x x)))) →
    (∀ (w : Word), R (Word.tri w x (Word.tri y z (Word.tri x y z)))
      (Word.tri w y (Word.tri y y (Word.tri y y y)))) →
    (∀ (w : Word), R (Word.tri w y (Word.tri z x (Word.tri y z x)))
      (Word.tri w z (Word.tri z z (Word.tri z z z)))) →
    R u v

section
variable {x y z : Word}

theorem wrefl (w : Word) : TwelveTie x y z w w := fun _ r _ _ _ _ _ _ _ _ _ _ _ _ _ _ => r w

theorem wmeet {s a c : Word} (h : TwelveTie x y z s a) (k : TwelveTie x y z s c) : TwelveTie x y z a c :=
  fun R r m g l e f1 f2 b1 b2 cx cy cz dx dy dz =>
    m (h R r m g l e f1 f2 b1 b2 cx cy cz dx dy dz)
      (k R r m g l e f1 f2 b1 b2 cx cy cz dx dy dz)

theorem wback {a b : Word} (h : TwelveTie x y z a b) : TwelveTie x y z b a := wmeet h (wrefl a)

theorem wtrans {a b c : Word} (h : TwelveTie x y z a b) (k : TwelveTie x y z b c) : TwelveTie x y z a c := wmeet (wback h) k

theorem wcong {u u' c c' v v' : Word} (hu : TwelveTie x y z u u') (hc : TwelveTie x y z c c') (hv : TwelveTie x y z v v') :
    TwelveTie x y z (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m g l e f1 f2 b1 b2 cx cy cz dx dy dz =>
    g (hu R r m g l e f1 f2 b1 b2 cx cy cz dx dy dz)
      (hc R r m g l e f1 f2 b1 b2 cx cy cz dx dy dz)
      (hv R r m g l e f1 f2 b1 b2 cx cy cz dx dy dz)

theorem wN12 (a b c d e : Word) : TwelveTie x y z (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) :=
  fun _ _ _ _ h _ _ _ _ _ _ _ _ _ _ _ => h a b c d e

theorem wN23 (a b c d e : Word) : TwelveTie x y z (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  fun _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ => h a b c d e

theorem wlift (a b c d e : Word) : TwelveTie x y z (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  wtrans (wN12 a b c d e) (wN23 a b c d e)

theorem wF1 (w : Word) : TwelveTie x y z (Word.tri y x w) (Word.tri x z w) := fun _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ => h w

theorem wF2 (w : Word) : TwelveTie x y z (Word.tri x z w) (Word.tri z y w) := fun _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ => h w

theorem wB1 (w : Word) : TwelveTie x y z (Word.tri w y x) (Word.tri w x z) := fun _ _ _ _ _ _ _ _ h _ _ _ _ _ _ _ => h w

theorem wB2 (w : Word) : TwelveTie x y z (Word.tri w x z) (Word.tri w z y) := fun _ _ _ _ _ _ _ _ _ h _ _ _ _ _ _ => h w

/-- congruence in the last place, with the first two kept -/
theorem wpush {a b u v : Word} (h : TwelveTie x y z u v) : TwelveTie x y z (Word.tri a b u) (Word.tri a b v) :=
  wcong (wrefl a) (wrefl b) h

/-- the centre tie is inside `TwelveTie` -/
theorem wtie {u v : Word} (h : TTie x y z u v) : TwelveTie x y z u v :=
  h (TwelveTie x y z) wrefl wmeet wcong wN12 wN23 wF1 wF2 wB1 wB2

/-- the closing at `x`, before every word: `zxy.zxy ~ xxxxxx`, a clause of `TwelveTie`, a premise of the shell and not
derived from the centre tie -/
theorem wclose_x (w : Word) :
    TwelveTie x y z (Word.tri z x (Word.tri y z (Word.tri x y w)))
      (Word.tri x x (Word.tri x x (Word.tri x x w))) :=
  fun _ _ _ _ _ _ _ _ _ _ h _ _ _ _ _ => h w

/-- the closing at `y`, before every word: `xyz.xyz ~ yyyyyy`, a clause of `TwelveTie`, a premise of the shell and not
derived from the centre tie -/
theorem wclose_y (w : Word) :
    TwelveTie x y z (Word.tri x y (Word.tri z x (Word.tri y z w)))
      (Word.tri y y (Word.tri y y (Word.tri y y w))) :=
  fun _ _ _ _ _ _ _ _ _ _ _ h _ _ _ _ => h w

/-- the closing at `z`, before every word: `yzx.yzx ~ zzzzzz`, a clause of `TwelveTie`, a premise of the shell and not
derived from the centre tie -/
theorem wclose_z (w : Word) :
    TwelveTie x y z (Word.tri y z (Word.tri x y (Word.tri z x w)))
      (Word.tri z z (Word.tri z z (Word.tri z z w))) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h _ _ _ => h w

/-- the closing at `x`, after every word: `zxy.zxy ~ xxxxxx`, a clause of `TwelveTie`, a premise of the shell and not
derived from the centre tie -/
theorem wclose_back_x (w : Word) :
    TwelveTie x y z (Word.tri w z (Word.tri x y (Word.tri z x y)))
      (Word.tri w x (Word.tri x x (Word.tri x x x))) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ h _ _ => h w

/-- the closing at `y`, after every word: `xyz.xyz ~ yyyyyy`, a clause of `TwelveTie`, a premise of the shell and not
derived from the centre tie -/
theorem wclose_back_y (w : Word) :
    TwelveTie x y z (Word.tri w x (Word.tri y z (Word.tri x y z)))
      (Word.tri w y (Word.tri y y (Word.tri y y y))) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h _ => h w

/-- the closing at `z`, after every word: `yzx.yzx ~ zzzzzz`, a clause of `TwelveTie`, a premise of the shell and not
derived from the centre tie -/
theorem wclose_back_z (w : Word) :
    TwelveTie x y z (Word.tri w y (Word.tri z x (Word.tri y z x)))
      (Word.tri w z (Word.tri z z (Word.tri z z z))) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h w

/-- the duality of the frame takes the first side of the closing at `x`, the row `zxyzxy` before `w`, to that row read
backwards with `x` and `z` exchanged, after the dual `w'` of `w` -/
theorem wclose_dual_x {w w' : Word} (h : TDual x y z w w') :
    TDual x y z (Word.tri z x (Word.tri y z (Word.tri x y w)))
      (Word.tri (Word.tri (Word.tri w' y z) x y) z x) :=
  TDual.tri (TDual.zx x y z) (TDual.xz x y z)
        (TDual.tri (TDual.yy x y z) (TDual.zx x y z)
            (TDual.tri (TDual.xz x y z) (TDual.yy x y z) h))

/-- read by the lift, that row is the first side of the closing at `z` after a word: `yzxyzx` after `w'` -/
theorem wclose_comb_x (w' : Word) :
    ETie (Word.tri (Word.tri (Word.tri w' y z) x y) z x)
      (Word.tri w' y (Word.tri z x (Word.tri y z x))) :=
  etrans (elift (Word.tri w' y z) x y z x) (elift w' y z x (Word.tri y z x))

/-- the duality of the frame takes the second side of the closing at `x`, the row `xxxxxx` before `w`, to that row read
backwards with `x` and `z` exchanged, after the dual `w'` of `w` -/
theorem wclose_dual_x' {w w' : Word} (h : TDual x y z w w') :
    TDual x y z (Word.tri x x (Word.tri x x (Word.tri x x w)))
      (Word.tri (Word.tri (Word.tri w' z z) z z) z z) :=
  TDual.tri (TDual.xz x y z) (TDual.xz x y z)
        (TDual.tri (TDual.xz x y z) (TDual.xz x y z)
            (TDual.tri (TDual.xz x y z) (TDual.xz x y z) h))

/-- read by the lift, that row is the second side of the closing at `z` after a word: `zzzzzz` after `w'` -/
theorem wclose_comb_x' (w' : Word) :
    ETie (Word.tri (Word.tri (Word.tri w' z z) z z) z z)
      (Word.tri w' z (Word.tri z z (Word.tri z z z))) :=
  etrans (elift (Word.tri w' z z) z z z z) (elift w' z z z (Word.tri z z z))

/-- the duality of the frame takes the first side of the closing at `y`, the row `xyzxyz` before `w`, to that row read
backwards with `x` and `z` exchanged, after the dual `w'` of `w` -/
theorem wclose_dual_y {w w' : Word} (h : TDual x y z w w') :
    TDual x y z (Word.tri x y (Word.tri z x (Word.tri y z w)))
      (Word.tri (Word.tri (Word.tri w' x y) z x) y z) :=
  TDual.tri (TDual.xz x y z) (TDual.yy x y z)
        (TDual.tri (TDual.zx x y z) (TDual.xz x y z)
            (TDual.tri (TDual.yy x y z) (TDual.zx x y z) h))

/-- read by the lift, that row is the first side of the closing at `y` after a word: `xyzxyz` after `w'` -/
theorem wclose_comb_y (w' : Word) :
    ETie (Word.tri (Word.tri (Word.tri w' x y) z x) y z)
      (Word.tri w' x (Word.tri y z (Word.tri x y z))) :=
  etrans (elift (Word.tri w' x y) z x y z) (elift w' x y z (Word.tri x y z))

/-- the duality of the frame takes the second side of the closing at `y`, the row `yyyyyy` before `w`, to that row read
backwards with `x` and `z` exchanged, after the dual `w'` of `w` -/
theorem wclose_dual_y' {w w' : Word} (h : TDual x y z w w') :
    TDual x y z (Word.tri y y (Word.tri y y (Word.tri y y w)))
      (Word.tri (Word.tri (Word.tri w' y y) y y) y y) :=
  TDual.tri (TDual.yy x y z) (TDual.yy x y z)
        (TDual.tri (TDual.yy x y z) (TDual.yy x y z)
            (TDual.tri (TDual.yy x y z) (TDual.yy x y z) h))

/-- read by the lift, that row is the second side of the closing at `y` after a word: `yyyyyy` after `w'` -/
theorem wclose_comb_y' (w' : Word) :
    ETie (Word.tri (Word.tri (Word.tri w' y y) y y) y y)
      (Word.tri w' y (Word.tri y y (Word.tri y y y))) :=
  etrans (elift (Word.tri w' y y) y y y y) (elift w' y y y (Word.tri y y y))

/-- the duality of the frame takes the first side of the closing at `z`, the row `yzxyzx` before `w`, to that row read
backwards with `x` and `z` exchanged, after the dual `w'` of `w` -/
theorem wclose_dual_z {w w' : Word} (h : TDual x y z w w') :
    TDual x y z (Word.tri y z (Word.tri x y (Word.tri z x w)))
      (Word.tri (Word.tri (Word.tri w' z x) y z) x y) :=
  TDual.tri (TDual.yy x y z) (TDual.zx x y z)
        (TDual.tri (TDual.xz x y z) (TDual.yy x y z)
            (TDual.tri (TDual.zx x y z) (TDual.xz x y z) h))

/-- read by the lift, that row is the first side of the closing at `x` after a word: `zxyzxy` after `w'` -/
theorem wclose_comb_z (w' : Word) :
    ETie (Word.tri (Word.tri (Word.tri w' z x) y z) x y)
      (Word.tri w' z (Word.tri x y (Word.tri z x y))) :=
  etrans (elift (Word.tri w' z x) y z x y) (elift w' z x y (Word.tri z x y))

/-- the duality of the frame takes the second side of the closing at `z`, the row `zzzzzz` before `w`, to that row read
backwards with `x` and `z` exchanged, after the dual `w'` of `w` -/
theorem wclose_dual_z' {w w' : Word} (h : TDual x y z w w') :
    TDual x y z (Word.tri z z (Word.tri z z (Word.tri z z w)))
      (Word.tri (Word.tri (Word.tri w' x x) x x) x x) :=
  TDual.tri (TDual.zx x y z) (TDual.zx x y z)
        (TDual.tri (TDual.zx x y z) (TDual.zx x y z)
            (TDual.tri (TDual.zx x y z) (TDual.zx x y z) h))

/-- read by the lift, that row is the second side of the closing at `x` after a word: `xxxxxx` after `w'` -/
theorem wclose_comb_z' (w' : Word) :
    ETie (Word.tri (Word.tri (Word.tri w' x x) x x) x x)
      (Word.tri w' x (Word.tri x x (Word.tri x x x))) :=
  etrans (elift (Word.tri w' x x) x x x x) (elift w' x x x (Word.tri x x x))

/-- `xxxxxxxxxxxx ~ lap.lap`: twelve loads `x` are two laps in the closing of twelve loads, with nothing read back: the
last six are the row `zxy` twice, which completes the first six to two laps -/
theorem twelve_x (W : Word) :
    TwelveTie x y z (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x (Word.tri x x W))))))
      (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x W)))))) :=
  wtrans (wback (wpush (wpush (wpush (wclose_x W)))))
    (wtie (six_rows_x W))

/-- `yyyyyyyyyyyy ~ lap.lap`: twelve loads `y` are two laps in the closing of twelve loads, with nothing read back: the
last six are the row `xyz` twice, which completes the first six to two laps -/
theorem twelve_y (W : Word) :
    TwelveTie x y z (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y (Word.tri y y W))))))
      (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x W)))))) :=
  wtrans (wback (wpush (wpush (wpush (wclose_y W)))))
    (wtie (six_rows_y W))

/-- `zzzzzzzzzzzz ~ lap.lap`: twelve loads `z` are two laps in the closing of twelve loads, with nothing read back: the
last six are the row `yzx` twice, which completes the first six to two laps -/
theorem twelve_z (W : Word) :
    TwelveTie x y z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z (Word.tri z z W))))))
      (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y x W)))))) :=
  wtrans (wback (wpush (wpush (wpush (wclose_z W)))))
    (wtie (six_rows_z W))

end

end Tristar3

#print axioms Tristar3.wrefl
#print axioms Tristar3.wmeet
#print axioms Tristar3.wback
#print axioms Tristar3.wtrans
#print axioms Tristar3.wcong
#print axioms Tristar3.wN12
#print axioms Tristar3.wN23
#print axioms Tristar3.wlift
#print axioms Tristar3.wF1
#print axioms Tristar3.wF2
#print axioms Tristar3.wB1
#print axioms Tristar3.wB2
#print axioms Tristar3.wpush
#print axioms Tristar3.wtie
#print axioms Tristar3.wclose_x
#print axioms Tristar3.wclose_y
#print axioms Tristar3.wclose_z
#print axioms Tristar3.wclose_back_x
#print axioms Tristar3.wclose_back_y
#print axioms Tristar3.wclose_back_z
#print axioms Tristar3.wclose_dual_x
#print axioms Tristar3.wclose_comb_x
#print axioms Tristar3.wclose_dual_x'
#print axioms Tristar3.wclose_comb_x'
#print axioms Tristar3.wclose_dual_y
#print axioms Tristar3.wclose_comb_y
#print axioms Tristar3.wclose_dual_y'
#print axioms Tristar3.wclose_comb_y'
#print axioms Tristar3.wclose_dual_z
#print axioms Tristar3.wclose_comb_z
#print axioms Tristar3.wclose_dual_z'
#print axioms Tristar3.wclose_comb_z'
#print axioms Tristar3.twelve_x
#print axioms Tristar3.twelve_y
#print axioms Tristar3.twelve_z
