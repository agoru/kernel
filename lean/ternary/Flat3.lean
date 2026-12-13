module

prelude
public import Cube3

/-!
# The flat closing: three ties of three legs give six legs to the lap

Over `Tri3` and `Cube3`. At each leg `s`, with `a` the next leg and `b` the one before in the turn
`x -> y -> z -> x`, the closing ties the cube `sss` to the row `bsa`:

    xxx ~ zxy        yyy ~ xyz        zzz ~ yzx

Each side is a row of three legs, so a word: the closings are `[x x x] ~ [z x y]`, `[y y y] ~ [x y z]` and
`[z z z] ~ [y z x]`. `FlatTie x y z` is the centre
tie `TTie x y z` with these three clauses. The closings are premises of the shell: clauses of its tie, not derived from
the centre tie (that the centre tie alone does not tie `s^6` to the lap is a fact of the free model, checked by
`lean/gen_close.py`, not a theorem). It has no rule with a premise beyond the positive tie's: nothing is read back,
and no neutral is written. The congruence and the nesting tie carry the closings into every place. The duality of the frame exchanges the
closings at `x` and `z` and keeps the one at `y` (`fclose_dual_*`), so the three are one family, closed under the
duality as the centre tie is.

**What is proved here.**
- the rules of `FlatTie` as theorems, and `ftie`: the centre tie is inside it;
- `flat_x`, `flat_y`, `flat_z`: `xxxxxx ~ lap`, `yyyyyy ~ lap`, `zzzzzz ~ lap`, before every word, the lap written
  `yx.yx.yx`. The first cube is closed to the row `bsa`, and `bsa.sss` is the lap in the centre tie alone
  (`row_cube_*` of `Cube3`).

So the leg taken six times meets the lap, six legs on each side: the flat shell's tie `x^6 ~ lap`, at every leg, from
ties of three legs and with no reading back. That the closing is the screw motions of the triangular lattice at every
count is checked in the free model (`checks/flat.py`), not here.

Under `prelude`: no inductive type, no recursor, no `Eq`, `Or`, `And`, `Exists`, no axiom.
-/

@[expose] public section

namespace Tristar3

/-- the centre tie of the frame `(x, y, z)` with the flat closing: at each leg `s`, the cube `sss` is tied to the row
`bsa`, `xxx ~ zxy`, `yyy ~ xyz`, `zzz ~ yzx`, each a word of three legs. The closings are premises of the shell, clauses
of this tie, not derived from the centre tie -/
def FlatTie (x y z : Word) (u v : Word) : Prop :=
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
    R (Word.tri x x x) (Word.tri z x y) →
    R (Word.tri y y y) (Word.tri x y z) →
    R (Word.tri z z z) (Word.tri y z x) →
    R u v

section
variable {x y z : Word}

theorem frefl (w : Word) : FlatTie x y z w w := fun _ r _ _ _ _ _ _ _ _ _ _ _ => r w

theorem fmeet {s a c : Word} (h : FlatTie x y z s a) (k : FlatTie x y z s c) : FlatTie x y z a c :=
  fun R r m g l e f1 f2 b1 b2 cx cy cz =>
    m (h R r m g l e f1 f2 b1 b2 cx cy cz)
      (k R r m g l e f1 f2 b1 b2 cx cy cz)

theorem fback {a b : Word} (h : FlatTie x y z a b) : FlatTie x y z b a := fmeet h (frefl a)

theorem ftrans {a b c : Word} (h : FlatTie x y z a b) (k : FlatTie x y z b c) : FlatTie x y z a c := fmeet (fback h) k

theorem fcong {u u' c c' v v' : Word} (hu : FlatTie x y z u u') (hc : FlatTie x y z c c') (hv : FlatTie x y z v v') :
    FlatTie x y z (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m g l e f1 f2 b1 b2 cx cy cz =>
    g (hu R r m g l e f1 f2 b1 b2 cx cy cz)
      (hc R r m g l e f1 f2 b1 b2 cx cy cz)
      (hv R r m g l e f1 f2 b1 b2 cx cy cz)

theorem fN12 (a b c d e : Word) : FlatTie x y z (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) :=
  fun _ _ _ _ h _ _ _ _ _ _ _ _ => h a b c d e

theorem fN23 (a b c d e : Word) : FlatTie x y z (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  fun _ _ _ _ _ h _ _ _ _ _ _ _ => h a b c d e

theorem flift (a b c d e : Word) : FlatTie x y z (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  ftrans (fN12 a b c d e) (fN23 a b c d e)

theorem fF1 (w : Word) : FlatTie x y z (Word.tri y x w) (Word.tri x z w) := fun _ _ _ _ _ _ h _ _ _ _ _ _ => h w

theorem fF2 (w : Word) : FlatTie x y z (Word.tri x z w) (Word.tri z y w) := fun _ _ _ _ _ _ _ h _ _ _ _ _ => h w

theorem fB1 (w : Word) : FlatTie x y z (Word.tri w y x) (Word.tri w x z) := fun _ _ _ _ _ _ _ _ h _ _ _ _ => h w

theorem fB2 (w : Word) : FlatTie x y z (Word.tri w x z) (Word.tri w z y) := fun _ _ _ _ _ _ _ _ _ h _ _ _ => h w

/-- the centre tie is inside `FlatTie` -/
theorem ftie {u v : Word} (h : TTie x y z u v) : FlatTie x y z u v :=
  h (FlatTie x y z) frefl fmeet fcong fN12 fN23 fF1 fF2 fB1 fB2

/-- the closing at `x`: `xxx ~ zxy`, a clause of `FlatTie`, a premise of the shell and not derived from the centre tie
-/
theorem fclose_x : FlatTie x y z (Word.tri x x x) (Word.tri z x y) :=
  fun _ _ _ _ _ _ _ _ _ _ h _ _ => h

/-- the closing at `y`: `yyy ~ xyz`, a clause of `FlatTie`, a premise of the shell and not derived from the centre tie
-/
theorem fclose_y : FlatTie x y z (Word.tri y y y) (Word.tri x y z) :=
  fun _ _ _ _ _ _ _ _ _ _ _ h _ => h

/-- the closing at `z`: `zzz ~ yzx`, a clause of `FlatTie`, a premise of the shell and not derived from the centre tie
-/
theorem fclose_z : FlatTie x y z (Word.tri z z z) (Word.tri y z x) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ h => h

/-- the duality of the frame exchanges the two sides of the closing at `x` with those at `z`: `[x x x] <-> [z z z]` -/
theorem fclose_dual_xz : TDual x y z (Word.tri x x x) (Word.tri z z z) :=
  TDual.tri (TDual.xz x y z) (TDual.xz x y z) (TDual.xz x y z)

/-- and `[z x y] <-> [y z x]` -/
theorem fclose_dual_xz' : TDual x y z (Word.tri z x y) (Word.tri y z x) :=
  TDual.tri (TDual.zx x y z) (TDual.xz x y z) (TDual.yy x y z)

/-- the duality keeps both sides of the closing at `y`: `[y y y]` -/
theorem fclose_dual_y : TDual x y z (Word.tri y y y) (Word.tri y y y) :=
  TDual.tri (TDual.yy x y z) (TDual.yy x y z) (TDual.yy x y z)

/-- and `[x y z]` -/
theorem fclose_dual_y' : TDual x y z (Word.tri x y z) (Word.tri x y z) :=
  TDual.tri (TDual.xz x y z) (TDual.yy x y z) (TDual.zx x y z)

/-- `xxxxxx ~ lap`: six legs `x` are the lap in the flat closing, with nothing read back: the first cube is the row
`zxy`, which completes the second to the lap -/
theorem flat_x (W : Word) :
    FlatTie x y z (Word.tri x x (Word.tri x x (Word.tri x x W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ftrans (fback (flift x x x x (Word.tri x x W)))
    (ftrans (fcong fclose_x (frefl x) (frefl (Word.tri x x W)))
    (ftrans (flift z x y x (Word.tri x x W))
    (ftie (row_cube_x W))))

/-- `yyyyyy ~ lap`: six legs `y` are the lap in the flat closing, with nothing read back: the first cube is the row
`xyz`, which completes the second to the lap -/
theorem flat_y (W : Word) :
    FlatTie x y z (Word.tri y y (Word.tri y y (Word.tri y y W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ftrans (fback (flift y y y y (Word.tri y y W)))
    (ftrans (fcong fclose_y (frefl y) (frefl (Word.tri y y W)))
    (ftrans (flift x y z y (Word.tri y y W))
    (ftie (row_cube_y W))))

/-- `zzzzzz ~ lap`: six legs `z` are the lap in the flat closing, with nothing read back: the first cube is the row
`yzx`, which completes the second to the lap -/
theorem flat_z (W : Word) :
    FlatTie x y z (Word.tri z z (Word.tri z z (Word.tri z z W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ftrans (fback (flift z z z z (Word.tri z z W)))
    (ftrans (fcong fclose_z (frefl z) (frefl (Word.tri z z W)))
    (ftrans (flift y z x z (Word.tri z z W))
    (ftie (row_cube_z W))))

end

end Tristar3

#print axioms Tristar3.frefl
#print axioms Tristar3.fmeet
#print axioms Tristar3.fback
#print axioms Tristar3.ftrans
#print axioms Tristar3.fcong
#print axioms Tristar3.fN12
#print axioms Tristar3.fN23
#print axioms Tristar3.flift
#print axioms Tristar3.fF1
#print axioms Tristar3.fF2
#print axioms Tristar3.fB1
#print axioms Tristar3.fB2
#print axioms Tristar3.ftie
#print axioms Tristar3.fclose_x
#print axioms Tristar3.fclose_y
#print axioms Tristar3.fclose_z
#print axioms Tristar3.fclose_dual_xz
#print axioms Tristar3.fclose_dual_xz'
#print axioms Tristar3.fclose_dual_y
#print axioms Tristar3.fclose_dual_y'
#print axioms Tristar3.flat_x
#print axioms Tristar3.flat_y
#print axioms Tristar3.flat_z
