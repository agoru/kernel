module

prelude
public import Prelude3

/-!
# The TriStar tie over three letters, in the plain writing

The tie of the self-dual letter to the dual pair, the meets, the turn and the lap, over three letters, each place of
the act read alike.

**The law of M, over the kernel's word.** This file and the files of `braid/` over it are the law of M and its
families, kept beside the kernel and outside it: the kernel is `ternary/`, written by `emit.py`. The words are the kernel's
(`ternary/Prelude3`): the plain terms of the three letters `A`, `B`, `C` and the ternary act `Word.tri`, written
`[u c w]`, an inductive type of four constructors, with no carrier to apply a word to. Lean writes its recursor (under
`prelude` it writes no other eliminator: no case analysis, no `noConfusion`, no size); no declaration here names it, so
a word is never eliminated here: the one elimination is that of a tie's leastness, at a motive closed under the tie's
rules. The one import is the prelude. The act writes its three places one after another, and every place is read alike:
no place is read through the exchange of two letters.

**The frame.** Every statement below is at three words `x`, `y`, `z`: `x` and `z` the dual loads, `y` the self-dual
load. The duality `TDual` exchanges `x` and `z`, keeps `y`, and reverses every act: `[u c w] <-> [w* c* u*]`. The
six relabellings of the letters are six frames; `ABC` instances the frame `(x, y, z) = (A, C, B)` (`A`, `B` dual,
`C` self-dual).

**The positive tie.** `ETie`: reflexivity, the meet of two words tied to one, the congruence in the three places, and
the nesting tie: `[[a b c] d e] ~ [a [b c d] e]` and `[a [b c d] e] ~ [a b [c d e]]`, the three nestings of one row of
five, the middle one between the two others. The lift `[[a b c] d e] ~ [a b [c d e]]` is a theorem (`elift`). There is
no centre rule.

**The tie.** `TTie x y z` is the positive tie with the centre of `M = <x, y, z | yx = xz = zy>` written plainly, before
every word and after every word:

    [y x w] ~ [x z w] ~ [z y w]          (front)
    [w y x] ~ [w x z] ~ [w z y]          (back, the dual of the front)

The centre `δ` is one step, `yx ~ xz ~ zy`, in the carrier the dual braid relations of three strands, the centre a
step and not a word. A row of letters is a right comb, `[m1 m2 [m3 m4 [...]]]`, read in order.

**What is compiled here** (all under `prelude`, `#print axioms` empty):
- the rules of the positive tie and of the tie, as theorems (the clauses numbered as written: `tF1`
  `[y x w] ~ [x z w]`, `tF2` `[x z w] ~ [z y w]`, `tB1` `[w y x] ~ [w x z]`, `tB2` `[w x z] ~ [w z y]`; the dual of
  `tF1` is `tB2` read backwards and that of `tF2` is `tB1` read backwards, and under rho the starred first back
  clause goes to `tB2` read backwards, the second to `tB1` read backwards), and the clauses both ways (`tF_*`,
  `tB_*`); `etie`: the positive tie is inside the tie; `front_dual_*`: each back clause is the dual of a front clause;
- **the meets are theorems** (no meet is assumed): `meet_xz` `xzx ~ zxz`, `meet_xy` `xyx ~ yxy`, `meet_yz`
  `yzy ~ zyz`, the three braid relations of half-length 3;
- **the self-dual letter is tied to the dual pair**: `tristar_xz`, `tristar_zz`, the TriStar word `zyx` (the self-dual
  load between the dual loads) tied to the meet words `xzx` and `zxz`; it is self-dual (`tristar_sd`), and so is the
  class (`meet_xz_sd`);
- **the centre turns the loads**: `turn_x`, `turn_z`, `turn_y`, in every context;
- **one lap for the three pairs**: `lap_xz`, `lap_xy`, `lap_yz`, the square of each pair's meet word is three steps of
  the centre, `yxyxyx`; `lap_central_x`, `_y`, `_z`: the lap commutes with every load;
- `meet_turn_*`, `count3_*`: the other ties at count 3; `both_orientations`; the instances at the prelude's letters.

Each tie between two rows is proved by the nesting tie and a shortest chain of moves of `M`.

No statement here separates two words or counts classes. That the letters are apart, that the classes are as many as
the free model shows, and the counts are model-side: facts of the free model, not theorems, since a statement that two
words are not tied would be a denial. The kernel holds ties alone, so it states no "exactly": such a result is
model-side, and needs no normal-form metatheorem here.
-/

@[expose] public section

namespace Tristar3

/-! ## The positive tie -/

def ETie (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    (∀ (a b c d e : Word), R (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e))) →
    R u v

theorem erefl (w : Word) : ETie w w := fun _ r _ _ _ _ => r w

theorem emeet {s a c : Word} (h : ETie s a) (k : ETie s c) : ETie a c :=
  fun R r m g n1 n2 => m (h R r m g n1 n2) (k R r m g n1 n2)

theorem eback {a b : Word} (h : ETie a b) : ETie b a := emeet h (erefl a)

theorem etrans {a b c : Word} (h : ETie a b) (k : ETie b c) : ETie a c := emeet (eback h) k

theorem econg {u u' c c' v v' : Word} (hu : ETie u u') (hc : ETie c c') (hv : ETie v v') :
    ETie (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m g n1 n2 => g (hu R r m g n1 n2) (hc R r m g n1 n2) (hv R r m g n1 n2)

/-- the first nesting tie: `[[a b c] d e] ~ [a [b c d] e]` -/
theorem eN12 (a b c d e : Word) : ETie (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) :=
  fun _ _ _ _ n1 _ => n1 a b c d e

/-- the second nesting tie: `[a [b c d] e] ~ [a b [c d e]]` -/
theorem eN23 (a b c d e : Word) : ETie (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  fun _ _ _ _ _ n2 => n2 a b c d e

/-- the lift is a theorem: the first nesting tied to the last through the middle one -/
theorem elift (a b c d e : Word) : ETie (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  etrans (eN12 a b c d e) (eN23 a b c d e)

/-! ## The duality of the frame -/

/-- the duality: `x <-> z`, `y <-> y`, and `[u c w] <-> [w* c* u*]` -/
def TDual (x y z : Word) (u v : Word) : Prop :=
  ∀ (Q : Word → Word → Prop), Q x z → Q z x → Q y y →
    (∀ {u u' c c' w w' : Word}, Q u u' → Q c c' → Q w w' → Q (Word.tri u c w) (Word.tri w' c' u')) → Q u v

theorem TDual.xz (x y z : Word) : TDual x y z x z := fun _ h _ _ _ => h

theorem TDual.zx (x y z : Word) : TDual x y z z x := fun _ _ h _ _ => h

theorem TDual.yy (x y z : Word) : TDual x y z y y := fun _ _ _ h _ => h

theorem TDual.tri {x y z u u' c c' w w' : Word} (hu : TDual x y z u u') (hc : TDual x y z c c')
    (hw : TDual x y z w w') : TDual x y z (Word.tri u c w) (Word.tri w' c' u') :=
  fun Q a b d t => t (hu Q a b d t) (hc Q a b d t) (hw Q a b d t)

/-- the duality is an involution, as a relation -/
theorem tdual_symm {x y z u v : Word} (h : TDual x y z u v) : TDual x y z v u :=
  h (fun a b => TDual x y z b a) (TDual.zx x y z) (TDual.xz x y z) (TDual.yy x y z)
    (fun hu hc hw => TDual.tri hw hc hu)

/-! ## The TriStar tie -/

/-- the positive tie with the TriStar tie of the frame `(x, y, z)`: the three pairs `yx`, `xz`, `zy` write one step, the
centre, before every word and after every word -/
def TTie (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    (∀ (a b c d e : Word), R (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e))) →
    (∀ (w : Word), R (Word.tri y x w) (Word.tri x z w)) →
    (∀ (w : Word), R (Word.tri x z w) (Word.tri z y w)) →
    (∀ (w : Word), R (Word.tri w y x) (Word.tri w x z)) →
    (∀ (w : Word), R (Word.tri w x z) (Word.tri w z y)) →
    R u v

section
variable {x y z : Word}

theorem trefl (w : Word) : TTie x y z w w := fun _ r _ _ _ _ _ _ _ _ => r w

theorem tmeet {s a c : Word} (h : TTie x y z s a) (k : TTie x y z s c) : TTie x y z a c :=
  fun R r m g n1 n2 f1 f2 b1 b2 => m (h R r m g n1 n2 f1 f2 b1 b2) (k R r m g n1 n2 f1 f2 b1 b2)

theorem tback {a b : Word} (h : TTie x y z a b) : TTie x y z b a := tmeet h (trefl a)

theorem ttrans {a b c : Word} (h : TTie x y z a b) (k : TTie x y z b c) : TTie x y z a c := tmeet (tback h) k

theorem tcong {u u' c c' v v' : Word} (hu : TTie x y z u u') (hc : TTie x y z c c') (hv : TTie x y z v v') :
    TTie x y z (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m g n1 n2 f1 f2 b1 b2 =>
    g (hu R r m g n1 n2 f1 f2 b1 b2) (hc R r m g n1 n2 f1 f2 b1 b2) (hv R r m g n1 n2 f1 f2 b1 b2)

theorem tN12 (a b c d e : Word) : TTie x y z (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) :=
  fun _ _ _ _ n1 _ _ _ _ _ => n1 a b c d e

theorem tN23 (a b c d e : Word) : TTie x y z (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  fun _ _ _ _ _ n2 _ _ _ _ => n2 a b c d e

/-- the lift: `[[a b c] d e] ~ [a b [c d e]]` -/
theorem tlift (a b c d e : Word) : TTie x y z (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  ttrans (tN12 a b c d e) (tN23 a b c d e)

/-- the positive tie is inside the tie -/
theorem etie {u v : Word} (h : ETie u v) : TTie x y z u v :=
  h (TTie x y z) trefl tmeet tcong tN12 tN23

/-- congruence in the last place, with the first two kept -/
theorem tpush {a b u v : Word} (h : TTie x y z u v) : TTie x y z (Word.tri a b u) (Word.tri a b v) :=
  tcong (trefl a) (trefl b) h

/-- a back pair across two acts: `[l a [b q r]] ~ [l a' [b' q r]]` from `[l a b] ~ [l a' b']`, by the lift -/
theorem tbpair {l a b a' b' q r : Word} (h : TTie x y z (Word.tri l a b) (Word.tri l a' b')) :
    TTie x y z (Word.tri l a (Word.tri b q r)) (Word.tri l a' (Word.tri b' q r)) :=
  ttrans (tback (tlift l a b q r)) (ttrans (tcong h (trefl q) (trefl r)) (tlift l a' b' q r))

end

/-! ## The front and the back: the centre as one step, both ways -/

section
variable {x y z : Word}

theorem tF1 (w : Word) : TTie x y z (Word.tri y x w) (Word.tri x z w) := fun _ _ _ _ _ _ f1 _ _ _ => f1 w

theorem tF2 (w : Word) : TTie x y z (Word.tri x z w) (Word.tri z y w) := fun _ _ _ _ _ _ _ f2 _ _ => f2 w

theorem tB1 (w : Word) : TTie x y z (Word.tri w y x) (Word.tri w x z) := fun _ _ _ _ _ _ _ _ b1 _ => b1 w

theorem tB2 (w : Word) : TTie x y z (Word.tri w x z) (Word.tri w z y) := fun _ _ _ _ _ _ _ _ _ b2 => b2 w

theorem tF_yx_xz (w : Word) : TTie x y z (Word.tri y x w) (Word.tri x z w) := tF1 w

theorem tF_yx_zy (w : Word) : TTie x y z (Word.tri y x w) (Word.tri z y w) := ttrans (tF1 w) (tF2 w)

theorem tF_xz_yx (w : Word) : TTie x y z (Word.tri x z w) (Word.tri y x w) := tback (tF1 w)

theorem tF_xz_zy (w : Word) : TTie x y z (Word.tri x z w) (Word.tri z y w) := tF2 w

theorem tF_zy_yx (w : Word) : TTie x y z (Word.tri z y w) (Word.tri y x w) := tback (ttrans (tF1 w) (tF2 w))

theorem tF_zy_xz (w : Word) : TTie x y z (Word.tri z y w) (Word.tri x z w) := tback (tF2 w)

theorem tB_yx_xz (w : Word) : TTie x y z (Word.tri w y x) (Word.tri w x z) := tB1 w

theorem tB_yx_zy (w : Word) : TTie x y z (Word.tri w y x) (Word.tri w z y) := ttrans (tB1 w) (tB2 w)

theorem tB_xz_yx (w : Word) : TTie x y z (Word.tri w x z) (Word.tri w y x) := tback (tB1 w)

theorem tB_xz_zy (w : Word) : TTie x y z (Word.tri w x z) (Word.tri w z y) := tB2 w

theorem tB_zy_yx (w : Word) : TTie x y z (Word.tri w z y) (Word.tri w y x) := tback (ttrans (tB1 w) (tB2 w))

theorem tB_zy_xz (w : Word) : TTie x y z (Word.tri w z y) (Word.tri w x z) := tback (tB2 w)

end

/-! ## Each back clause is the dual of a front clause -/

section
variable {x y z : Word}

/-- the dual of the front word `[y x w]` is the back word `[w* z y]` -/
theorem front_dual_yx {w w' : Word} (h : TDual x y z w w') :
    TDual x y z (Word.tri y x w) (Word.tri w' z y) := TDual.tri (TDual.yy x y z) (TDual.xz x y z) h

/-- the dual of the front word `[x z w]` is the back word `[w* x z]` -/
theorem front_dual_xz {w w' : Word} (h : TDual x y z w w') :
    TDual x y z (Word.tri x z w) (Word.tri w' x z) := TDual.tri (TDual.xz x y z) (TDual.zx x y z) h

/-- the dual of the front word `[z y w]` is the back word `[w* y x]` -/
theorem front_dual_zy {w w' : Word} (h : TDual x y z w w') :
    TDual x y z (Word.tri z y w) (Word.tri w' y x) := TDual.tri (TDual.zx x y z) (TDual.yy x y z) h

end

/-! ## The meets, the turn and the lap -/

section
variable {x y z : Word}

/-- the dual pair's meet: `xzx ~ zxz` -/
theorem meet_xz :
    TTie x y z (Word.tri x z x)
      (Word.tri z x z) :=
  ttrans (tF_xz_zy _)
    (tB_yx_xz z)

/-- the meet of `x` with the self-dual load: `xyx ~ yxy` -/
theorem meet_xy :
    TTie x y z (Word.tri x y x)
      (Word.tri y x y) :=
  ttrans (tB_yx_zy x)
    (tF_xz_yx _)

/-- the meet of the self-dual load with `z`: `yzy ~ zyz` -/
theorem meet_yz :
    TTie x y z (Word.tri y z y)
      (Word.tri z y z) :=
  ttrans (tB_zy_xz y)
    (tF_yx_zy _)

/-- the TriStar word `zyx`, the self-dual load between the dual loads, is tied to the dual pair's meet word `xzx` -/
theorem tristar_xz :
    TTie x y z (Word.tri z y x)
      (Word.tri x z x) :=
  tF_zy_xz _

/-- and to `zxz` -/
theorem tristar_zz :
    TTie x y z (Word.tri z y x)
      (Word.tri z x z) :=
  tB_yx_xz z

/-- the centre turns `x` to `z`: `yx.x ~ z.zy`, in every context -/
theorem turn_x (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri x P W))
      (Word.tri z z (Word.tri y P W)) :=
  ttrans (tF_yx_zy _)
    (tbpair (tB_yx_zy z))

/-- the centre turns `z` to `y`: `yx.z ~ y.zy`, in every context -/
theorem turn_z (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri z P W))
      (Word.tri y z (Word.tri y P W)) :=
  tbpair (tB_xz_zy y)

/-- the centre turns `y` to `x`: `yx.y ~ x.zy`, in every context -/
theorem turn_y (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri y P W))
      (Word.tri x z (Word.tri y P W)) :=
  tF_yx_xz _

/-- the square of the dual pair's meet is three steps of the centre, as combs: `xzxxzx ~ yxyxyx` -/
theorem lap_xz_comb (W : Word) :
    TTie x y z (Word.tri x z (Word.tri x x (Word.tri z x W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tF_xz_yx _)
    (ttrans (tpush (tbpair (tB_xz_zy x)))
    (tpush (tF_xz_yx _)))

/-- the square of `x`'s meet with the self-dual load is three steps of the centre, as combs: `xyxxyx ~ yxyxyx` -/
theorem lap_xy_comb (W : Word) :
    TTie x y z (Word.tri x y (Word.tri x x (Word.tri y x W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tbpair (tB_yx_zy x))
    (tF_xz_yx _)

/-- the square of the self-dual load's meet with `z` is three steps of the centre, as combs: `yzyyzy ~ yxyxyx` -/
theorem lap_yz_comb (W : Word) :
    TTie x y z (Word.tri y z (Word.tri y y (Word.tri z y W)))
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tbpair (tB_zy_xz y))
    (ttrans (tpush (tF_zy_yx _))
    (tpush (tpush (tF_zy_yx _))))

/-- the lap commutes with `x`, the lap written `yxyxyx` on the left and `xzxzxz` on the right -/
theorem lap_central_x (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri x P W))))
      (Word.tri x x (Word.tri z x (Word.tri z x (Word.tri z P W)))) :=
  ttrans (tF_yx_xz _)
    (ttrans (tbpair (tB_zy_xz x))
    (ttrans (tpush (tpush (tF_yx_zy _)))
    (tpush (tpush (tbpair (tB_yx_xz z))))))

/-- the lap commutes with `y` -/
theorem lap_central_y (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri y P W))))
      (Word.tri y x (Word.tri z x (Word.tri z x (Word.tri z P W)))) :=
  ttrans (tpush (tF_yx_zy _))
    (ttrans (tpush (tpush (tF_yx_xz _)))
    (ttrans (tpush (tbpair (tB_yx_xz z)))
    (tpush (tpush (tbpair (tB_zy_xz z))))))

/-- the lap commutes with `z` -/
theorem lap_central_z (P W : Word) :
    TTie x y z (Word.tri y x (Word.tri y x (Word.tri y x (Word.tri z P W))))
      (Word.tri z x (Word.tri z x (Word.tri z x (Word.tri z P W)))) :=
  ttrans (tF_yx_zy _)
    (ttrans (tpush (tF_yx_xz _))
    (ttrans (tbpair (tB_yx_xz z))
    (tpush (tbpair (tB_zy_xz z)))))

/-- the square of the dual pair's meet word, `[[x z x] [x z x] W]`, is three steps of the centre -/
theorem lap_xz (W : Word) :
    TTie x y z (Word.tri (Word.tri x z x) (Word.tri x z x) W)
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tlift x z x (Word.tri x z x) W)
    (ttrans (tpush (tN23 x x z x W))
    (ttrans (tF_xz_yx _)
    (ttrans (tpush (tbpair (tB_xz_zy x)))
    (tpush (tF_xz_yx _)))))

/-- the square of `x`'s meet with the self-dual load, `[[x y x] [x y x] W]`, is three steps of the centre -/
theorem lap_xy (W : Word) :
    TTie x y z (Word.tri (Word.tri x y x) (Word.tri x y x) W)
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tlift x y x (Word.tri x y x) W)
    (ttrans (tpush (tN23 x x y x W))
    (ttrans (tbpair (tB_yx_zy x))
    (tF_xz_yx _)))

/-- the square of the self-dual load's meet with `z`, `[[y z y] [y z y] W]`, is three steps of the centre -/
theorem lap_yz (W : Word) :
    TTie x y z (Word.tri (Word.tri y z y) (Word.tri y z y) W)
      (Word.tri y x (Word.tri y x (Word.tri y x W))) :=
  ttrans (tlift y z y (Word.tri y z y) W)
    (ttrans (tpush (tN23 y y z y W))
    (ttrans (tbpair (tB_zy_xz y))
    (ttrans (tpush (tF_zy_yx _))
    (tpush (tpush (tF_zy_yx _))))))

/-- the three squares are one lap -/
theorem one_lap (W : Word) :
    TTie x y z (Word.tri (Word.tri x z x) (Word.tri x z x) W)
      (Word.tri (Word.tri x y x) (Word.tri x y x) W) :=
  ttrans (tlift x z x (Word.tri x z x) W)
    (ttrans (tpush (tN23 x x z x W))
    (ttrans (tpush (tbpair (tB_xz_zy x)))
    (ttrans (tpush (tF_xz_yx _))
    (ttrans (tbpair (tB_zy_yx x))
    (ttrans (tback (tpush (tN23 x x y x W)))
    (tback (tlift x y x (Word.tri x y x) W)))))))

/-- the dual pair's meet word is the centre's turn of `x`: `xzx ~ yxx` (`δ x`) -/
theorem meet_turn_xz :
    TTie x y z (Word.tri x z x)
      (Word.tri y x x) :=
  tF_xz_yx _

/-- and `xzx ~ zzy` (`z δ`) -/
theorem meet_turn_xz' :
    TTie x y z (Word.tri x z x)
      (Word.tri z z y) :=
  ttrans (tF_xz_zy _)
    (tB_yx_zy z)

/-- `x`'s meet with the self-dual load is the centre's turn of `y`: `xyx ~ xzy` (`x δ`) -/
theorem meet_turn_xy :
    TTie x y z (Word.tri x y x)
      (Word.tri x z y) :=
  tB_yx_zy x

/-- the self-dual load's meet with `z` is the centre's turn of `z`: `yzy ~ yxz` (`y δ`) -/
theorem meet_turn_yz :
    TTie x y z (Word.tri y z y)
      (Word.tri y x z) :=
  tB_zy_xz y

/-- `zyy ~ xzy` -/
theorem count3_zyy :
    TTie x y z (Word.tri z y y)
      (Word.tri x z y) :=
  tF_zy_xz _

/-- `xxz ~ xzy` -/
theorem count3_xxz :
    TTie x y z (Word.tri x x z)
      (Word.tri x z y) :=
  tB_xz_zy x

/-- `xzz ~ zyz` -/
theorem count3_xzz :
    TTie x y z (Word.tri x z z)
      (Word.tri z y z) :=
  tF_xz_zy _

/-- `yyx ~ yxz` -/
theorem count3_yyx :
    TTie x y z (Word.tri y y x)
      (Word.tri y x z) :=
  tB_yx_xz y
/-- the TriStar word is self-dual -/
theorem tristar_sd : TDual x y z (Word.tri z y x) (Word.tri z y x) :=
  TDual.tri (TDual.zx x y z) (TDual.yy x y z) (TDual.xz x y z)

/-- the dual pair's meet ties a word to its dual -/
theorem meet_xz_sd : TDual x y z (Word.tri x z x) (Word.tri z x z) :=
  TDual.tri (TDual.xz x y z) (TDual.zx x y z) (TDual.xz x y z)

/-- the two other meets are dual to each other: the dual of `[x y x]` is `[z y z]`, of `[y x y]` is `[y z y]` -/
theorem meet_xy_dual : TDual x y z (Word.tri x y x) (Word.tri z y z) :=
  TDual.tri (TDual.xz x y z) (TDual.yy x y z) (TDual.xz x y z)

theorem meet_xy_dual' : TDual x y z (Word.tri y x y) (Word.tri y z y) :=
  TDual.tri (TDual.yy x y z) (TDual.xz x y z) (TDual.yy x y z)

end

/-! ## Both orientations at once: the second TriStar word joins the first

The relabelling `x <-> z` (with `y` kept and no reversal) gives the frame of the other orientation of the centre.
A relation closed under the positive rules and both frames' ties relates `[x y z]` to `[x z x]`; in one frame the
free model keeps `[x y z]` alone. Of the other frame's four clauses one is assumed, `[z x w] ~ [x y w]`. -/

theorem both_orientations {x y z : Word} (R : Word → Word → Prop) (r : ∀ (w : Word), R w w)
    (m : ∀ {s a c : Word}, R s a → R s c → R a c)
    (g : ∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v'))
    (n1 : ∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e))
    (n2 : ∀ (a b c d e : Word), R (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)))
    (f1 : ∀ (w : Word), R (Word.tri y x w) (Word.tri x z w)) (f2 : ∀ (w : Word), R (Word.tri x z w) (Word.tri z y w))
    (b1 : ∀ (w : Word), R (Word.tri w y x) (Word.tri w x z)) (b2 : ∀ (w : Word), R (Word.tri w x z) (Word.tri w z y))
    (f2' : ∀ (w : Word), R (Word.tri z x w) (Word.tri x y w)) :
    R (Word.tri x y z) (Word.tri x z x) :=
  have h1 : R (Word.tri x y z) (Word.tri z x z) := m (f2' z) (r (Word.tri z x z))
  have h2 : R (Word.tri x z x) (Word.tri z x z) := meet_xz R r m g n1 n2 f1 f2 b1 b2
  m (m h1 (r _)) (m h2 (r _))

/-! ## In the prelude's letters -/

/-- the frame of the prelude's letters: `A`, `B` dual, `C` self-dual; the dual pair's meet `ABA ~ BAB` -/
theorem ABC_meet :
    TTie Word.A Word.C Word.B (Word.tri Word.A Word.B Word.A)
      (Word.tri Word.B Word.A Word.B) :=
  ttrans (tF_xz_zy _)
    (tB_yx_xz Word.B)

/-- the TriStar word `BCA` is tied to `ABA` -/
theorem ABC_tristar :
    TTie Word.A Word.C Word.B (Word.tri Word.B Word.C Word.A)
      (Word.tri Word.A Word.B Word.A) :=
  tF_zy_xz _

/-- the square of `ABA` is the lap `CACACA` -/
theorem ABC_lap (W : Word) :
    TTie Word.A Word.C Word.B (Word.tri (Word.tri Word.A Word.B Word.A) (Word.tri Word.A Word.B Word.A) W)
      (Word.tri Word.C Word.A (Word.tri Word.C Word.A (Word.tri Word.C Word.A W))) :=
  ttrans (tlift Word.A Word.B Word.A (Word.tri Word.A Word.B Word.A) W)
    (ttrans (tpush (tN23 Word.A Word.A Word.B Word.A W))
    (ttrans (tF_xz_yx _)
    (ttrans (tpush (tbpair (tB_xz_zy Word.A)))
    (tpush (tF_xz_yx _)))))
end Tristar3

#print axioms Tristar3.erefl
#print axioms Tristar3.emeet
#print axioms Tristar3.eback
#print axioms Tristar3.etrans
#print axioms Tristar3.econg
#print axioms Tristar3.eN12
#print axioms Tristar3.eN23
#print axioms Tristar3.elift
#print axioms Tristar3.TDual.xz
#print axioms Tristar3.TDual.zx
#print axioms Tristar3.TDual.yy
#print axioms Tristar3.TDual.tri
#print axioms Tristar3.tdual_symm
#print axioms Tristar3.trefl
#print axioms Tristar3.tmeet
#print axioms Tristar3.tback
#print axioms Tristar3.ttrans
#print axioms Tristar3.tcong
#print axioms Tristar3.tN12
#print axioms Tristar3.tN23
#print axioms Tristar3.tlift
#print axioms Tristar3.etie
#print axioms Tristar3.tpush
#print axioms Tristar3.tbpair
#print axioms Tristar3.tF1
#print axioms Tristar3.tF2
#print axioms Tristar3.tB1
#print axioms Tristar3.tB2
#print axioms Tristar3.tF_yx_xz
#print axioms Tristar3.tF_yx_zy
#print axioms Tristar3.tF_xz_yx
#print axioms Tristar3.tF_xz_zy
#print axioms Tristar3.tF_zy_yx
#print axioms Tristar3.tF_zy_xz
#print axioms Tristar3.tB_yx_xz
#print axioms Tristar3.tB_yx_zy
#print axioms Tristar3.tB_xz_yx
#print axioms Tristar3.tB_xz_zy
#print axioms Tristar3.tB_zy_yx
#print axioms Tristar3.tB_zy_xz
#print axioms Tristar3.meet_xz
#print axioms Tristar3.meet_xy
#print axioms Tristar3.meet_yz
#print axioms Tristar3.tristar_xz
#print axioms Tristar3.tristar_zz
#print axioms Tristar3.front_dual_yx
#print axioms Tristar3.front_dual_xz
#print axioms Tristar3.front_dual_zy
#print axioms Tristar3.tristar_sd
#print axioms Tristar3.meet_xz_sd
#print axioms Tristar3.meet_xy_dual
#print axioms Tristar3.meet_xy_dual'
#print axioms Tristar3.turn_x
#print axioms Tristar3.turn_z
#print axioms Tristar3.turn_y
#print axioms Tristar3.lap_xz_comb
#print axioms Tristar3.lap_xy_comb
#print axioms Tristar3.lap_yz_comb
#print axioms Tristar3.lap_central_x
#print axioms Tristar3.lap_central_y
#print axioms Tristar3.lap_central_z
#print axioms Tristar3.lap_xz
#print axioms Tristar3.lap_xy
#print axioms Tristar3.lap_yz
#print axioms Tristar3.one_lap
#print axioms Tristar3.meet_turn_xz
#print axioms Tristar3.meet_turn_xz'
#print axioms Tristar3.meet_turn_xy
#print axioms Tristar3.meet_turn_yz
#print axioms Tristar3.count3_zyy
#print axioms Tristar3.count3_xxz
#print axioms Tristar3.count3_xzz
#print axioms Tristar3.count3_yyx
#print axioms Tristar3.both_orientations
#print axioms Tristar3.ABC_meet
#print axioms Tristar3.ABC_tristar
#print axioms Tristar3.ABC_lap
