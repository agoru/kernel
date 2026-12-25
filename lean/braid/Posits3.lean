module

prelude
public import Tri3

/-!
# The cube law with the read-back of any pair of words: its rules, P1 and P2

This module defines the tie `QTie`, the least relation that holds the rules below, and states each of its rules as a
theorem. Two kinds of its rules are its own, beside those of the positive tie: P1 and P2.
- **P1, the cube clauses.** For every ordered pair `(a, b)` of two of `x`, `y`, `z`, with `c` the third, the cube
  `aaa` crosses `b` and turns it into `c`: `[a a [a b w]] ~ [c a [a a w]]` before every word and
  `[[w a a] a b] ~ [[w c a] a a]` after every word. Six clauses each way, one for each ordered pair (`qF_ab`, `qB_ab`).
- **P2, the read-back.** `[a b u] ~ [a b v]` gives `u ~ v` (`qread`), and `[u a b] ~ [v a b]` gives `u ~ v`
  (`qdaer`), at any words `a`, `b`. It is a rule of the least relation with a premise, as the congruence is, and it
  names no letter. The act is ternary, so it takes off a pair of words, the two other places of one act, and never one
  letter alone.

The other rules of `QTie` are those of the positive tie `ETie` of `Tri3`: reflexivity (`qrefl`), the meet
(`qmeet`), the congruence in the three places (`qcong`) and the nesting tie (`qN12`, `qN23`).

**No direction is written.** The cube clauses are the orbit of one clause under the six relabellings of `x`, `y`, `z`
and the reading of every act backwards, which carries a clause before every word to one after every word; the
read-back names no letter and is read at both ends.

**Two laws.** The centre tie of `Tri3` (`yx ~ xz ~ zy`), the law of the dual braid monoid `M`, and this law are two laws
on the same words. What is derived from the rules of this one is in `Twist3`.

Over `Tri3`, whose word and positive tie it reads. `x`, `y`, `z` are any three words. Under `prelude`, `#print axioms`
empty.

Every least object defined here is a tie: its rules carry reflexivity and the meet, so a motive closed under them is an
equivalence relation. No statement here separates two words.
-/

@[expose] public section

namespace Tristar3

/-! ## The tie -/

/-- the positive tie with the cube clauses of `x`, `y`, `z` before and after every word (P1), read back at either end
(P2) -/
def QTie (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    (∀ (a b c d e : Word), R (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e))) →
    (∀ (w : Word), R (Word.tri x x (Word.tri x y w)) (Word.tri z x (Word.tri x x w))) →
    (∀ (w : Word), R (Word.tri x x (Word.tri x z w)) (Word.tri y x (Word.tri x x w))) →
    (∀ (w : Word), R (Word.tri y y (Word.tri y x w)) (Word.tri z y (Word.tri y y w))) →
    (∀ (w : Word), R (Word.tri y y (Word.tri y z w)) (Word.tri x y (Word.tri y y w))) →
    (∀ (w : Word), R (Word.tri z z (Word.tri z x w)) (Word.tri y z (Word.tri z z w))) →
    (∀ (w : Word), R (Word.tri z z (Word.tri z y w)) (Word.tri x z (Word.tri z z w))) →
    (∀ (w : Word), R (Word.tri (Word.tri w x x) x y) (Word.tri (Word.tri w z x) x x)) →
    (∀ (w : Word), R (Word.tri (Word.tri w x x) x z) (Word.tri (Word.tri w y x) x x)) →
    (∀ (w : Word), R (Word.tri (Word.tri w y y) y x) (Word.tri (Word.tri w z y) y y)) →
    (∀ (w : Word), R (Word.tri (Word.tri w y y) y z) (Word.tri (Word.tri w x y) y y)) →
    (∀ (w : Word), R (Word.tri (Word.tri w z z) z x) (Word.tri (Word.tri w y z) z z)) →
    (∀ (w : Word), R (Word.tri (Word.tri w z z) z y) (Word.tri (Word.tri w x z) z z)) →
    (∀ {a b u v : Word}, R (Word.tri a b u) (Word.tri a b v) → R u v) →
    (∀ {a b u v : Word}, R (Word.tri u a b) (Word.tri v a b) → R u v) →
    R u v

section
variable {x y z : Word}

/-! ## The rules of the positive tie -/

theorem qrefl (w : Word) : QTie x y z w w := fun _ r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => r w

theorem qmeet {s a c : Word} (h : QTie x y z s a) (k : QTie x y z s c) : QTie x y z a c :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2 => m (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2) (k R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2)

theorem qcong {u u' c c' v v' : Word} (hu : QTie x y z u u') (hc : QTie x y z c c') (hv : QTie x y z v v') :
    QTie x y z (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2 => g (hu R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2) (hc R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2) (hv R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2)

theorem qN12 (a b c d e : Word) : QTie x y z (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) :=
  fun _ _ _ _ n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => n1 a b c d e

theorem qN23 (a b c d e : Word) : QTie x y z (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  fun _ _ _ _ _ n2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => n2 a b c d e

/-! ## P1: the cube clauses -/

/-- P1: `xxx.y ~ z.xxx`, before every word -/
theorem qF_xy (w : Word) : QTie x y z (Word.tri x x (Word.tri x y w)) (Word.tri z x (Word.tri x x w)) :=
  fun _ _ _ _ _ _ f1 _ _ _ _ _ _ _ _ _ _ _ _ _ => f1 w

/-- P1: `xxx.z ~ y.xxx`, before every word -/
theorem qF_xz (w : Word) : QTie x y z (Word.tri x x (Word.tri x z w)) (Word.tri y x (Word.tri x x w)) :=
  fun _ _ _ _ _ _ _ f2 _ _ _ _ _ _ _ _ _ _ _ _ => f2 w

/-- P1: `yyy.x ~ z.yyy`, before every word -/
theorem qF_yx (w : Word) : QTie x y z (Word.tri y y (Word.tri y x w)) (Word.tri z y (Word.tri y y w)) :=
  fun _ _ _ _ _ _ _ _ f3 _ _ _ _ _ _ _ _ _ _ _ => f3 w

/-- P1: `yyy.z ~ x.yyy`, before every word -/
theorem qF_yz (w : Word) : QTie x y z (Word.tri y y (Word.tri y z w)) (Word.tri x y (Word.tri y y w)) :=
  fun _ _ _ _ _ _ _ _ _ f4 _ _ _ _ _ _ _ _ _ _ => f4 w

/-- P1: `zzz.x ~ y.zzz`, before every word -/
theorem qF_zx (w : Word) : QTie x y z (Word.tri z z (Word.tri z x w)) (Word.tri y z (Word.tri z z w)) :=
  fun _ _ _ _ _ _ _ _ _ _ f5 _ _ _ _ _ _ _ _ _ => f5 w

/-- P1: `zzz.y ~ x.zzz`, before every word -/
theorem qF_zy (w : Word) : QTie x y z (Word.tri z z (Word.tri z y w)) (Word.tri x z (Word.tri z z w)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ f6 _ _ _ _ _ _ _ _ => f6 w

/-- P1: `xxx.y ~ z.xxx`, after every word -/
theorem qB_xy (w : Word) : QTie x y z (Word.tri (Word.tri w x x) x y) (Word.tri (Word.tri w z x) x x) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ b1 _ _ _ _ _ _ _ => b1 w

/-- P1: `xxx.z ~ y.xxx`, after every word -/
theorem qB_xz (w : Word) : QTie x y z (Word.tri (Word.tri w x x) x z) (Word.tri (Word.tri w y x) x x) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ b2 _ _ _ _ _ _ => b2 w

/-- P1: `yyy.x ~ z.yyy`, after every word -/
theorem qB_yx (w : Word) : QTie x y z (Word.tri (Word.tri w y y) y x) (Word.tri (Word.tri w z y) y y) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b3 _ _ _ _ _ => b3 w

/-- P1: `yyy.z ~ x.yyy`, after every word -/
theorem qB_yz (w : Word) : QTie x y z (Word.tri (Word.tri w y y) y z) (Word.tri (Word.tri w x y) y y) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b4 _ _ _ _ => b4 w

/-- P1: `zzz.x ~ y.zzz`, after every word -/
theorem qB_zx (w : Word) : QTie x y z (Word.tri (Word.tri w z z) z x) (Word.tri (Word.tri w y z) z z) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b5 _ _ _ => b5 w

/-- P1: `zzz.y ~ x.zzz`, after every word -/
theorem qB_zy (w : Word) : QTie x y z (Word.tri (Word.tri w z z) z y) (Word.tri (Word.tri w x z) z z) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b6 _ _ => b6 w

/-! ## P2: the read-back -/

/-- P2 at the front: `[a b u] ~ [a b v]` gives `u ~ v` -/
theorem qread {a b u v : Word} (h : QTie x y z (Word.tri a b u) (Word.tri a b v)) : QTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2 => k1 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2)

/-- P2 at the back: `[u a b] ~ [v a b]` gives `u ~ v` -/
theorem qdaer {a b u v : Word} (h : QTie x y z (Word.tri u a b) (Word.tri v a b)) : QTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2 => k2 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 k1 k2)

end

end Tristar3

#print axioms Tristar3.qrefl
#print axioms Tristar3.qmeet
#print axioms Tristar3.qcong
#print axioms Tristar3.qN12
#print axioms Tristar3.qN23
#print axioms Tristar3.qF_xy
#print axioms Tristar3.qF_xz
#print axioms Tristar3.qF_yx
#print axioms Tristar3.qF_yz
#print axioms Tristar3.qF_zx
#print axioms Tristar3.qF_zy
#print axioms Tristar3.qB_xy
#print axioms Tristar3.qB_xz
#print axioms Tristar3.qB_yx
#print axioms Tristar3.qB_yz
#print axioms Tristar3.qB_zx
#print axioms Tristar3.qB_zy
#print axioms Tristar3.qread
#print axioms Tristar3.qdaer
