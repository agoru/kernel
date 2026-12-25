module

public import Least3

/-!
# Bridge: the cube law with the pull-back along any pair of letters

**A bridge**: this file is not a kernel file, and the relation it defines is no relation of the kernel, which names
none. The tree's law (`pull`, `ternary/Prelude3`) writes the pull-back along a doubled letter in front and behind;
`Least` (`Least3`) is the least relation that holds that law's rules. The relation written here, `Q6CTie`, nests at
every word, holds the cube clauses behind every word too, and pulls back along any pair of letters at either end of the
act (the nine pairs in front and the nine behind, a rule with a premise); it derives the square. Every rule is a
theorem, every derivation positive, with no inductive type declared, no recursor named and no axiom.

* `Q6CTie x y z`: the least relation on words that is reflexive, Euclidean, a congruence of the act, holds both
  nestings at every word, the six cube clauses in front of every word and behind every word, the pull-back along a
  pair of letters at either end of the act (`c6cF_*`, `c6cB_*`, nine pairs each).
* `c6SF_*`, `c6SB_*`: the square derived in it, in front of every word and behind every word, each from nine cube steps
  that keep the word and two pull-backs along one pair `aa`, `a` the third letter. (These are the chains of the tree's
  law, whose demand at the contexts is the pull-back along a doubled letter alone.)
* `c6_of_q6`: **`Least` is inside this one, at every frame**: each rule of the law is a rule of `Q6CTie`
  (the nesting at a letter an instance of the nesting at a word, the pull-back along a doubled letter one of the nine
  pairs), so a relation that holds `Q6CTie`'s rules holds the law's. It reads `Least` at the
  rules of a relation of its own: elimination, a statement of the model. (A theorem of the kernel needs no such step:
  it holds at every relation that holds the rules it names, `Q6CTie` among them.)

The converse, at the frame of the letters, is a statement of the model too: `p2_square` (`Q6Free`) reads it through the monoid of the
cube clauses and the square, which is cancellative (`Q6Model`, `Q6Free`).
-/

@[expose] public section

namespace Tristar3.Bridge
open Tristar3

/-! ## The tie -/

/-- the positive tie with the six cube clauses, in front of every word and behind every word (P1), the pull-back
along a pair of letters at either end of the act -/
def Q6CTie (x y z : Word) (u v : Word) : Prop :=
  ∀ (R : Word → Word → Prop), (∀ (w : Word), R w w) →
    (∀ {s a c : Word}, R s a → R s c → R a c) →
    (∀ {u u' c c' v v' : Word}, R u u' → R c c' → R v v' → R (Word.tri u c v) (Word.tri u' c' v')) →
    (∀ (a b c d e : Word), R (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e)) →
    (∀ (a b c d e : Word), R (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e))) →
    (∀ (w : Word), R (Word.tri y x (Word.tri x x w)) (Word.tri x x (Word.tri x z w))) →
    (∀ (w : Word), R (Word.tri z x (Word.tri x x w)) (Word.tri x x (Word.tri x y w))) →
    (∀ (w : Word), R (Word.tri x y (Word.tri y y w)) (Word.tri y y (Word.tri y z w))) →
    (∀ (w : Word), R (Word.tri z y (Word.tri y y w)) (Word.tri y y (Word.tri y x w))) →
    (∀ (w : Word), R (Word.tri x z (Word.tri z z w)) (Word.tri z z (Word.tri z y w))) →
    (∀ (w : Word), R (Word.tri y z (Word.tri z z w)) (Word.tri z z (Word.tri z x w))) →
    (∀ (w : Word), R (Word.tri (Word.tri w y x) x x) (Word.tri (Word.tri w x x) x z)) →
    (∀ (w : Word), R (Word.tri (Word.tri w z x) x x) (Word.tri (Word.tri w x x) x y)) →
    (∀ (w : Word), R (Word.tri (Word.tri w x y) y y) (Word.tri (Word.tri w y y) y z)) →
    (∀ (w : Word), R (Word.tri (Word.tri w z y) y y) (Word.tri (Word.tri w y y) y x)) →
    (∀ (w : Word), R (Word.tri (Word.tri w x z) z z) (Word.tri (Word.tri w z z) z y)) →
    (∀ (w : Word), R (Word.tri (Word.tri w y z) z z) (Word.tri (Word.tri w z z) z x)) →
    (∀ {u v : Word}, R (Word.tri x x u) (Word.tri x x v) → R u v) →
    (∀ {u v : Word}, R (Word.tri x y u) (Word.tri x y v) → R u v) →
    (∀ {u v : Word}, R (Word.tri x z u) (Word.tri x z v) → R u v) →
    (∀ {u v : Word}, R (Word.tri y x u) (Word.tri y x v) → R u v) →
    (∀ {u v : Word}, R (Word.tri y y u) (Word.tri y y v) → R u v) →
    (∀ {u v : Word}, R (Word.tri y z u) (Word.tri y z v) → R u v) →
    (∀ {u v : Word}, R (Word.tri z x u) (Word.tri z x v) → R u v) →
    (∀ {u v : Word}, R (Word.tri z y u) (Word.tri z y v) → R u v) →
    (∀ {u v : Word}, R (Word.tri z z u) (Word.tri z z v) → R u v) →
    (∀ {u v : Word}, R (Word.tri u x x) (Word.tri v x x) → R u v) →
    (∀ {u v : Word}, R (Word.tri u x y) (Word.tri v x y) → R u v) →
    (∀ {u v : Word}, R (Word.tri u x z) (Word.tri v x z) → R u v) →
    (∀ {u v : Word}, R (Word.tri u y x) (Word.tri v y x) → R u v) →
    (∀ {u v : Word}, R (Word.tri u y y) (Word.tri v y y) → R u v) →
    (∀ {u v : Word}, R (Word.tri u y z) (Word.tri v y z) → R u v) →
    (∀ {u v : Word}, R (Word.tri u z x) (Word.tri v z x) → R u v) →
    (∀ {u v : Word}, R (Word.tri u z y) (Word.tri v z y) → R u v) →
    (∀ {u v : Word}, R (Word.tri u z z) (Word.tri v z z) → R u v) →
    R u v

section
variable {x y z : Word}

theorem c6refl (w : Word) : Q6CTie x y z w w := fun _ r _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => r w

theorem c6meet {s a c : Word} (h : Q6CTie x y z s a) (k : Q6CTie x y z s c) : Q6CTie x y z a c :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => m (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9) (k R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

theorem c6cong {u u' c c' v v' : Word} (hu : Q6CTie x y z u u') (hc : Q6CTie x y z c c')
    (hv : Q6CTie x y z v v') : Q6CTie x y z (Word.tri u c v) (Word.tri u' c' v') :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => g (hu R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9) (hc R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9) (hv R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

theorem c6N12 (a b c d e : Word) :
    Q6CTie x y z (Word.tri (Word.tri a b c) d e) (Word.tri a (Word.tri b c d) e) :=
  fun _ _ _ _ n1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => n1 a b c d e

theorem c6N23 (a b c d e : Word) :
    Q6CTie x y z (Word.tri a (Word.tri b c d) e) (Word.tri a b (Word.tri c d e)) :=
  fun _ _ _ _ _ n2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => n2 a b c d e

end

/-! ## P1: the six cube clauses, in front and behind -/

section
variable {x y z : Word}

/-- the atom `yxxx` tied to its image `xxxz` under the duality of the frame in which `x` is self-dual, in front of every word -/
theorem c6F_yxxx (w : Word) :
    Q6CTie x y z (Word.tri y x (Word.tri x x w)) (Word.tri x x (Word.tri x z w)) :=
  fun _ _ _ _ _ _ f1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f1 w

/-- `yxxx ~ xxxz` behind every word -/
theorem c6B_yxxx (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w y x) x x) (Word.tri (Word.tri w x x) x z) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ b1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b1 w

/-- the atom `zxxx` tied to its image `xxxy` under the duality of the frame in which `x` is self-dual, in front of every word -/
theorem c6F_zxxx (w : Word) :
    Q6CTie x y z (Word.tri z x (Word.tri x x w)) (Word.tri x x (Word.tri x y w)) :=
  fun _ _ _ _ _ _ _ f2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f2 w

/-- `zxxx ~ xxxy` behind every word -/
theorem c6B_zxxx (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w z x) x x) (Word.tri (Word.tri w x x) x y) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ b2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b2 w

/-- the atom `xyyy` tied to its image `yyyz` under the duality of the frame in which `y` is self-dual, in front of every word -/
theorem c6F_xyyy (w : Word) :
    Q6CTie x y z (Word.tri x y (Word.tri y y w)) (Word.tri y y (Word.tri y z w)) :=
  fun _ _ _ _ _ _ _ _ f3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f3 w

/-- `xyyy ~ yyyz` behind every word -/
theorem c6B_xyyy (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w x y) y y) (Word.tri (Word.tri w y y) y z) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b3 w

/-- the atom `zyyy` tied to its image `yyyx` under the duality of the frame in which `y` is self-dual, in front of every word -/
theorem c6F_zyyy (w : Word) :
    Q6CTie x y z (Word.tri z y (Word.tri y y w)) (Word.tri y y (Word.tri y x w)) :=
  fun _ _ _ _ _ _ _ _ _ f4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f4 w

/-- `zyyy ~ yyyx` behind every word -/
theorem c6B_zyyy (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w z y) y y) (Word.tri (Word.tri w y y) y x) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b4 w

/-- the atom `xzzz` tied to its image `zzzy` under the duality of the frame in which `z` is self-dual, in front of every word -/
theorem c6F_xzzz (w : Word) :
    Q6CTie x y z (Word.tri x z (Word.tri z z w)) (Word.tri z z (Word.tri z y w)) :=
  fun _ _ _ _ _ _ _ _ _ _ f5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f5 w

/-- `xzzz ~ zzzy` behind every word -/
theorem c6B_xzzz (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w x z) z z) (Word.tri (Word.tri w z z) z y) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b5 w

/-- the atom `yzzz` tied to its image `zzzx` under the duality of the frame in which `z` is self-dual, in front of every word -/
theorem c6F_yzzz (w : Word) :
    Q6CTie x y z (Word.tri y z (Word.tri z z w)) (Word.tri z z (Word.tri z x w)) :=
  fun _ _ _ _ _ _ _ _ _ _ _ f6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => f6 w

/-- `yzzz ~ zzzx` behind every word -/
theorem c6B_yzzz (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w y z) z z) (Word.tri (Word.tri w z z) z x) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b6 w

end

/-! ## The pull-back along a pair of letters at one end of the act -/

section
variable {x y z : Word}

/-- from `[x x u] ~ [x x v]`, `u ~ v`: the pair `xx` cancelled in front -/
theorem c6cF_xx {u v : Word} (h : Q6CTie x y z (Word.tri x x u) (Word.tri x x v)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => e1 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[u x x] ~ [v x x]`, `u ~ v`: the pair `xx` cancelled behind -/
theorem c6cB_xx {u v : Word} (h : Q6CTie x y z (Word.tri u x x) (Word.tri v x x)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h1 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[x y u] ~ [x y v]`, `u ~ v`: the pair `xy` cancelled in front -/
theorem c6cF_xy {u v : Word} (h : Q6CTie x y z (Word.tri x y u) (Word.tri x y v)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => e2 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[u x y] ~ [v x y]`, `u ~ v`: the pair `xy` cancelled behind -/
theorem c6cB_xy {u v : Word} (h : Q6CTie x y z (Word.tri u x y) (Word.tri v x y)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h2 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[x z u] ~ [x z v]`, `u ~ v`: the pair `xz` cancelled in front -/
theorem c6cF_xz {u v : Word} (h : Q6CTie x y z (Word.tri x z u) (Word.tri x z v)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => e3 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[u x z] ~ [v x z]`, `u ~ v`: the pair `xz` cancelled behind -/
theorem c6cB_xz {u v : Word} (h : Q6CTie x y z (Word.tri u x z) (Word.tri v x z)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h3 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[y x u] ~ [y x v]`, `u ~ v`: the pair `yx` cancelled in front -/
theorem c6cF_yx {u v : Word} (h : Q6CTie x y z (Word.tri y x u) (Word.tri y x v)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => e4 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[u y x] ~ [v y x]`, `u ~ v`: the pair `yx` cancelled behind -/
theorem c6cB_yx {u v : Word} (h : Q6CTie x y z (Word.tri u y x) (Word.tri v y x)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h4 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[y y u] ~ [y y v]`, `u ~ v`: the pair `yy` cancelled in front -/
theorem c6cF_yy {u v : Word} (h : Q6CTie x y z (Word.tri y y u) (Word.tri y y v)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => e5 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[u y y] ~ [v y y]`, `u ~ v`: the pair `yy` cancelled behind -/
theorem c6cB_yy {u v : Word} (h : Q6CTie x y z (Word.tri u y y) (Word.tri v y y)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h5 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[y z u] ~ [y z v]`, `u ~ v`: the pair `yz` cancelled in front -/
theorem c6cF_yz {u v : Word} (h : Q6CTie x y z (Word.tri y z u) (Word.tri y z v)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => e6 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[u y z] ~ [v y z]`, `u ~ v`: the pair `yz` cancelled behind -/
theorem c6cB_yz {u v : Word} (h : Q6CTie x y z (Word.tri u y z) (Word.tri v y z)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h6 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[z x u] ~ [z x v]`, `u ~ v`: the pair `zx` cancelled in front -/
theorem c6cF_zx {u v : Word} (h : Q6CTie x y z (Word.tri z x u) (Word.tri z x v)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => e7 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[u z x] ~ [v z x]`, `u ~ v`: the pair `zx` cancelled behind -/
theorem c6cB_zx {u v : Word} (h : Q6CTie x y z (Word.tri u z x) (Word.tri v z x)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h7 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[z y u] ~ [z y v]`, `u ~ v`: the pair `zy` cancelled in front -/
theorem c6cF_zy {u v : Word} (h : Q6CTie x y z (Word.tri z y u) (Word.tri z y v)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => e8 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[u z y] ~ [v z y]`, `u ~ v`: the pair `zy` cancelled behind -/
theorem c6cB_zy {u v : Word} (h : Q6CTie x y z (Word.tri u z y) (Word.tri v z y)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h8 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[z z u] ~ [z z v]`, `u ~ v`: the pair `zz` cancelled in front -/
theorem c6cF_zz {u v : Word} (h : Q6CTie x y z (Word.tri z z u) (Word.tri z z v)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => e9 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

/-- from `[u z z] ~ [v z z]`, `u ~ v`: the pair `zz` cancelled behind -/
theorem c6cB_zz {u v : Word} (h : Q6CTie x y z (Word.tri u z z) (Word.tri v z z)) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9 => h9 (h R r m g n1 n2 f1 f2 f3 f4 f5 f6 b1 b2 b3 b4 b5 b6 e1 e2 e3 e4 e5 e6 e7 e8 e9 h1 h2 h3 h4 h5 h6 h7 h8 h9)

end

section
variable {x y z : Word}

theorem c6back {a b : Word} (h : Q6CTie x y z a b) : Q6CTie x y z b a := c6meet h (c6refl a)

theorem c6trans {a b c : Word} (h : Q6CTie x y z a b) (k : Q6CTie x y z b c) : Q6CTie x y z a c :=
  c6meet (c6back h) k

/-- the lift: `[[a b c] d e] ~ [a b [c d e]]` -/
theorem c6lift (a b c d e : Word) :
    Q6CTie x y z (Word.tri (Word.tri a b c) d e) (Word.tri a b (Word.tri c d e)) :=
  c6trans (c6N12 a b c d e) (c6N23 a b c d e)

/-- congruence in the last place, with the first two kept -/
theorem c6push {a b u v : Word} (h : Q6CTie x y z u v) : Q6CTie x y z (Word.tri a b u) (Word.tri a b v) :=
  c6cong (c6refl a) (c6refl b) h

end

/-! ## P1 read the other way -/

section
variable {x y z : Word}

theorem c6F_xxxz (w : Word) :
    Q6CTie x y z (Word.tri x x (Word.tri x z w)) (Word.tri y x (Word.tri x x w)) :=
  c6back (c6F_yxxx w)

theorem c6B_xxxz (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w x x) x z) (Word.tri (Word.tri w y x) x x) :=
  c6back (c6B_yxxx w)

theorem c6F_xxxy (w : Word) :
    Q6CTie x y z (Word.tri x x (Word.tri x y w)) (Word.tri z x (Word.tri x x w)) :=
  c6back (c6F_zxxx w)

theorem c6B_xxxy (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w x x) x y) (Word.tri (Word.tri w z x) x x) :=
  c6back (c6B_zxxx w)

theorem c6F_yyyz (w : Word) :
    Q6CTie x y z (Word.tri y y (Word.tri y z w)) (Word.tri x y (Word.tri y y w)) :=
  c6back (c6F_xyyy w)

theorem c6B_yyyz (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w y y) y z) (Word.tri (Word.tri w x y) y y) :=
  c6back (c6B_xyyy w)

theorem c6F_yyyx (w : Word) :
    Q6CTie x y z (Word.tri y y (Word.tri y x w)) (Word.tri z y (Word.tri y y w)) :=
  c6back (c6F_zyyy w)

theorem c6B_yyyx (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w y y) y x) (Word.tri (Word.tri w z y) y y) :=
  c6back (c6B_zyyy w)

theorem c6F_zzzy (w : Word) :
    Q6CTie x y z (Word.tri z z (Word.tri z y w)) (Word.tri x z (Word.tri z z w)) :=
  c6back (c6F_xzzz w)

theorem c6B_zzzy (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w z z) z y) (Word.tri (Word.tri w x z) z z) :=
  c6back (c6B_xzzz w)

theorem c6F_zzzx (w : Word) :
    Q6CTie x y z (Word.tri z z (Word.tri z x w)) (Word.tri y z (Word.tri z z w)) :=
  c6back (c6F_yzzz w)

theorem c6B_zzzx (w : Word) :
    Q6CTie x y z (Word.tri (Word.tri w z z) z x) (Word.tri (Word.tri w y z) z z) :=
  c6back (c6B_yzzz w)

end

/-! ## The square, derived: nine cube steps and one pair cancelled twice -/

section
variable {x y z : Word}

/-- the square in front of every word: `yyyyyy ~ zzzzzz`, by `x.xxx.yyyyyy ~ x.xxx.zzzzzz` (9 cube steps, the word kept) and the pair `xx` cancelled twice -/
theorem c6SF_y_z (W : Word) :
    Q6CTie x y z (Word.tri y y (Word.tri y y (Word.tri y y W)))
      (Word.tri z z (Word.tri z z (Word.tri z z W))) :=
  c6cF_xx (c6cF_xx
    (c6trans (c6back (c6lift x x x x (Word.tri y y (Word.tri y y (Word.tri y y W)))))
        (c6trans (c6back (c6lift (Word.tri x x x) x y y (Word.tri y y (Word.tri y y W))))
        (c6trans (c6cong (c6B_xxxy x) (c6refl _) (c6refl _))
        (c6trans (c6lift (Word.tri x z x) x x y (Word.tri y y (Word.tri y y W)))
        (c6trans (c6lift x z x x (Word.tri x y (Word.tri y y (Word.tri y y W))))
        (c6trans (c6push (c6F_xxxy _))
        (c6trans (c6back (c6push (c6lift z x x x (Word.tri y y (Word.tri y y W)))))
        (c6trans (c6back (c6push (c6lift (Word.tri z x x) x y y (Word.tri y y W))))
        (c6trans (c6push (c6cong (c6B_xxxy z) (c6refl _) (c6refl _)))
        (c6trans (c6push (c6lift (Word.tri z z x) x x y (Word.tri y y W)))
        (c6trans (c6push (c6lift z z x x (Word.tri x y (Word.tri y y W))))
        (c6trans (c6push (c6push (c6push (c6F_xyyy _))))
        (c6trans (c6back (c6push (c6push (c6lift x x y y (Word.tri y z W)))))
        (c6trans (c6back (c6push (c6push (c6lift (Word.tri x x y) y y z W))))
        (c6trans (c6push (c6push (c6cong (c6B_xyyy x) (c6refl _) (c6refl _))))
        (c6trans (c6push (c6push (c6lift (Word.tri x y y) y z z W)))
        (c6trans (c6push (c6push (c6lift x y y y (Word.tri z z W))))
        (c6trans (c6push (c6push (c6F_xyyy _)))
        (c6trans (c6back (c6lift x z z z (Word.tri y y (Word.tri y z (Word.tri z z W)))))
        (c6trans (c6back (c6lift (Word.tri x z z) z y y (Word.tri y z (Word.tri z z W))))
        (c6trans (c6cong (c6B_zzzy x) (c6refl _) (c6refl _))
        (c6trans (c6lift (Word.tri x x z) z z y (Word.tri y z (Word.tri z z W)))
        (c6trans (c6lift x x z z (Word.tri z y (Word.tri y z (Word.tri z z W))))
        (c6trans (c6push (c6F_zzzy _))
        (c6trans (c6back (c6push (c6lift x z z z (Word.tri y z (Word.tri z z W)))))
        (c6trans (c6back (c6push (c6lift (Word.tri x z z) z y z (Word.tri z z W))))
        (c6trans (c6push (c6cong (c6B_zzzy x) (c6refl _) (c6refl _)))
        (c6trans (c6push (c6lift (Word.tri x x z) z z z (Word.tri z z W)))
        (c6push (c6lift x x z z (Word.tri z z (Word.tri z z W)))))))))))))))))))))))))))))))))

theorem c6SF_z_y (W : Word) :
    Q6CTie x y z (Word.tri z z (Word.tri z z (Word.tri z z W)))
      (Word.tri y y (Word.tri y y (Word.tri y y W))) :=
  c6back (c6SF_y_z W)

/-- the square behind every word: `yyyyyy ~ zzzzzz`, by `yyyyyy.xxx.x ~ zzzzzz.xxx.x` (9 cube steps, the word kept) and the pair `xx` cancelled twice -/
theorem c6SB_y_z (W : Word) :
    Q6CTie x y z (Word.tri (Word.tri (Word.tri W y y) y y) y y)
      (Word.tri (Word.tri (Word.tri W z z) z z) z z) :=
  c6cB_xx (c6cB_xx
    (c6trans (c6lift (Word.tri (Word.tri (Word.tri W y y) y y) y y) x x x x)
        (c6trans (c6lift (Word.tri (Word.tri W y y) y y) y y x (Word.tri x x x))
        (c6trans (c6lift (Word.tri W y y) y y y (Word.tri y x (Word.tri x x x)))
        (c6trans (c6lift W y y y (Word.tri y y (Word.tri y x (Word.tri x x x))))
        (c6trans (c6push (c6push (c6push (c6F_yxxx _))))
        (c6trans (c6back (c6push (c6push (c6lift y y x x (Word.tri x z x)))))
        (c6trans (c6back (c6push (c6push (c6lift (Word.tri y y x) x x z x))))
        (c6trans (c6push (c6push (c6cong (c6B_yxxx y) (c6refl _) (c6refl _))))
        (c6trans (c6push (c6push (c6lift (Word.tri y x x) x z z x)))
        (c6trans (c6push (c6push (c6lift y x x x (Word.tri z z x))))
        (c6trans (c6push (c6push (c6F_yxxx _)))
        (c6trans (c6back (c6lift W y y y (Word.tri x x (Word.tri x z (Word.tri z z x)))))
        (c6trans (c6back (c6lift (Word.tri W y y) y x x (Word.tri x z (Word.tri z z x))))
        (c6trans (c6cong (c6B_yyyx W) (c6refl _) (c6refl _))
        (c6trans (c6lift (Word.tri W z y) y y x (Word.tri x z (Word.tri z z x)))
        (c6trans (c6lift W z y y (Word.tri y x (Word.tri x z (Word.tri z z x))))
        (c6trans (c6push (c6F_yyyx _))
        (c6trans (c6back (c6push (c6lift z y y y (Word.tri x z (Word.tri z z x)))))
        (c6trans (c6back (c6push (c6lift (Word.tri z y y) y x z (Word.tri z z x))))
        (c6trans (c6push (c6cong (c6B_yyyx z) (c6refl _) (c6refl _)))
        (c6trans (c6push (c6lift (Word.tri z z y) y y z (Word.tri z z x)))
        (c6trans (c6push (c6lift z z y y (Word.tri y z (Word.tri z z x))))
        (c6trans (c6push (c6push (c6push (c6F_yzzz _))))
        (c6trans (c6back (c6push (c6push (c6lift y y z z (Word.tri z x x)))))
        (c6trans (c6back (c6push (c6push (c6lift (Word.tri y y z) z z x x))))
        (c6trans (c6push (c6push (c6cong (c6B_yzzz y) (c6refl _) (c6refl _))))
        (c6trans (c6push (c6push (c6lift (Word.tri y z z) z x x x)))
        (c6trans (c6push (c6push (c6lift y z z z (Word.tri x x x))))
        (c6trans (c6push (c6push (c6F_yzzz _)))
        (c6trans (c6back (c6lift W z z z (Word.tri z z (Word.tri z x (Word.tri x x x)))))
        (c6trans (c6back (c6lift (Word.tri W z z) z z z (Word.tri z x (Word.tri x x x))))
        (c6trans (c6back (c6lift (Word.tri (Word.tri W z z) z z) z z x (Word.tri x x x)))
        (c6back (c6lift (Word.tri (Word.tri (Word.tri W z z) z z) z z) x x x x)))))))))))))))))))))))))))))))))))

theorem c6SB_z_y (W : Word) :
    Q6CTie x y z (Word.tri (Word.tri (Word.tri W z z) z z) z z)
      (Word.tri (Word.tri (Word.tri W y y) y y) y y) :=
  c6back (c6SB_y_z W)

/-- the square in front of every word: `xxxxxx ~ zzzzzz`, by `y.yyy.xxxxxx ~ y.yyy.zzzzzz` (9 cube steps, the word kept) and the pair `yy` cancelled twice -/
theorem c6SF_x_z (W : Word) :
    Q6CTie x y z (Word.tri x x (Word.tri x x (Word.tri x x W)))
      (Word.tri z z (Word.tri z z (Word.tri z z W))) :=
  c6cF_yy (c6cF_yy
    (c6trans (c6back (c6push (c6lift y y x x (Word.tri x x (Word.tri x x W)))))
        (c6trans (c6back (c6push (c6lift (Word.tri y y x) x x x (Word.tri x x W))))
        (c6trans (c6push (c6cong (c6B_yxxx y) (c6refl _) (c6refl _)))
        (c6trans (c6push (c6lift (Word.tri y x x) x z x (Word.tri x x W)))
        (c6trans (c6push (c6lift y x x x (Word.tri z x (Word.tri x x W))))
        (c6trans (c6push (c6F_yxxx _))
        (c6trans (c6back (c6lift y y x x (Word.tri x z (Word.tri z x (Word.tri x x W)))))
        (c6trans (c6back (c6lift (Word.tri y y x) x x z (Word.tri z x (Word.tri x x W))))
        (c6trans (c6cong (c6B_yxxx y) (c6refl _) (c6refl _))
        (c6trans (c6lift (Word.tri y x x) x z z (Word.tri z x (Word.tri x x W)))
        (c6trans (c6lift y x x x (Word.tri z z (Word.tri z x (Word.tri x x W))))
        (c6trans (c6push (c6push (c6F_zzzx _)))
        (c6trans (c6back (c6push (c6push (c6lift y z z z (Word.tri x x W)))))
        (c6trans (c6back (c6push (c6push (c6lift (Word.tri y z z) z x x W))))
        (c6trans (c6push (c6push (c6cong (c6B_zzzx y) (c6refl _) (c6refl _))))
        (c6trans (c6push (c6push (c6lift (Word.tri y y z) z z x W)))
        (c6trans (c6push (c6push (c6lift y y z z (Word.tri z x W))))
        (c6trans (c6push (c6push (c6push (c6F_zzzx _))))
        (c6trans (c6back (c6push (c6lift x x y y (Word.tri y z (Word.tri z z W)))))
        (c6trans (c6back (c6push (c6lift (Word.tri x x y) y y z (Word.tri z z W))))
        (c6trans (c6push (c6cong (c6B_xyyy x) (c6refl _) (c6refl _)))
        (c6trans (c6push (c6lift (Word.tri x y y) y z z (Word.tri z z W)))
        (c6trans (c6push (c6lift x y y y (Word.tri z z (Word.tri z z W))))
        (c6trans (c6push (c6F_xyyy _))
        (c6trans (c6back (c6lift y x y y (Word.tri y z (Word.tri z z (Word.tri z z W)))))
        (c6trans (c6back (c6lift (Word.tri y x y) y y z (Word.tri z z (Word.tri z z W))))
        (c6trans (c6cong (c6B_xyyy y) (c6refl _) (c6refl _))
        (c6trans (c6lift (Word.tri y y y) y z z (Word.tri z z (Word.tri z z W)))
        (c6lift y y y y (Word.tri z z (Word.tri z z (Word.tri z z W)))))))))))))))))))))))))))))))))

theorem c6SF_z_x (W : Word) :
    Q6CTie x y z (Word.tri z z (Word.tri z z (Word.tri z z W)))
      (Word.tri x x (Word.tri x x (Word.tri x x W))) :=
  c6back (c6SF_x_z W)

/-- the square behind every word: `xxxxxx ~ zzzzzz`, by `xxxxxx.yyy.y ~ zzzzzz.yyy.y` (9 cube steps, the word kept) and the pair `yy` cancelled twice -/
theorem c6SB_x_z (W : Word) :
    Q6CTie x y z (Word.tri (Word.tri (Word.tri W x x) x x) x x)
      (Word.tri (Word.tri (Word.tri W z z) z z) z z) :=
  c6cB_yy (c6cB_yy
    (c6trans (c6lift (Word.tri (Word.tri (Word.tri W x x) x x) x x) y y y y)
        (c6trans (c6lift (Word.tri (Word.tri W x x) x x) x x y (Word.tri y y y))
        (c6trans (c6lift (Word.tri W x x) x x x (Word.tri x y (Word.tri y y y)))
        (c6trans (c6lift W x x x (Word.tri x x (Word.tri x y (Word.tri y y y))))
        (c6trans (c6push (c6push (c6F_xxxy _)))
        (c6trans (c6back (c6push (c6push (c6lift z x x x (Word.tri y y y)))))
        (c6trans (c6back (c6push (c6push (c6lift (Word.tri z x x) x y y y))))
        (c6trans (c6push (c6push (c6cong (c6B_xxxy z) (c6refl _) (c6refl _))))
        (c6trans (c6push (c6push (c6lift (Word.tri z z x) x x y y)))
        (c6trans (c6push (c6push (c6lift z z x x (Word.tri x y y))))
        (c6trans (c6push (c6push (c6push (c6F_xxxy _))))
        (c6trans (c6back (c6push (c6lift x x z z (Word.tri z x (Word.tri x x y)))))
        (c6trans (c6back (c6push (c6lift (Word.tri x x z) z z x (Word.tri x x y))))
        (c6trans (c6push (c6cong (c6B_xzzz x) (c6refl _) (c6refl _)))
        (c6trans (c6push (c6lift (Word.tri x z z) z y x (Word.tri x x y)))
        (c6trans (c6push (c6lift x z z z (Word.tri y x (Word.tri x x y))))
        (c6trans (c6push (c6F_xzzz _))
        (c6trans (c6back (c6lift W x z z (Word.tri z y (Word.tri y x (Word.tri x x y)))))
        (c6trans (c6back (c6lift (Word.tri W x z) z z y (Word.tri y x (Word.tri x x y))))
        (c6trans (c6cong (c6B_xzzz W) (c6refl _) (c6refl _))
        (c6trans (c6lift (Word.tri W z z) z y y (Word.tri y x (Word.tri x x y)))
        (c6trans (c6lift W z z z (Word.tri y y (Word.tri y x (Word.tri x x y))))
        (c6trans (c6push (c6push (c6F_yyyx _)))
        (c6trans (c6back (c6push (c6push (c6lift z y y y (Word.tri x x y)))))
        (c6trans (c6back (c6push (c6push (c6lift (Word.tri z y y) y x x y))))
        (c6trans (c6push (c6push (c6cong (c6B_yyyx z) (c6refl _) (c6refl _))))
        (c6trans (c6push (c6push (c6lift (Word.tri z z y) y y x y)))
        (c6trans (c6push (c6push (c6lift z z y y (Word.tri y x y))))
        (c6trans (c6push (c6push (c6push (c6F_yyyx _))))
        (c6trans (c6back (c6lift W z z z (Word.tri z z (Word.tri z y (Word.tri y y y)))))
        (c6trans (c6back (c6lift (Word.tri W z z) z z z (Word.tri z y (Word.tri y y y))))
        (c6trans (c6back (c6lift (Word.tri (Word.tri W z z) z z) z z y (Word.tri y y y)))
        (c6back (c6lift (Word.tri (Word.tri (Word.tri W z z) z z) z z) y y y y)))))))))))))))))))))))))))))))))))

theorem c6SB_z_x (W : Word) :
    Q6CTie x y z (Word.tri (Word.tri (Word.tri W z z) z z) z z)
      (Word.tri (Word.tri (Word.tri W x x) x x) x x) :=
  c6back (c6SB_x_z W)

/-- the square in front of every word: `xxxxxx ~ yyyyyy`, by `z.zzz.xxxxxx ~ z.zzz.yyyyyy` (9 cube steps, the word kept) and the pair `zz` cancelled twice -/
theorem c6SF_x_y (W : Word) :
    Q6CTie x y z (Word.tri x x (Word.tri x x (Word.tri x x W)))
      (Word.tri y y (Word.tri y y (Word.tri y y W))) :=
  c6cF_zz (c6cF_zz
    (c6trans (c6back (c6push (c6lift z z x x (Word.tri x x (Word.tri x x W)))))
        (c6trans (c6back (c6push (c6lift (Word.tri z z x) x x x (Word.tri x x W))))
        (c6trans (c6push (c6cong (c6B_zxxx z) (c6refl _) (c6refl _)))
        (c6trans (c6push (c6lift (Word.tri z x x) x y x (Word.tri x x W)))
        (c6trans (c6push (c6lift z x x x (Word.tri y x (Word.tri x x W))))
        (c6trans (c6push (c6F_zxxx _))
        (c6trans (c6back (c6lift z z x x (Word.tri x y (Word.tri y x (Word.tri x x W)))))
        (c6trans (c6back (c6lift (Word.tri z z x) x x y (Word.tri y x (Word.tri x x W))))
        (c6trans (c6cong (c6B_zxxx z) (c6refl _) (c6refl _))
        (c6trans (c6lift (Word.tri z x x) x y y (Word.tri y x (Word.tri x x W)))
        (c6trans (c6lift z x x x (Word.tri y y (Word.tri y x (Word.tri x x W))))
        (c6trans (c6push (c6push (c6F_yyyx _)))
        (c6trans (c6back (c6push (c6push (c6lift z y y y (Word.tri x x W)))))
        (c6trans (c6back (c6push (c6push (c6lift (Word.tri z y y) y x x W))))
        (c6trans (c6push (c6push (c6cong (c6B_yyyx z) (c6refl _) (c6refl _))))
        (c6trans (c6push (c6push (c6lift (Word.tri z z y) y y x W)))
        (c6trans (c6push (c6push (c6lift z z y y (Word.tri y x W))))
        (c6trans (c6push (c6push (c6push (c6F_yyyx _))))
        (c6trans (c6back (c6push (c6lift x x z z (Word.tri z y (Word.tri y y W)))))
        (c6trans (c6back (c6push (c6lift (Word.tri x x z) z z y (Word.tri y y W))))
        (c6trans (c6push (c6cong (c6B_xzzz x) (c6refl _) (c6refl _)))
        (c6trans (c6push (c6lift (Word.tri x z z) z y y (Word.tri y y W)))
        (c6trans (c6push (c6lift x z z z (Word.tri y y (Word.tri y y W))))
        (c6trans (c6push (c6F_xzzz _))
        (c6trans (c6back (c6lift z x z z (Word.tri z y (Word.tri y y (Word.tri y y W)))))
        (c6trans (c6back (c6lift (Word.tri z x z) z z y (Word.tri y y (Word.tri y y W))))
        (c6trans (c6cong (c6B_xzzz z) (c6refl _) (c6refl _))
        (c6trans (c6lift (Word.tri z z z) z y y (Word.tri y y (Word.tri y y W)))
        (c6lift z z z z (Word.tri y y (Word.tri y y (Word.tri y y W)))))))))))))))))))))))))))))))))

theorem c6SF_y_x (W : Word) :
    Q6CTie x y z (Word.tri y y (Word.tri y y (Word.tri y y W)))
      (Word.tri x x (Word.tri x x (Word.tri x x W))) :=
  c6back (c6SF_x_y W)

/-- the square behind every word: `xxxxxx ~ yyyyyy`, by `xxxxxx.zzz.z ~ yyyyyy.zzz.z` (9 cube steps, the word kept) and the pair `zz` cancelled twice -/
theorem c6SB_x_y (W : Word) :
    Q6CTie x y z (Word.tri (Word.tri (Word.tri W x x) x x) x x)
      (Word.tri (Word.tri (Word.tri W y y) y y) y y) :=
  c6cB_zz (c6cB_zz
    (c6trans (c6lift (Word.tri (Word.tri (Word.tri W x x) x x) x x) z z z z)
        (c6trans (c6lift (Word.tri (Word.tri W x x) x x) x x z (Word.tri z z z))
        (c6trans (c6lift (Word.tri W x x) x x x (Word.tri x z (Word.tri z z z)))
        (c6trans (c6lift W x x x (Word.tri x x (Word.tri x z (Word.tri z z z))))
        (c6trans (c6push (c6push (c6F_xxxz _)))
        (c6trans (c6back (c6push (c6push (c6lift y x x x (Word.tri z z z)))))
        (c6trans (c6back (c6push (c6push (c6lift (Word.tri y x x) x z z z))))
        (c6trans (c6push (c6push (c6cong (c6B_xxxz y) (c6refl _) (c6refl _))))
        (c6trans (c6push (c6push (c6lift (Word.tri y y x) x x z z)))
        (c6trans (c6push (c6push (c6lift y y x x (Word.tri x z z))))
        (c6trans (c6push (c6push (c6push (c6F_xxxz _))))
        (c6trans (c6back (c6push (c6lift x x y y (Word.tri y x (Word.tri x x z)))))
        (c6trans (c6back (c6push (c6lift (Word.tri x x y) y y x (Word.tri x x z))))
        (c6trans (c6push (c6cong (c6B_xyyy x) (c6refl _) (c6refl _)))
        (c6trans (c6push (c6lift (Word.tri x y y) y z x (Word.tri x x z)))
        (c6trans (c6push (c6lift x y y y (Word.tri z x (Word.tri x x z))))
        (c6trans (c6push (c6F_xyyy _))
        (c6trans (c6back (c6lift W x y y (Word.tri y z (Word.tri z x (Word.tri x x z)))))
        (c6trans (c6back (c6lift (Word.tri W x y) y y z (Word.tri z x (Word.tri x x z))))
        (c6trans (c6cong (c6B_xyyy W) (c6refl _) (c6refl _))
        (c6trans (c6lift (Word.tri W y y) y z z (Word.tri z x (Word.tri x x z)))
        (c6trans (c6lift W y y y (Word.tri z z (Word.tri z x (Word.tri x x z))))
        (c6trans (c6push (c6push (c6F_zzzx _)))
        (c6trans (c6back (c6push (c6push (c6lift y z z z (Word.tri x x z)))))
        (c6trans (c6back (c6push (c6push (c6lift (Word.tri y z z) z x x z))))
        (c6trans (c6push (c6push (c6cong (c6B_zzzx y) (c6refl _) (c6refl _))))
        (c6trans (c6push (c6push (c6lift (Word.tri y y z) z z x z)))
        (c6trans (c6push (c6push (c6lift y y z z (Word.tri z x z))))
        (c6trans (c6push (c6push (c6push (c6F_zzzx _))))
        (c6trans (c6back (c6lift W y y y (Word.tri y y (Word.tri y z (Word.tri z z z)))))
        (c6trans (c6back (c6lift (Word.tri W y y) y y y (Word.tri y z (Word.tri z z z))))
        (c6trans (c6back (c6lift (Word.tri (Word.tri W y y) y y) y y z (Word.tri z z z)))
        (c6back (c6lift (Word.tri (Word.tri (Word.tri W y y) y y) y y) z z z z)))))))))))))))))))))))))))))))))))

theorem c6SB_y_x (W : Word) :
    Q6CTie x y z (Word.tri (Word.tri (Word.tri W y y) y y) y y)
      (Word.tri (Word.tri (Word.tri W x x) x x) x x) :=
  c6back (c6SB_x_y W)

end

/-- **`Least` is inside the relation with the pull-back along any pair, at every frame**: each of the
law's rules a rule of `Q6CTie` (the nesting at a letter is the nesting at that word, the pull-back along a doubled
letter one of the nine pairs) -/
theorem c6_of_q6 {x y z u v : Word} (h : Least x y z u v) : Q6CTie x y z u v :=
  fun R r m g n1 n2 f1 f2 f3 f4 f5 f6 _ _ _ _ _ _ e1 _ _ _ e5 _ _ _ e9 h1 _ _ _ h5 _ _ _ h9 =>
    h R r m g
      (fun a b d e => n1 a b x d e) (fun a b d e => n1 a b y d e) (fun a b d e => n1 a b z d e)
      (fun a b d e => n2 a b x d e) (fun a b d e => n2 a b y d e) (fun a b d e => n2 a b z d e)
      f1 f2 f3 f4 f5 f6 e1 e5 e9 h1 h5 h9

#print axioms c6refl
#print axioms c6meet
#print axioms c6cong
#print axioms c6N12
#print axioms c6N23
#print axioms c6F_yxxx
#print axioms c6B_yxxx
#print axioms c6F_zxxx
#print axioms c6B_zxxx
#print axioms c6F_xyyy
#print axioms c6B_xyyy
#print axioms c6F_zyyy
#print axioms c6B_zyyy
#print axioms c6F_xzzz
#print axioms c6B_xzzz
#print axioms c6F_yzzz
#print axioms c6B_yzzz
#print axioms c6cF_xx
#print axioms c6cB_xx
#print axioms c6cF_xy
#print axioms c6cB_xy
#print axioms c6cF_xz
#print axioms c6cB_xz
#print axioms c6cF_yx
#print axioms c6cB_yx
#print axioms c6cF_yy
#print axioms c6cB_yy
#print axioms c6cF_yz
#print axioms c6cB_yz
#print axioms c6cF_zx
#print axioms c6cB_zx
#print axioms c6cF_zy
#print axioms c6cB_zy
#print axioms c6cF_zz
#print axioms c6cB_zz
#print axioms c6back
#print axioms c6trans
#print axioms c6lift
#print axioms c6push
#print axioms c6F_xxxz
#print axioms c6B_xxxz
#print axioms c6F_xxxy
#print axioms c6B_xxxy
#print axioms c6F_yyyz
#print axioms c6B_yyyz
#print axioms c6F_yyyx
#print axioms c6B_yyyx
#print axioms c6F_zzzy
#print axioms c6B_zzzy
#print axioms c6F_zzzx
#print axioms c6B_zzzx
#print axioms c6SF_y_z
#print axioms c6SF_z_y
#print axioms c6SB_y_z
#print axioms c6SB_z_y
#print axioms c6SF_x_z
#print axioms c6SF_z_x
#print axioms c6SB_x_z
#print axioms c6SB_z_x
#print axioms c6SF_x_y
#print axioms c6SF_y_x
#print axioms c6SB_x_y
#print axioms c6SB_y_x
#print axioms c6_of_q6

end Tristar3.Bridge
