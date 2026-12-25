module

prelude
public import Spine
public import Base6

/-! The pad is the one shape of a pull. The base lemmas that move a tie into the third place
(`Base6.c3_of`), the middle nesting into the third place (`Base6.n23`) and a tie into the first place
(`Base6.c1_of`) are each one pad, written here at their own statements over the core lines, and the glue is the nest
and one of them; beside each, the base's own proof at the same statement (`_base`). With the flips of `Spine`
(`flip2FB` ... `flip6BF`, the pad and its mirror), `SpineSix.flip_rows` and `SpineSix.midpull`, every pull of the
spine and its base is one pad: a tie carried into the middle place of `[w _ e]`, the two sides regrouped in front of
the pad `t e`, the pad pulled off (behind, or in front: `Spine.padF`, the pad at the mirror). Only the reflexive tie
(the nest met with itself, then a pull) and the regroupings that feed a pad are not pads. No axiom.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

@[expose] public section

namespace Tristar3
namespace Spine
namespace Pad

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}

/-- reflexivity: the nest met with itself, pulled along `[u u u] u` (`Base6.refl`, the same statement) -/
theorem refl (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v) (u : Word) : K u u :=
  (Base6.refl meet nest pullF u)

/-- the middle nesting moved to the third place is one pad: `[b c d] e ~ b [c d e]` (a nesting) carried into
`[a _ a]`, the sides nested in front of the pad `a a` -/
theorem n23 (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a b c d e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  Spine.pad (refl meet nest pullF) meet c2 (pullB a a) (nest a (tri b c d) e a a) (nest a b (tri c d e) a a)
    (nest b c d e a)

/-- the carry at the third place is one pad: `[b u a] ~ [b v a]` carried into `[a _ a]` -/
theorem c3_of (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (u v a b : Word) (h : K u v) :
    K (tri a b u) (tri a b v) :=
  Spine.pad (refl meet nest pullF) meet c2 (pullB a a) (nest a b u a a) (nest a b v a a) (c2 _ _ b a h)

/-- the carry at the first place is one pad at the mirror (`Spine.padF`): `[b u b] ~ [b v b]` carried into
`[b _ c]`, the sides nested behind the pad `b b`, which is pulled off in front -/
theorem c1_of (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (u v b c : Word) (h : K u v) :
    K (tri u b c) (tri v b c) :=
  Spine.padF (refl meet nest pullF) meet c2 (pullF b b)
    (Spine.symm (refl meet nest pullF) meet (n23 c2 pullF pullB meet nest b b u b c))
    (Spine.symm (refl meet nest pullF) meet (n23 c2 pullF pullB meet nest b b v b c)) (c2 _ _ b b h)

/-- the glue: the nest, then the pad `n23` -/
theorem glue_of (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a b c d e : Word) :
    K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  Spine.trans (refl meet nest pullF) meet (nest a b c d e) (n23 c2 pullF pullB meet nest a b c d e)

/-! The base's own proofs, at the same statements -/

theorem n23_base (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a b c d e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  Base6.n23 c2 pullF pullB meet nest a b c d e

theorem c3_of_base (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (u v a b : Word) (h : K u v) :
    K (tri a b u) (tri a b v) :=
  Base6.c3_of c2 pullF pullB meet nest u v a b h

theorem c1_of_base (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (u v b c : Word) (h : K u v) :
    K (tri u b c) (tri v b c) :=
  Base6.c1_of c2 pullF pullB meet nest u v b c h

theorem glue_of_base (c2 : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a b c d e : Word) :
    K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  Base6.glue_of c2 pullF pullB meet nest a b c d e

end Pad
end Spine
end Tristar3
