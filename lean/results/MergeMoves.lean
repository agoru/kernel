module

prelude
public import Base6

/-! The normal word of the merge monoid `M`, by its letters and the act. The rules of `M` hold at the merged letters
(`Spine.Kernel.mq_*`), but a tie of two merged words is no tie of the words themselves, so the moves are stated here over
the core lines alone, each with the relations of `M` it uses as premises, at the words where it uses them. The relations
are `yx ~ xz ~ zy` in front of a word, and behind one. The step `D = yx` passes the letter behind it: `D y ~ x D`,
`D x ~ z D`, `D z ~ y D`. The middle one is the relation `yx ~ zy` in front of `x`, so it needs no rule. By `carry` each
holds between word variables. No statement here says that a normal word is the only one. -/

@[expose] public section

namespace Tristar3
namespace Reproof
namespace MergeMoves

variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB meet nest

/-- a relation in front of a word, read one letter further in: `[p q w] ~ [r s w]` gives `[a p [q w c]] ~ [a r [s w c]]` -/
theorem inner (a p q r s w c : Word) (h : K (tri p q w) (tri r s w)) :
    K (tri a p (tri q w c)) (tri a r (tri s w c)) :=
  Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest a p q w c))
    (Base6.trans meet nest pullF (carry _ _ a c h) (Base6.n23 carry pullF pullB meet nest a r s w c))

/-- `D y ~ x D` in front of a word: `yx y`, `xz y`, `x zy`, `x yx` -/
theorem pass_F (v w : Word) (h1 : K (tri F T (tri F v w)) (tri T B (tri F v w)))
    (h2 : K (tri B F v) (tri F T v)) :
    K (tri F T (tri F v w)) (tri T F (tri T v w)) :=
  Base6.trans meet nest pullF h1 (inner carry pullF pullB meet nest T B F F T v w h2)

/-- `D z ~ y D` in front of a word: `y xz`, `y yx` -/
theorem pass_B (v w : Word) (h : K (tri T B v) (tri F T v)) :
    K (tri F T (tri B v w)) (tri F F (tri T v w)) :=
  inner carry pullF pullB meet nest F T B F T v w h

omit carry pullB in
/-- `D y ~ x D` as a word: `yx y`, `xz y`, `x yx`, the last by the relation behind `x` -/
theorem last_F (h1 : K (tri F T F) (tri T B F)) (h2 : K (tri T B F) (tri T F T)) : K (tri F T F) (tri T F T) :=
  Base6.trans meet nest pullF h1 h2

end MergeMoves
end Reproof
end Tristar3
