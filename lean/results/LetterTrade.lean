module

prelude
public import Base6
public import HeapBlocks

/-! A common word in front of two words, or behind them, may be replaced by any other, over the core lines alone. The
two words that stay are strings of even length, `p u` and `q v`, so they are read with one more word at an end. One word
off in front is `HeapBlocks.front_off`. -/

@[expose] public section

namespace Tristar3
namespace Reproof
namespace LetterTrade

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB meet nest

/-- one word off behind: `u p a ~ v q a` gives `c u p ~ c v q` -/
theorem off_behind (a p q u v c : Word) (h : K (tri u p a) (tri v q a)) : K (tri c u p) (tri c v q) :=
  pullB a c _ _ (Base6.trans meet nest pullF (nest c u p a c)
    (Base6.trans meet nest pullF (carry _ _ c c h) (Base6.symm meet nest pullF (nest c v q a c))))

/-- `a p u ~ a q v` gives `b p u ~ b q v` -/
theorem trade_front (a b p q u v : Word) (h : K (tri a p u) (tri a q v)) : K (tri b p u) (tri b q v) :=
  pullB b b _ _ (Base6.trans meet nest pullF (nest b p u b b)
    (Base6.trans meet nest pullF
      (carry _ _ b b (HeapBlocks.front_off carry pullF pullB meet nest a p q u v b h))
      (Base6.symm meet nest pullF (nest b q v b b))))

/-- `u p a ~ v q a` gives `u p b ~ v q b` -/
theorem trade_behind (a b p q u v : Word) (h : K (tri u p a) (tri v q a)) : K (tri u p b) (tri v q b) :=
  pullF b b _ _ (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest b b u p b))
    (Base6.trans meet nest pullF
      (carry _ _ b b (off_behind carry pullF pullB meet nest a p q u v b h))
      (Base6.n23 carry pullF pullB meet nest b b v q b)))

end LetterTrade
end Reproof
end Tristar3
