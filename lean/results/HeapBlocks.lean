module

prelude
public import Base6

/-! Two words of one length that the heap separates, read at the cubes. The image of a word at the cubes is a product of
cubes, and the rows `Normal.join_*` bring it to one block and laps: `x^3`, `y^3` or `z^3` at an odd length, `x^3 y^3`,
`x^3 z^3` or `x^6` in front of a word at an even one. Here two blocks of even length that are tied in front of one word
give the tie of two cubes, over the core lines alone; `Interp.cube_collapse`, at each two letters, takes that to a tie
of two letters. Applied at a pair that the heap separates, it gives the sentence of Metatheorem 6.3 (2) on that pair; no
pair is written here. -/

@[expose] public section

namespace Tristar3
namespace Reproof
namespace HeapBlocks

variable {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
  (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB meet nest

/-- one letter off in front: `a u ~ a v`, each side written `[a p u]`, gives `[p u c] ~ [q v c]` -/
theorem front_off (a p q u v c : Word) (h : K (tri a p u) (tri a q v)) : K (tri p u c) (tri q v c) :=
  pullF a a _ _ (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (Base6.n23 carry pullF pullB meet nest a a p u c))
    (Base6.trans meet nest pullF (carry _ _ a c h) (Base6.n23 carry pullF pullB meet nest a a q v c)))

/-- `[p [p p w] c]` is the cube of `p` in front of `w c` -/
theorem cube_front (p w c : Word) : K (tri p (tri p p w) c) (tri (tri p p p) w c) :=
  Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest p p p w c)
    (Base6.symm meet nest pullF (Base6.glue_of carry pullF pullB meet nest p p p w c))

/-- `a^3 p^3 w ~ a^3 q^3 w` gives `p^3 ~ q^3`: at `q = a` the second block is `a^6` -/
theorem blocks (a p q w : Word)
    (h : K (tri a a (tri a p (tri p p w))) (tri a a (tri a q (tri q q w)))) : K (tri p p p) (tri q q q) :=
  pullB w w _ _ (Base6.trans meet nest pullF
    (Base6.symm meet nest pullF (cube_front carry pullF pullB meet nest p w w))
    (Base6.trans meet nest pullF
      (front_off carry pullF pullB meet nest a p q _ _ w (pullF a a _ _ h))
      (cube_front carry pullF pullB meet nest q w w)))

end HeapBlocks
end Reproof
end Tristar3
