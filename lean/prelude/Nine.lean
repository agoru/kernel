module

prelude

/-! Nine lines, an equivalent form of the twelve of `Prelude.lean`. Four of them that name no letter are lines of the
prelude, `carry` there `pushM`, and `sym`, `trans` and `nest`; the two pulls are not. The readings
and the chains of this folder, of `lemmas/`, `native/` and `results/` are written over the eleven lines, which
`eleven.py` reads off this file, and `Parts.lean` and `Exchanges.lean` prove what is needed in each direction. The
signature (a sort of words `Word`, the act `tri`, the letters `F`, `B`, `T`, the tie `K`) and nine lines over it, each a
section variable. The lines: compatibility and cancellation (`carry`, the push inside; `pullF`, `pullB`, the pull
outside), three of the six exchanges (each one closed tie at its pivot, `[p q [q q q]] ~ [q q [q r q]]`, front `p`, cube
`q`, back `r`: `eTFB`, `eTBF`, `eFBT`), nesting and chaining (`nest`; `sym`, a tie read backwards; `trans`, two ties
chained).

The eleven lines are `carry`, `pullF`, `pullB`, the six exchanges, `meet` (`K a c → K b c → K a b`) and `nest`. Over the
nine, `meet` is a theorem (`meet_of`) and so are the three other exchanges, `eBTF`, `eFTB`, `eBFT` (`Exchanges.lean`,
from `RG.Any3`); over the eleven, `sym` and `trans` are theorems (`Base6.symm`, `Base6.trans`). No definition: nothing
here quantifies over a proposition or a relation but the tie `K`. -/

@[expose] public noncomputable section

namespace Tristar3
namespace PreludeNine

section TriStar
-- signature
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
-- compatibility and cancellation: push inside, pull outside
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
-- legs: the twist at a cube, each one closed tie at the cube's letter (at every word: Base6.exch_of); the three others
-- are chains over these nine (Exchanges.lean)
variable (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
-- centre (glue derived, Base6.glue_of; the meet derived, meet_of)
variable (sym : ∀ a b : Word, K a b → K b a)
  (trans : ∀ a b c : Word, K a b → K b c → K a c)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))

end TriStar
end PreludeNine
end Tristar3
