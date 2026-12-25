module

prelude

/-! The prelude: the signature (a sort of words `Word`, the act `tri`, the letters `F`, `B`, `T`, the tie `K`) and
eleven lines over it, each a section variable. No axiom is declared: every theorem read over the lines takes the lines
it uses as its hypotheses, and none depends on an axiom. The lines: the carrier (`carry`, the push inside; `pullF`,
`pullB`, the pull outside), the legs (the twist at every cube, both ways: the six exchanges, each one closed tie
at its pivot, `[p q [q q q]] ~ [q q [q r q]]`, front `p`, cube `q`, back `r`), the centre (`meet`, `nest`).
The legs carry no quantifier: over the five letter-free lines each tie gives its exchange at every word,
`[p q [q q w]] ~ [q q [q r w]]` (`Base6.exch_of`), and is that exchange at `w = q`, so the eleven lines are
equivalent to the eleven with the exchanges at every word (`PreludeTies`). The six ties are fixed by every relabelling
of the letters; every non-cyclic triple of them gives the other three (`RG.Any3`). The readings of the kernel's
theorems (`SixRead`) use the eleven lines. No definition: nothing here quantifies over a proposition or a relation but
the tie `K`. -/

@[expose] public noncomputable section

namespace Tristar3
namespace PreludeLines

section TriStar
-- signature
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
-- carrier: push inside, pull outside
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
-- legs: the twist at every cube, both ways, each one closed tie at the cube's letter (at every word: Base6.exch_of);
-- every non-cyclic triple gives the rest (Any3)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
-- centre (glue derived, Base6.glue_of)
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))

end TriStar
end PreludeLines
end Tristar3
