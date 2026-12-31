module

prelude

/-! The prelude: the signature (a sort of words `Word`, the act `tri`, the letters `F`, `B`, `T`, the tie `K`) and
twelve lines over it, each a section variable. No axiom is declared: every theorem read over the lines takes the lines
it uses as its hypotheses, and none depends on an axiom. Six lines name no letter. Three have one tie as premise, the
carrier: a tie pushed between two words (`pushM`) and pulled out from between them (`pullM`), and a tie read backwards
(`sym`). Three give the nesting and the chain, the centre: `nest`, the bracket moved from the first place to the middle
one; `tsen`, from the middle place to the last, which is `nest` with every word read backwards; and `trans`, two ties
chained. Six are the legs, the twist at a cube, each one closed tie at its pivot, `[p q [q q q]] ~ [q q [q r q]]`, front
`p`, cube `q`, back `r`, one for each order of the three letters.

Each letter-free line is general: its words are variables, no two of them one. Read backwards, `nest` and `tsen` are
each the other, once the tie is read backwards too (`sym`), and `pushM`, `pullM`, `sym` and `trans` are themselves: a
tie is pushed and pulled at the middle place alone, the one that reading backwards fixes. Premise and conclusion
exchanged, `pushM` and `pullM` are each the other and `sym` is itself. The six exchanges are written so that none is
picked: every relabelling of the letters fixes them as a set. They are not independent, since any three of them that are
no cyclic triple give the other three (`RG.Any3`).

The nine lines of an earlier prelude (`Nine.lean`) are `carry`, which is `pushM` by another name, `pullF`, `pullB`,
`sym`, `trans`, `nest` and three of the six exchanges. `Parts.lean` proves the two that are no line here from the six
here (`pullF_of`, `pullB_of`), and `pullM` and `tsen` from the nine (`pullM_of`, `tsen_of`); `Exchanges.lean` proves the
three other exchanges and the meet of the eleven lines (`meet_of`, from `sym` and `trans`). So the twelve, the nine and
the eleven lines of the readings (`SixRead`, `ENative`) give the same ties (a metatheorem, from these derivations). The
outer associativity `[[a b l] d e] ~ [a b [l d e]]` is a chain over `nest`, `tsen` and `trans` (`glue_of`), and a tie is
pushed into the two outer places by `pushF_of` and `pushB_of`. Each of the six letter-free lines fails in a model of the
eleven others (the exact checks, `tests/parts.py`). The exchanges carry no quantifier: over the letter-free lines each
gives its exchange at every word, `[p q [q q w]] ~ [q q [q r w]]` (`Restated.Base6.exch_of`). No definition: nothing
here quantifies over a proposition or a relation but the tie `K`. -/

@[expose] public noncomputable section

namespace Tristar3
namespace PreludeLines

section TriStar
-- signature
variable {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
-- carrier: the lines with one tie as premise: push between two words, pull from between them, read backwards
variable (pushM : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullM : ∀ a b u v : Word, K (tri a u b) (tri a v b) → K u v)
  (sym : ∀ a b : Word, K a b → K b a)
-- legs: the twist at a cube, the six exchanges, each one closed tie at the cube's letter
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
-- centre: the nesting, its mirror image, and two ties chained
variable (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
  (tsen : ∀ a b l d e : Word, K (tri a (tri b l d) e) (tri a b (tri l d e)))
  (trans : ∀ a b c : Word, K a b → K b c → K a c)

end TriStar
end PreludeLines
end Tristar3
