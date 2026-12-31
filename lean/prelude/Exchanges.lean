module

prelude
public import Any3

/-! What the nine lines of `Nine.lean` give of the eleven of the readings: the meet, `meet_of`, from `sym` and `trans`,
two lines of `Prelude.lean` too; and the three exchanges that `Nine.lean` does not write, under their names in
`Prelude.lean`: `eBTF`, `eFTB` and `eBFT`, each the closed tie at its pivot `[p q [q q q]] ~ [q q [q r q]]` (front `p`,
cube `q`, back `r`), and each a theorem over the nine lines (`RG.Any3.of_FBT_TBF_TFB_BTF`, `_FTB`, `_BFT`, the meet
passed as `meet_of`), its binders the nine lines in their order there. So the eleven lines of the readings (`SixRead`)
and of the chains (`ENative`, `ENativeSix1`) hold over the nine, and over the twelve of `Prelude.lean`,
which writes the six exchanges and gives the letter-free lines by `Parts.lean`. Each a theorem with no axiom. -/

@[expose] public section

namespace Tristar3
namespace PreludeLines

variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}

/-- the meet: two words tied to a third are tied, from `sym` and `trans` -/
theorem meet_of (sym : ∀ a b : Word, K a b → K b a) (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (a b c : Word) (h1 : K a c) (h2 : K b c) :
    K a b :=
  trans a c b h1 (sym b c h2)

/-- the exchange `eBTF` at its pivot `T`, from the nine lines -/
theorem eBTF (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (sym : ∀ a b : Word, K a b → K b a)
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  RG.Any3.of_FBT_TBF_TFB_BTF carry pullF pullB (meet_of sym trans) nest eFBT eTBF eTFB
/-- the exchange `eFTB` at its pivot `T`, from the nine lines -/
theorem eFTB (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (sym : ∀ a b : Word, K a b → K b a)
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  RG.Any3.of_FBT_TBF_TFB_FTB carry pullF pullB (meet_of sym trans) nest eFBT eTBF eTFB
/-- the exchange `eBFT` at its pivot `F`, from the nine lines -/
theorem eBFT (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (sym : ∀ a b : Word, K a b → K b a)
    (trans : ∀ a b c : Word, K a b → K b c → K a c)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  RG.Any3.of_FBT_TBF_TFB_BFT carry pullF pullB (meet_of sym trans) nest eFBT eTBF eTFB

end PreludeLines
end Tristar3

#print axioms Tristar3.PreludeLines.meet_of
#print axioms Tristar3.PreludeLines.eBTF
#print axioms Tristar3.PreludeLines.eFTB
#print axioms Tristar3.PreludeLines.eBFT
