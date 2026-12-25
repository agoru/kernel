module

prelude
public import Base6
public import Collapse5C2_Letters
public import Collapse5C6_Letters

/-! Stage 1 of the six pairs of five letters, the class of `x y x y z ~ z y z y x` and the class of its reverse
`x y z y z ~ z y x y x` (Lean's letters `T`, `F`, `B` read `x`, `y`, `z`). Each theorem takes the lines of the prelude
word for word, each exchange one closed tie at its pivot: the steps, in the generated modules `Collapse5C2_*` and
`Collapse5C6_*` (src/collapse5/gen_collapse5.py), are rules that take each exchange at every word as a binder (a
quantified premise), and `Base6.exch_of` gives it from the closed tie over the five letter-free lines, one substitution
per use. `stage1_c2`, `stage1_c6`: from the premise, `[U y U] ~ [W y W]`, over the eleven lines; rules, whose
conclusions tie no two letters. From the premise and `U ~ W` the generated modules tie the letters
(`Collapse5C2.Letters.letters`, `Collapse5C6.Letters.letters`), collapse rules with the tie `U ~ W` as a premise. -/

@[expose] public section

namespace Tristar3
namespace Collapse5

section Eleven
variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}
variable (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
  (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
  (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
variable (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
  (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
  (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
  (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
  (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
  (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
variable (meet : ∀ a b c : Word, K a c → K b c → K a b)
  (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
include carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest

/-- `z y z y x ~ x y x y z` gives `[U y U] ~ [W y W]`, `U = x^6 y y z z x x z z x`, `W = x z z x x z z x z z x x z z z`,
over the eleven lines -/
theorem stage1_c2 (h : K (tri B F (tri B F T)) (tri T F (tri T F B))) :
    K (tri (tri T T (tri T T (tri T T (tri F F (tri B B (tri T T (tri B B T))))))) F
        (tri T T (tri T T (tri T T (tri F F (tri B B (tri T T (tri B B T))))))))
      (tri (tri T B (tri B T (tri T B (tri B T (tri B B (tri T T (tri B B B))))))) F
        (tri T B (tri B T (tri T B (tri B T (tri B B (tri T T (tri B B B)))))))) :=
  Collapse5C2.Stage1.stage1 carry pullF pullB
    (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eFTB)
    (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBFT)
    (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFBT)
    meet nest h

/-- `z y x y x ~ x y z y z` gives `[U y U] ~ [W y W]`, `U = x^6 y x z z x x z z y`, `W = x x y x x y y x x y z z x x x`,
over the eleven lines -/
theorem stage1_c6 (h : K (tri B F (tri T F T)) (tri T F (tri B F B))) :
    K (tri (tri T T (tri T T (tri T T (tri F T (tri B B (tri T T (tri B B F))))))) F
        (tri T T (tri T T (tri T T (tri F T (tri B B (tri T T (tri B B F))))))))
      (tri (tri T T (tri F T (tri T F (tri F T (tri T F (tri B B (tri T T T))))))) F
        (tri T T (tri F T (tri T F (tri F T (tri T F (tri B B (tri T T T)))))))) :=
  Collapse5C6.Stage1.stage1 carry pullF pullB
    (Base6.exch_of carry pullF pullB meet nest eBTF) (Base6.exch_of carry pullF pullB meet nest eFTB)
    (Base6.exch_of carry pullF pullB meet nest eTFB) (Base6.exch_of carry pullF pullB meet nest eBFT)
    (Base6.exch_of carry pullF pullB meet nest eTBF) (Base6.exch_of carry pullF pullB meet nest eFBT)
    meet nest h

end Eleven

end Collapse5
end Tristar3

#print axioms Tristar3.Collapse5.stage1_c2
#print axioms Tristar3.Collapse5.stage1_c6
