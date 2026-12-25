module

prelude
public import Base6

/-! The six exchanges at every word, `[p q [q q w]] ~ [q q [q r w]]` (front `p`, cube `q`, back `r`), the exchanges of
the prelude written with a quantifier: each a theorem of its line, the closed tie at the pivot `[p q [q q q]] ~ [q q [q r q]]`, and the
five letter-free lines carry, pullF, pullB, meet and nest (`eBTF_w` and its kin, each `Base6.exch_of` at the frame of
the letters); and each line the exchange at `w = q` (`eBTF_of_w` and its kin). So the eleven lines with the six ties
and the eleven with the six exchanges at every word are equivalent, line for line, over the five letter-free lines.
Each a theorem over the lines it names, with no axiom. -/

@[expose] public section

namespace Tristar3
namespace PreludeTies

variable {Word : Type} {tri : Word → Word → Word → Word} {F B T : Word} {K : Word → Word → Prop}

/-- the exchange `eBTF` at every word, from its tie at the pivot `T` -/
theorem eBTF_w (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) :
    ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w)) :=
  Base6.exch_of carry pullF pullB meet nest eBTF
/-- the exchange `eFTB` at every word, from its tie at the pivot `T` -/
theorem eFTB_w (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) :
    ∀ w : Word, K (tri F T (tri T T w)) (tri T T (tri T B w)) :=
  Base6.exch_of carry pullF pullB meet nest eFTB
/-- the exchange `eTFB` at every word, from its tie at the pivot `F` -/
theorem eTFB_w (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) :
    ∀ w : Word, K (tri T F (tri F F w)) (tri F F (tri F B w)) :=
  Base6.exch_of carry pullF pullB meet nest eTFB
/-- the exchange `eBFT` at every word, from its tie at the pivot `F` -/
theorem eBFT_w (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) :
    ∀ w : Word, K (tri B F (tri F F w)) (tri F F (tri F T w)) :=
  Base6.exch_of carry pullF pullB meet nest eBFT
/-- the exchange `eTBF` at every word, from its tie at the pivot `B` -/
theorem eTBF_w (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) :
    ∀ w : Word, K (tri T B (tri B B w)) (tri B B (tri B F w)) :=
  Base6.exch_of carry pullF pullB meet nest eTBF
/-- the exchange `eFBT` at every word, from its tie at the pivot `B` -/
theorem eFBT_w (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B))) :
    ∀ w : Word, K (tri F B (tri B B w)) (tri B B (tri B T w)) :=
  Base6.exch_of carry pullF pullB meet nest eFBT
/-- the tie `eBTF`: the exchange at the pivot `T` -/
theorem eBTF_of_w (eBTF : ∀ w : Word, K (tri B T (tri T T w)) (tri T T (tri T F w))) :
    K (tri B T (tri T T T)) (tri T T (tri T F T)) :=
  eBTF T
/-- the tie `eFTB`: the exchange at the pivot `T` -/
theorem eFTB_of_w (eFTB : ∀ w : Word, K (tri F T (tri T T w)) (tri T T (tri T B w))) :
    K (tri F T (tri T T T)) (tri T T (tri T B T)) :=
  eFTB T
/-- the tie `eTFB`: the exchange at the pivot `F` -/
theorem eTFB_of_w (eTFB : ∀ w : Word, K (tri T F (tri F F w)) (tri F F (tri F B w))) :
    K (tri T F (tri F F F)) (tri F F (tri F B F)) :=
  eTFB F
/-- the tie `eBFT`: the exchange at the pivot `F` -/
theorem eBFT_of_w (eBFT : ∀ w : Word, K (tri B F (tri F F w)) (tri F F (tri F T w))) :
    K (tri B F (tri F F F)) (tri F F (tri F T F)) :=
  eBFT F
/-- the tie `eTBF`: the exchange at the pivot `B` -/
theorem eTBF_of_w (eTBF : ∀ w : Word, K (tri T B (tri B B w)) (tri B B (tri B F w))) :
    K (tri T B (tri B B B)) (tri B B (tri B F B)) :=
  eTBF B
/-- the tie `eFBT`: the exchange at the pivot `B` -/
theorem eFBT_of_w (eFBT : ∀ w : Word, K (tri F B (tri B B w)) (tri B B (tri B T w))) :
    K (tri F B (tri B B B)) (tri B B (tri B T B)) :=
  eFBT B

end PreludeTies
end Tristar3

#print axioms Tristar3.PreludeTies.eBTF_w
#print axioms Tristar3.PreludeTies.eFTB_w
#print axioms Tristar3.PreludeTies.eTFB_w
#print axioms Tristar3.PreludeTies.eBFT_w
#print axioms Tristar3.PreludeTies.eTBF_w
#print axioms Tristar3.PreludeTies.eFBT_w
#print axioms Tristar3.PreludeTies.eBTF_of_w
#print axioms Tristar3.PreludeTies.eFTB_of_w
#print axioms Tristar3.PreludeTies.eTFB_of_w
#print axioms Tristar3.PreludeTies.eBFT_of_w
#print axioms Tristar3.PreludeTies.eTBF_of_w
#print axioms Tristar3.PreludeTies.eFBT_of_w
