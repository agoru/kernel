module

prelude
public import Base6
public import ENative
public import ENativeSix1
public import SixSpine

/-! Ties of words derived from the eleven lines. The lap crosses every letter and is shared; at the frame of the cubes the act of
three loads is a load with a lap, so every closing holds there with no further line; Artin A2 at (B^4 T^3, T^3 B^4);
the dual law at three-letter words; the braid at the 21 pairs of three-letter words that braid in the least model.
Each theorem takes the eleven lines as hypotheses (no axiom); no `Init`. -/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace CubeClosings

/-- the middle place cancels: the carry, the nest and the two pulls -/
theorem cancel_2 {Word : Type} {tri : Word → Word → Word → Word} {K : Word → Word → Prop}
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a c u v : Word)
    (h : K (tri a u c) (tri a v c)) : K u v :=
  pullF a a u v (pullB c a _ _ (Base6.trans meet nest pullF (nest a a u c a)
    (Base6.trans meet nest pullF (carry _ _ a a h) (Base6.symm meet nest pullF (nest a a v c a)))))

/-- the lap of B crosses F: F B^6 a w ~ B^6 F a w (`Spine.Kernel.square_central_y` read at the relabelling (F, B, T) -> (F, T, B), its sides exchanged) -/
theorem lapx_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri F B (tri B B (tri B B (tri B a w)))) (tri B B (tri B B (tri B B (tri F a w)))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.square_central_y tri F T B K carry pullF pullB eTBF eFBT meet nest a w))

/-- the lap of T crosses F: F T^6 a w ~ T^6 F a w (`Spine.Kernel.square_central_y`, its sides exchanged) -/
theorem lapx_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri F T (tri T T (tri T T (tri T a w)))) (tri T T (tri T T (tri T T (tri F a w)))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.square_central_y tri F B T K carry pullF pullB eBTF eFTB meet nest a w))

/-- the lap of F crosses B: B F^6 a w ~ F^6 B a w (`Spine.Kernel.square_central_y` read at the relabelling (F, B, T) -> (B, T, F), its sides exchanged) -/
theorem lapx_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri B F (tri F F (tri F F (tri F a w)))) (tri F F (tri F F (tri F F (tri B a w)))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.square_central_y tri B T F K carry pullF pullB eTFB eBFT meet nest a w))

/-- the lap of T crosses B: B T^6 a w ~ T^6 B a w (`Spine.Kernel.square_central_y` read at the relabelling (F, B, T) -> (B, F, T), its sides exchanged) -/
theorem lapx_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri B T (tri T T (tri T T (tri T a w)))) (tri T T (tri T T (tri T T (tri B a w)))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.square_central_y tri B F T K carry pullF pullB eFTB eBTF meet nest a w))

/-- the lap of F crosses T: T F^6 a w ~ F^6 T a w (`Spine.Kernel.square_central_y` read at the relabelling (F, B, T) -> (T, B, F), its sides exchanged) -/
theorem lapx_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri T F (tri F F (tri F F (tri F a w)))) (tri F F (tri F F (tri F F (tri T a w)))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.square_central_y tri T B F K carry pullF pullB eBFT eTFB meet nest a w))

/-- the lap of B crosses T: T B^6 a w ~ B^6 T a w (`Spine.Kernel.square_central_y` read at the relabelling (F, B, T) -> (T, F, B), its sides exchanged) -/
theorem lapx_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (a w : Word) :
    K (tri T B (tri B B (tri B B (tri B a w)))) (tri B B (tri B B (tri B B (tri T a w)))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.square_central_y tri T F B K carry pullF pullB eFBT eTBF meet nest a w))

/-- the shared lap: F^6 w ~ B^6 w (`ThmEN.lapF` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem lap_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri B B (tri B B (tri B B w))) :=
  (ThmEN.lapF carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the shared lap: F^6 w ~ T^6 w (`ThmEN.lapF`, the same statement) -/
theorem lap_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  (ThmEN.lapF carry pullF pullB eBTF eFTB eTFB eBFT eTBF eFBT meet nest w)

/-- the shared lap: B^6 w ~ F^6 w (`ThmEN.lapF` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem lap_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri F F (tri F F (tri F F w))) :=
  (ThmEN.lapF carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the shared lap: B^6 w ~ T^6 w (`ThmEN.lapF` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem lap_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  (ThmEN.lapF carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the shared lap: T^6 w ~ F^6 w (`ThmEN.lapF` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem lap_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri T T (tri T T (tri T T w))) (tri F F (tri F F (tri F F w))) :=
  (ThmEN.lapF carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the shared lap: T^6 w ~ B^6 w (`ThmEN.lapF` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem lap_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
    (carry : ∀ u v a c : Word, K u v → K (tri a u c) (tri a v c))
    (pullF : ∀ a b u v : Word, K (tri a b u) (tri a b v) → K u v)
    (pullB : ∀ a b u v : Word, K (tri u a b) (tri v a b) → K u v)
    (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T)))
    (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T)))
    (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F)))
    (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F)))
    (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B)))
    (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
    (meet : ∀ a b c : Word, K a c → K b c → K a b)
    (nest : ∀ a b l d e : Word, K (tri (tri a b l) d e) (tri a (tri b l d) e)) (w : Word) :
    K (tri T T (tri T T (tri T T w))) (tri B B (tri B B (tri B B w))) :=
  (ThmEN.lapF carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

end CubeClosings
end Tristar3

#print axioms Tristar3.CubeClosings.lapx_FB
#print axioms Tristar3.CubeClosings.lapx_FT
#print axioms Tristar3.CubeClosings.lapx_BF
#print axioms Tristar3.CubeClosings.lapx_BT
#print axioms Tristar3.CubeClosings.lapx_TF
#print axioms Tristar3.CubeClosings.lapx_TB
#print axioms Tristar3.CubeClosings.lap_FB
#print axioms Tristar3.CubeClosings.lap_FT
#print axioms Tristar3.CubeClosings.lap_BF
#print axioms Tristar3.CubeClosings.lap_BT
#print axioms Tristar3.CubeClosings.lap_TF
#print axioms Tristar3.CubeClosings.lap_TB
