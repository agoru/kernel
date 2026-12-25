module

prelude
public import Base6
public import CubeClosings
public import SixSpine
/-! The turn against the steps, and the two engines, over the eleven lines (`results/src/orbits/gen_orbits.py`). The turn `p^3 q^3` carries the step `r^2` of each letter to the step of the next letter of the cycle `p -> q -> s -> p` (`host_*`); read through the tree of the amalgam (a metatheorem, not a tie), this is the turn of a TriStar carrying its three hosts round. The cube of `p` carries the engine `p^3 q^3 p^2` to `q^3 p^3 p^2` (`eng_*`; `eng_TF` restates `Layout.turn_a4_a0`). All chains, each a path of the exchanges and of the laps of `CubeClosings` inside words, each family at every member of its permutation family. That the three steps are different, and that the engine has infinite order, are computed in Q6, not theorems. No axiom, no `Init`.

A theorem whose statement is that of a theorem before it (in this file or in one it imports) read at a
relabelling of the letters `F`, `B`, `T`, its word variables put to words and its sides possibly exchanged, over
lines among its own, is that theorem applied (one application: the letters relabelled, each exchange as its
image, each word variable as its word, under `Base6.symm` when the sides are exchanged), unless its own proof
is as short or shorter; where it has a doc comment, that comment names the theorem it is read from.
-/

set_option linter.unusedVariables false

@[expose] public section

namespace Tristar3
namespace TurnHosts

/-- the turn F^3 B^3 carries the step of F to the step of B: F^3 B^3 F^2 w ~ B^2 F^3 B^3 w -/
theorem host_FB_F {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri F F (tri F B (tri B B (tri F F w)))) (tri B B (tri F F (tri F B (tri B B w)))) :=
  (Base6.trans meet nest pullF (CubeClosings.cancel_2 carry pullF pullB meet nest T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F B (tri B B (tri F F w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri F F w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri F F w) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F w T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.refl meet nest pullF (tri F w T)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest eTBF) (tri F w T))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F T (tri B B (tri B F w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F T (tri B B (tri B F w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B (tri B F w) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B F w T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.refl meet nest pullF (tri F w T)))))))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest eTBF) w)))) (Base6.trans meet nest pullF (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest eBFT) (tri T B (tri B B w)))) (CubeClosings.cancel_2 carry pullF pullB meet nest T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B F (tri F F (tri T B (tri B B w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri T B (tri B B w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F T B (tri B B w) T) (Base6.c3_of carry pullF pullB meet nest _ _ F T (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B w T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.refl meet nest pullF (tri B w T)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest eBFT) (tri B B (tri B w T))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T B B (tri F F (tri F B (tri B B w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B F F (tri F B (tri B B w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ B F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B w) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B w T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.refl meet nest pullF (tri B w T)))))))))))))))))

/-- the turn F^3 B^3 carries the step of B to the step of T: F^3 B^3 B^2 w ~ T^2 F^3 B^3 w (`Spine.Kernel.twine_x_yy` read at the relabelling (F, B, T) -> (B, T, F) at the words of this statement) -/
theorem host_FB_B {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri F F (tri F B (tri B B (tri B B w)))) (tri T T (tri F F (tri F B (tri B B w)))) :=
  (Spine.Kernel.twine_x_yy tri B T F K carry pullF pullB eTFB meet nest B (tri B B w))

/-- the turn F^3 B^3 carries the step of T to the step of F: F^3 B^3 T^2 w ~ F^2 F^3 B^3 w -/
theorem host_FB_T {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri F F (tri F B (tri B B (tri T T w)))) (tri F F (tri F F (tri F B (tri B B w)))) :=
  (Base6.trans meet nest pullF (CubeClosings.cancel_2 carry pullF pullB meet nest T T _ _ (Base6.trans meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F B (tri B B (tri T T w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F B (tri B B (tri T T w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B B (tri T T w) T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B T T w T) (Base6.c3_of carry pullF pullB meet nest _ _ B T (Base6.refl meet nest pullF (tri T w T)))))))))) (Base6.trans meet nest pullF (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest eFBT) (tri T w T))))) (Base6.symm meet nest pullF (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest T F F (tri F F (tri B B (tri B T w))) T) (Base6.c3_of carry pullF pullB meet nest _ _ T F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F F F (tri B B (tri B T w)) T) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest F B B (tri B T w) T) (Base6.c3_of carry pullF pullB meet nest _ _ F B (Base6.trans meet nest pullF (Base6.n23 carry pullF pullB meet nest B B T w T) (Base6.c3_of carry pullF pullB meet nest _ _ B B (Base6.refl meet nest pullF (tri T w T)))))))))))))) (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.c3_of carry pullF pullB meet nest _ _ F F (Base6.symm meet nest pullF ((Base6.exch_of carry pullF pullB meet nest eFBT) w)))))

/-- the turn F^3 T^3 carries the step of F to the step of T: F^3 T^3 F^2 w ~ T^2 F^3 T^3 w (`host_FB_F` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem host_FT_F {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri F F (tri F T (tri T T (tri F F w)))) (tri T T (tri F F (tri F T (tri T T w)))) :=
  (host_FB_F tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the turn F^3 T^3 carries the step of T to the step of B: F^3 T^3 T^2 w ~ B^2 F^3 T^3 w (`Spine.Kernel.twine_x_yy` read at the relabelling (F, B, T) -> (T, B, F) at the words of this statement) -/
theorem host_FT_T {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri F F (tri F T (tri T T (tri T T w)))) (tri B B (tri F F (tri F T (tri T T w)))) :=
  (Spine.Kernel.twine_x_yy tri T B F K carry pullF pullB eBFT meet nest T (tri T T w))

/-- the turn F^3 T^3 carries the step of B to the step of F: F^3 T^3 B^2 w ~ F^2 F^3 T^3 w (`host_FB_T` read at the relabelling (F, B, T) -> (F, T, B)) -/
theorem host_FT_B {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri F F (tri F T (tri T T (tri B B w)))) (tri F F (tri F F (tri F T (tri T T w)))) :=
  (host_FB_T tri F T B K carry pullF pullB eTBF eFBT eBFT eTFB eBTF eFTB meet nest w)

/-- the turn B^3 F^3 carries the step of B to the step of F: B^3 F^3 B^2 w ~ F^2 B^3 F^3 w (`host_FB_F` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem host_BF_B {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri B B (tri B F (tri F F (tri B B w)))) (tri F F (tri B B (tri B F (tri F F w)))) :=
  (host_FB_F tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the turn B^3 F^3 carries the step of F to the step of T: B^3 F^3 F^2 w ~ T^2 B^3 F^3 w (`Spine.Kernel.twine_x_yy` read at the relabelling (F, B, T) -> (F, T, B) at the words of this statement) -/
theorem host_BF_F {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri B B (tri B F (tri F F (tri F F w)))) (tri T T (tri B B (tri B F (tri F F w)))) :=
  (Spine.Kernel.twine_x_yy tri F T B K carry pullF pullB eTBF meet nest F (tri F F w))

/-- the turn B^3 F^3 carries the step of T to the step of B: B^3 F^3 T^2 w ~ B^2 B^3 F^3 w (`host_FB_T` read at the relabelling (F, B, T) -> (B, F, T)) -/
theorem host_BF_T {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri B B (tri B F (tri F F (tri T T w)))) (tri B B (tri B B (tri B F (tri F F w)))) :=
  (host_FB_T tri B F T K carry pullF pullB eFTB eBTF eTBF eFBT eTFB eBFT meet nest w)

/-- the turn B^3 T^3 carries the step of B to the step of T: B^3 T^3 B^2 w ~ T^2 B^3 T^3 w (`host_FB_F` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem host_BT_B {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri B B (tri B T (tri T T (tri B B w)))) (tri T T (tri B B (tri B T (tri T T w)))) :=
  (host_FB_F tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the turn B^3 T^3 carries the step of T to the step of F: B^3 T^3 T^2 w ~ F^2 B^3 T^3 w (`Spine.Kernel.twine_x_yy` read at the relabelling (F, B, T) -> (T, F, B) at the words of this statement) -/
theorem host_BT_T {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri B B (tri B T (tri T T (tri T T w)))) (tri F F (tri B B (tri B T (tri T T w)))) :=
  (Spine.Kernel.twine_x_yy tri T F B K carry pullF pullB eFBT meet nest T (tri T T w))

/-- the turn B^3 T^3 carries the step of F to the step of B: B^3 T^3 F^2 w ~ B^2 B^3 T^3 w (`host_FB_T` read at the relabelling (F, B, T) -> (B, T, F)) -/
theorem host_BT_F {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri B B (tri B T (tri T T (tri F F w)))) (tri B B (tri B B (tri B T (tri T T w)))) :=
  (host_FB_T tri B T F K carry pullF pullB eTFB eBFT eFBT eTBF eFTB eBTF meet nest w)

/-- the turn T^3 F^3 carries the step of T to the step of F: T^3 F^3 T^2 w ~ F^2 T^3 F^3 w (`host_FB_F` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem host_TF_T {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri T T (tri T F (tri F F (tri T T w)))) (tri F F (tri T T (tri T F (tri F F w)))) :=
  (host_FB_F tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the turn T^3 F^3 carries the step of F to the step of B: T^3 F^3 F^2 w ~ B^2 T^3 F^3 w (`Spine.Kernel.twine_x_yy` at the words of this statement) -/
theorem host_TF_F {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri T T (tri T F (tri F F (tri F F w)))) (tri B B (tri T T (tri T F (tri F F w)))) :=
  (Spine.Kernel.twine_x_yy tri F B T K carry pullF pullB eBTF meet nest F (tri F F w))

/-- the turn T^3 F^3 carries the step of B to the step of T: T^3 F^3 B^2 w ~ T^2 T^3 F^3 w (`host_FB_T` read at the relabelling (F, B, T) -> (T, F, B)) -/
theorem host_TF_B {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri T T (tri T F (tri F F (tri B B w)))) (tri T T (tri T T (tri T F (tri F F w)))) :=
  (host_FB_T tri T F B K carry pullF pullB eFBT eTBF eBTF eFTB eBFT eTFB meet nest w)

/-- the turn T^3 B^3 carries the step of T to the step of B: T^3 B^3 T^2 w ~ B^2 T^3 B^3 w (`host_FB_F` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem host_TB_T {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri T T (tri T B (tri B B (tri T T w)))) (tri B B (tri T T (tri T B (tri B B w)))) :=
  (host_FB_F tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the turn T^3 B^3 carries the step of B to the step of F: T^3 B^3 B^2 w ~ F^2 T^3 B^3 w (`Spine.Kernel.twine_x_yy` read at the relabelling (F, B, T) -> (B, F, T) at the words of this statement) -/
theorem host_TB_B {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri T T (tri T B (tri B B (tri B B w)))) (tri F F (tri T T (tri T B (tri B B w)))) :=
  (Spine.Kernel.twine_x_yy tri B F T K carry pullF pullB eFTB meet nest B (tri B B w))

/-- the turn T^3 B^3 carries the step of F to the step of T: T^3 B^3 F^2 w ~ T^2 T^3 B^3 w (`host_FB_T` read at the relabelling (F, B, T) -> (T, B, F)) -/
theorem host_TB_F {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri T T (tri T B (tri B B (tri F F w)))) (tri T T (tri T T (tri T B (tri B B w)))) :=
  (host_FB_T tri T B F K carry pullF pullB eBFT eTFB eFTB eBTF eFBT eTBF meet nest w)

/-- the cube of F carries the engine F^3 B^3 F^2 to B^3 F^3 F^2: F^3 F^3 B^3 F^2 a w ~ B^3 F^3 F^2 F^3 a w (`Spine.Kernel.theta_YP_XT` read at the relabelling (F, B, T) -> (B, T, F) at the words of this statement, its sides exchanged) -/
theorem eng_FB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri F F (tri F F (tri F F (tri B B (tri B F (tri F a w)))))) (tri B B (tri B F (tri F F (tri F F (tri F F (tri F a w)))))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.theta_YP_XT tri B T F K carry pullF pullB eTFB eBFT meet nest F (tri F a w)))

/-- the cube of F carries the engine F^3 T^3 F^2 to T^3 F^3 F^2: F^3 F^3 T^3 F^2 a w ~ T^3 F^3 F^2 F^3 a w (`Spine.Kernel.theta_YP_XT` read at the relabelling (F, B, T) -> (T, B, F) at the words of this statement, its sides exchanged) -/
theorem eng_FT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri F F (tri F F (tri F F (tri T T (tri T F (tri F a w)))))) (tri T T (tri T F (tri F F (tri F F (tri F F (tri F a w)))))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.theta_YP_XT tri T B F K carry pullF pullB eBFT eTFB meet nest F (tri F a w)))

/-- the cube of B carries the engine B^3 F^3 B^2 to F^3 B^3 B^2: B^3 B^3 F^3 B^2 a w ~ F^3 B^3 B^2 B^3 a w (`Spine.Kernel.theta_YP_XT` read at the relabelling (F, B, T) -> (F, T, B) at the words of this statement, its sides exchanged) -/
theorem eng_BF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri B B (tri B B (tri B B (tri F F (tri F B (tri B a w)))))) (tri F F (tri F B (tri B B (tri B B (tri B B (tri B a w)))))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.theta_YP_XT tri F T B K carry pullF pullB eTBF eFBT meet nest B (tri B a w)))

/-- the cube of B carries the engine B^3 T^3 B^2 to T^3 B^3 B^2: B^3 B^3 T^3 B^2 a w ~ T^3 B^3 B^2 B^3 a w (`Spine.Kernel.theta_YP_XT` read at the relabelling (F, B, T) -> (T, F, B) at the words of this statement, its sides exchanged) -/
theorem eng_BT {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri B B (tri B B (tri B B (tri T T (tri T B (tri B a w)))))) (tri T T (tri T B (tri B B (tri B B (tri B B (tri B a w)))))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.theta_YP_XT tri T F B K carry pullF pullB eFBT eTBF meet nest B (tri B a w)))

/-- the cube of T carries the engine T^3 F^3 T^2 to F^3 T^3 T^2: T^3 T^3 F^3 T^2 a w ~ F^3 T^3 T^2 T^3 a w (restates `Layout.turn_a4_a0`) (`Spine.Kernel.theta_YP_XT` at the words of this statement, its sides exchanged) -/
theorem eng_TF {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri T T (tri T T (tri T T (tri F F (tri F T (tri T a w)))))) (tri F F (tri F T (tri T T (tri T T (tri T T (tri T a w)))))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.theta_YP_XT tri F B T K carry pullF pullB eBTF eFTB meet nest T (tri T a w)))

/-- the cube of T carries the engine T^3 B^3 T^2 to B^3 T^3 T^2: T^3 T^3 B^3 T^2 a w ~ B^3 T^3 T^2 T^3 a w (`Spine.Kernel.theta_YP_XT` read at the relabelling (F, B, T) -> (B, F, T) at the words of this statement, its sides exchanged) -/
theorem eng_TB {Word : Type} (tri : Word → Word → Word → Word) (F B T : Word) (K : Word → Word → Prop)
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
    K (tri T T (tri T T (tri T T (tri B B (tri B T (tri T a w)))))) (tri B B (tri B T (tri T T (tri T T (tri T T (tri T a w)))))) :=
  (Base6.symm meet nest pullF (Spine.Kernel.theta_YP_XT tri B F T K carry pullF pullB eFTB eBTF meet nest T (tri T a w)))

end TurnHosts
end Tristar3
#print axioms Tristar3.TurnHosts.host_FB_F
#print axioms Tristar3.TurnHosts.host_FB_B
#print axioms Tristar3.TurnHosts.host_FB_T
#print axioms Tristar3.TurnHosts.host_FT_F
#print axioms Tristar3.TurnHosts.host_FT_T
#print axioms Tristar3.TurnHosts.host_FT_B
#print axioms Tristar3.TurnHosts.host_BF_B
#print axioms Tristar3.TurnHosts.host_BF_F
#print axioms Tristar3.TurnHosts.host_BF_T
#print axioms Tristar3.TurnHosts.host_BT_B
#print axioms Tristar3.TurnHosts.host_BT_T
#print axioms Tristar3.TurnHosts.host_BT_F
#print axioms Tristar3.TurnHosts.host_TF_T
#print axioms Tristar3.TurnHosts.host_TF_F
#print axioms Tristar3.TurnHosts.host_TF_B
#print axioms Tristar3.TurnHosts.host_TB_T
#print axioms Tristar3.TurnHosts.host_TB_B
#print axioms Tristar3.TurnHosts.host_TB_F
#print axioms Tristar3.TurnHosts.eng_FB
#print axioms Tristar3.TurnHosts.eng_FT
#print axioms Tristar3.TurnHosts.eng_BF
#print axioms Tristar3.TurnHosts.eng_BT
#print axioms Tristar3.TurnHosts.eng_TF
#print axioms Tristar3.TurnHosts.eng_TB
