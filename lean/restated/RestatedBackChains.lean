module

prelude
public import BackChains
public import Exchanges
public import Parts

/-! Theorems over the twelve lines of the prelude. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Tristar3
namespace Restated

section
variable {Word : Type} {tri : Word → Word → Word → Word} {F : Word} {B : Word} {T : Word} {K : Word → Word → Prop} (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem BackChains.snoc2 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 p q))) (tri (tri x1 x2 (tri x3 x4 x5)) p q) :=
  @Tristar3.BackChains.snoc2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 p q

theorem BackChains.kRc1 :
    K (tri B (tri B B B) F) (tri B (tri T B B) B) :=
  @Tristar3.BackChains.kRc1 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.kM1 :
    K (tri T F (tri F F T)) (tri T (tri F F F) T) :=
  @Tristar3.BackChains.kM1 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.kRc3 :
    K (tri B F (tri F F (tri T T T))) (tri B B (tri B B (tri F F F))) :=
  @Tristar3.BackChains.kRc3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.kRb1 :
    K (tri T (tri T T T) B) (tri T (tri F T T) T) :=
  @Tristar3.BackChains.kRb1 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.kTB :
    K (tri T T (tri T T F)) (tri T B (tri T T T)) :=
  @Tristar3.BackChains.kTB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.kM2 :
    K (tri T F (tri T F T)) (tri T (tri F T F) T) :=
  @Tristar3.BackChains.kM2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.snoc3 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 p q)))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) p q) :=
  @Tristar3.BackChains.snoc3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 x6 x7 p q

theorem BackChains.mid1 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 z)) (tri y (tri x1 x2 x3) z) :=
  @Tristar3.BackChains.mid1 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 z

theorem BackChains.ccFB (w : Word) :
    K (tri F F (tri F B (tri B B w))) (tri T T (tri T F (tri F F w))) :=
  @Tristar3.BackChains.ccFB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem BackChains.kRc2 :
    K (tri B (tri B B (tri F F F)) (tri T B B)) (tri B (tri F F (tri T T T)) (tri B B B)) :=
  @Tristar3.BackChains.kRc2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.refl (u : Word) :
    K u u :=
  @Tristar3.BackChains.refl Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u

theorem BackChains.kFT1 :
    K (tri T B (tri B B T)) (tri T F (tri B B B)) :=
  @Tristar3.BackChains.kFT1 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.kBF :
    K (tri T B (tri F F F)) (tri T F (tri F F T)) :=
  @Tristar3.BackChains.kBF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.kR1 :
    K (tri T (tri T T T) F) (tri T (tri B T T) T) :=
  @Tristar3.BackChains.kR1 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.mid3 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 z)))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) z) :=
  @Tristar3.BackChains.mid3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 z

theorem BackChains.kR2 :
    K (tri T (tri T T (tri F F F)) (tri B T T)) (tri T (tri F F (tri B B B)) (tri T T T)) :=
  @Tristar3.BackChains.kR2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.kR3 :
    K (tri T F (tri F F (tri B B B))) (tri T T (tri T T (tri F F F))) :=
  @Tristar3.BackChains.kR3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.n23 (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  @Tristar3.BackChains.n23 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

theorem BackChains.mid2 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 z))) (tri y (tri x1 x2 (tri x3 x4 x5)) z) :=
  @Tristar3.BackChains.mid2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 z

theorem BackChains.kS7 :
    K (tri T T (tri T T (tri T T F))) (tri F F (tri F F (tri F F F))) :=
  @Tristar3.BackChains.kS7 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.kRb2 :
    K (tri T (tri T T (tri B B B)) (tri F T T)) (tri T (tri B B (tri F F F)) (tri T T T)) :=
  @Tristar3.BackChains.kRb2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.kFT2 :
    K (tri T B (tri B B F)) (tri T T (tri B B B)) :=
  @Tristar3.BackChains.kFT2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

theorem BackChains.ccTF (w : Word) :
    K (tri T T (tri T F (tri F F w))) (tri B B (tri B T (tri T T w))) :=
  @Tristar3.BackChains.ccTF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem BackChains.kRb3 :
    K (tri T B (tri B B (tri F F F))) (tri T T (tri T T (tri B B B))) :=
  @Tristar3.BackChains.kRb3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest

end

end Restated
end Tristar3
