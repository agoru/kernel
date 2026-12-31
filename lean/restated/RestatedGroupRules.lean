module

prelude
public import Exchanges
public import GroupRules
public import Parts
public import Rules
public import TiePlaces
public import TieRoots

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

theorem GroupRules.ccBF (w : Word) :
    K (tri B B (tri B F (tri F F w))) (tri T T (tri T B (tri B B w))) :=
  @Tristar3.GroupRules.ccBF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem GroupRules.mid4 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (x8 : Word) (x9 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 (tri x8 x9 z))))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 x8 x9)))) z) :=
  @Tristar3.GroupRules.mid4 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 x8 x9 z

theorem GroupRules.snoc2 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 p q))) (tri (tri x1 x2 (tri x3 x4 x5)) p q) :=
  @Tristar3.GroupRules.snoc2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 p q

theorem GroupRules.ccTF (w : Word) :
    K (tri T T (tri T F (tri F F w))) (tri B B (tri B T (tri T T w))) :=
  @Tristar3.GroupRules.ccTF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem GroupRules.lapF (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.GroupRules.lapF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem GroupRules.lapTF (w : Word) :
    K (tri T T (tri T T (tri T T w))) (tri F F (tri F F (tri F F w))) :=
  @Tristar3.GroupRules.lapTF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem GroupRules.far7 :
    K (tri T T (tri T T (tri T T T))) (tri F F (tri F B (tri F F F))) :=
    Root.B7_F3TF3 pushM pullM sym nest tsen trans eFTB eFBT eBTF eBFT

theorem GroupRules.glue (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri (tri a b c) d e) (tri a b (tri c d e)) :=
  @Tristar3.GroupRules.glue Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

theorem GroupRules.ccTB (w : Word) :
    K (tri T T (tri T B (tri B B w))) (tri F F (tri F T (tri T T w))) :=
  @Tristar3.GroupRules.ccTB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem GroupRules.n23 (a : Word) (b : Word) (c : Word) (d : Word) (e : Word) :
    K (tri a (tri b c d) e) (tri a b (tri c d e)) :=
  @Tristar3.GroupRules.n23 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a b c d e

theorem GroupRules.mid2 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 z))) (tri y (tri x1 x2 (tri x3 x4 x5)) z) :=
  @Tristar3.GroupRules.mid2 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 z

theorem GroupRules.mid3 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 (tri x4 x5 (tri x6 x7 z)))) (tri y (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) z) :=
  @Tristar3.GroupRules.mid3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 x4 x5 x6 x7 z

theorem GroupRules.snoc1 (x1 : Word) (x2 : Word) (x3 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 p q)) (tri (tri x1 x2 x3) p q) :=
  @Tristar3.GroupRules.snoc1 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 p q

theorem GroupRules.refl (u : Word) :
    K u u :=
  @Tristar3.GroupRules.refl Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u

theorem GroupRules.mid1 (y : Word) (x1 : Word) (x2 : Word) (x3 : Word) (z : Word) :
    K (tri y x1 (tri x2 x3 z)) (tri y (tri x1 x2 x3) z) :=
  @Tristar3.GroupRules.mid1 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest y x1 x2 x3 z

theorem GroupRules.snoc3 (x1 : Word) (x2 : Word) (x3 : Word) (x4 : Word) (x5 : Word) (x6 : Word) (x7 : Word) (p : Word) (q : Word) :
    K (tri x1 x2 (tri x3 x4 (tri x5 x6 (tri x7 p q)))) (tri (tri x1 x2 (tri x3 x4 (tri x5 x6 x7))) p q) :=
  @Tristar3.GroupRules.snoc3 Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest x1 x2 x3 x4 x5 x6 x7 p q

end

end Restated
end Tristar3
