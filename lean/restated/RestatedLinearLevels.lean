module

prelude
public import Exchanges
public import LinearLevels
public import Parts

/-! Theorems over the twelve lines of the prelude. -/

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000

namespace Tristar3
namespace Restated

section
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem LinearLevels.lvl3_FB (w : Word) :
    K (tri (tri F F F) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri T T T) w)) :=
  @Tristar3.LinearLevels.lvl3_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl15_TF (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) :=
  @Tristar3.LinearLevels.lvl15_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl3_FT (w : Word) :
    K (tri (tri F F F) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri B B B) w)) :=
  @Tristar3.LinearLevels.lvl3_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl13_BF (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) :=
  @Tristar3.LinearLevels.lvl13_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl17_FB (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) w)) :=
  @Tristar3.LinearLevels.lvl17_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl11_BF (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) w)) :=
  @Tristar3.LinearLevels.lvl11_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.pass2_FTB (u : Word) (w : Word) :
    K (tri F F (tri T T (tri T u w))) (tri T T (tri T B (tri B u w))) :=
  @Tristar3.LinearLevels.pass2_FTB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u w

theorem LinearLevels.lvl7_TF (w : Word) :
    K (tri (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri B B (tri B B (tri B B B))) w)) :=
  @Tristar3.LinearLevels.lvl7_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl19_FB (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) :=
  @Tristar3.LinearLevels.lvl19_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl5_FT (w : Word) :
    K (tri (tri F F (tri F F F)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri B B (tri B B B)) w)) :=
  @Tristar3.LinearLevels.lvl5_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl5_TF (w : Word) :
    K (tri (tri T T (tri T T T)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri B B (tri B B B)) w)) :=
  @Tristar3.LinearLevels.lvl5_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl17_BF (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) w)) :=
  @Tristar3.LinearLevels.lvl17_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl5_BT (w : Word) :
    K (tri (tri B B (tri B B B)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) w)) (tri (tri T T (tri T T T)) (tri T T (tri T T T)) (tri (tri T T (tri T T T)) (tri F F (tri F F F)) w)) :=
  @Tristar3.LinearLevels.lvl5_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl15_TB (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) :=
  @Tristar3.LinearLevels.lvl15_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl21_BT (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) :=
  @Tristar3.LinearLevels.lvl21_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl21_TB (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) :=
  @Tristar3.LinearLevels.lvl21_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl11_TB (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) w)) :=
  @Tristar3.LinearLevels.lvl11_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl7_BT (w : Word) :
    K (tri (tri B B (tri B B (tri B B B))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri F F (tri F F (tri F F F))) w)) :=
  @Tristar3.LinearLevels.lvl7_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl9_TF (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) :=
  @Tristar3.LinearLevels.lvl9_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl15_BF (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) :=
  @Tristar3.LinearLevels.lvl15_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl5_BF (w : Word) :
    K (tri (tri B B (tri B B B)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) w)) (tri (tri F F (tri F F F)) (tri F F (tri F F F)) (tri (tri F F (tri F F F)) (tri T T (tri T T T)) w)) :=
  @Tristar3.LinearLevels.lvl5_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl19_FT (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) :=
  @Tristar3.LinearLevels.lvl19_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.pass2_BFT (u : Word) (w : Word) :
    K (tri B B (tri F F (tri F u w))) (tri F F (tri F T (tri T u w))) :=
  @Tristar3.LinearLevels.pass2_BFT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u w

theorem LinearLevels.lvl19_TF (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) :=
  @Tristar3.LinearLevels.lvl19_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl11_TF (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) w)) :=
  @Tristar3.LinearLevels.lvl11_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl15_FT (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) :=
  @Tristar3.LinearLevels.lvl15_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl17_TB (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) w)) :=
  @Tristar3.LinearLevels.lvl17_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl15_FB (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) :=
  @Tristar3.LinearLevels.lvl15_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl9_BT (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) :=
  @Tristar3.LinearLevels.lvl9_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl9_TB (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) :=
  @Tristar3.LinearLevels.lvl9_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl15_BT (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))) w)) :=
  @Tristar3.LinearLevels.lvl15_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl21_FB (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) :=
  @Tristar3.LinearLevels.lvl21_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl19_BT (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) :=
  @Tristar3.LinearLevels.lvl19_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.pass2_TBF (u : Word) (w : Word) :
    K (tri T T (tri B B (tri B u w))) (tri B B (tri B F (tri F u w))) :=
  @Tristar3.LinearLevels.pass2_TBF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u w

theorem LinearLevels.lvl3_TB (w : Word) :
    K (tri (tri T T T) (tri B B B) (tri (tri B B B) (tri B B B) w)) (tri (tri B B B) (tri B B B) (tri (tri B B B) (tri F F F) w)) :=
  @Tristar3.LinearLevels.lvl3_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.pass2_FBT (u : Word) (w : Word) :
    K (tri F F (tri B B (tri B u w))) (tri B B (tri B T (tri T u w))) :=
  @Tristar3.LinearLevels.pass2_FBT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u w

theorem LinearLevels.lvl11_BT (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri F F (tri F F (tri F F (tri F F (tri F F F))))) w)) :=
  @Tristar3.LinearLevels.lvl11_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl3_BT (w : Word) :
    K (tri (tri B B B) (tri T T T) (tri (tri T T T) (tri T T T) w)) (tri (tri T T T) (tri T T T) (tri (tri T T T) (tri F F F) w)) :=
  @Tristar3.LinearLevels.lvl3_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl3_TF (w : Word) :
    K (tri (tri T T T) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri B B B) w)) :=
  @Tristar3.LinearLevels.lvl3_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl17_TF (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) w)) :=
  @Tristar3.LinearLevels.lvl17_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl13_TB (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) :=
  @Tristar3.LinearLevels.lvl13_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl21_FT (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) :=
  @Tristar3.LinearLevels.lvl21_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl21_TF (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) w)) :=
  @Tristar3.LinearLevels.lvl21_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.pass2_BTF (u : Word) (w : Word) :
    K (tri B B (tri T T (tri T u w))) (tri T T (tri T F (tri F u w))) :=
  @Tristar3.LinearLevels.pass2_BTF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u w

theorem LinearLevels.lvl11_FB (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B B))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) w)) :=
  @Tristar3.LinearLevels.lvl11_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl9_FB (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri B B (tri B B (tri B B (tri B B B)))) (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) :=
  @Tristar3.LinearLevels.lvl9_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl17_FT (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) w)) :=
  @Tristar3.LinearLevels.lvl17_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl21_BF (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))))) w)) :=
  @Tristar3.LinearLevels.lvl21_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.pass2_TFB (u : Word) (w : Word) :
    K (tri T T (tri F F (tri F u w))) (tri F F (tri F B (tri B u w))) :=
  @Tristar3.LinearLevels.pass2_TFB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest u w

theorem LinearLevels.lvl5_TB (w : Word) :
    K (tri (tri T T (tri T T T)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri F F (tri F F F)) w)) :=
  @Tristar3.LinearLevels.lvl5_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl13_FT (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) :=
  @Tristar3.LinearLevels.lvl13_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl5_FB (w : Word) :
    K (tri (tri F F (tri F F F)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) w)) (tri (tri B B (tri B B B)) (tri B B (tri B B B)) (tri (tri B B (tri B B B)) (tri T T (tri T T T)) w)) :=
  @Tristar3.LinearLevels.lvl5_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl3_BF (w : Word) :
    K (tri (tri B B B) (tri F F F) (tri (tri F F F) (tri F F F) w)) (tri (tri F F F) (tri F F F) (tri (tri F F F) (tri T T T) w)) :=
  @Tristar3.LinearLevels.lvl3_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl19_BF (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) w)) :=
  @Tristar3.LinearLevels.lvl19_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl7_BF (w : Word) :
    K (tri (tri B B (tri B B (tri B B B))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) w)) (tri (tri F F (tri F F (tri F F F))) (tri F F (tri F F (tri F F F))) (tri (tri F F (tri F F (tri F F F))) (tri T T (tri T T (tri T T T))) w)) :=
  @Tristar3.LinearLevels.lvl7_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl9_BF (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B B)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) w)) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri F F (tri F F (tri F F (tri F F F)))) (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) :=
  @Tristar3.LinearLevels.lvl9_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl17_BT (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))))) w)) :=
  @Tristar3.LinearLevels.lvl17_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl7_FB (w : Word) :
    K (tri (tri F F (tri F F (tri F F F))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri T T (tri T T (tri T T T))) w)) :=
  @Tristar3.LinearLevels.lvl7_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl7_FT (w : Word) :
    K (tri (tri F F (tri F F (tri F F F))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) w)) (tri (tri T T (tri T T (tri T T T))) (tri T T (tri T T (tri T T T))) (tri (tri T T (tri T T (tri T T T))) (tri B B (tri B B (tri B B B))) w)) :=
  @Tristar3.LinearLevels.lvl7_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl9_FT (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F F)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) w)) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri T T (tri T T (tri T T (tri T T T)))) (tri (tri T T (tri T T (tri T T (tri T T T)))) (tri B B (tri B B (tri B B (tri B B B)))) w)) :=
  @Tristar3.LinearLevels.lvl9_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl11_FT (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F F))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T T))))) (tri B B (tri B B (tri B B (tri B B (tri B B B))))) w)) :=
  @Tristar3.LinearLevels.lvl11_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl19_TB (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B))))))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F))))))))) w)) :=
  @Tristar3.LinearLevels.lvl19_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl13_BT (w : Word) :
    K (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) :=
  @Tristar3.LinearLevels.lvl13_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl13_TF (w : Word) :
    K (tri (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) w)) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) :=
  @Tristar3.LinearLevels.lvl13_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl7_TB (w : Word) :
    K (tri (tri T T (tri T T (tri T T T))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) w)) (tri (tri B B (tri B B (tri B B B))) (tri B B (tri B B (tri B B B))) (tri (tri B B (tri B B (tri B B B))) (tri F F (tri F F (tri F F F))) w)) :=
  @Tristar3.LinearLevels.lvl7_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem LinearLevels.lvl13_FB (w : Word) :
    K (tri (tri F F (tri F F (tri F F (tri F F (tri F F (tri F F F)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) w)) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri (tri B B (tri B B (tri B B (tri B B (tri B B (tri B B B)))))) (tri T T (tri T T (tri T T (tri T T (tri T T (tri T T T)))))) w)) :=
  @Tristar3.LinearLevels.lvl13_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

end

end Restated
end Tristar3
