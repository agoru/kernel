module

prelude
public import CubeClosings
public import Exchanges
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
variable {Word : Type} (tri : Word → Word → Word → Word) (F : Word) (B : Word) (T : Word) (K : Word → Word → Prop) (pushM : ∀ (u v a c : Word), K u v → K (tri a u c) (tri a v c)) (pullM : ∀ (a b u v : Word), K (tri a u b) (tri a v b) → K u v) (sym : ∀ (a b : Word), K a b → K b a) (nest : ∀ (a b l d e : Word), K (tri (tri a b l) d e) (tri a (tri b l d) e)) (tsen : ∀ (a b l d e : Word), K (tri a (tri b l d) e) (tri a b (tri l d e))) (trans : ∀ (a b c : Word), K a b → K b c → K a c) (eBTF : K (tri B T (tri T T T)) (tri T T (tri T F T))) (eFTB : K (tri F T (tri T T T)) (tri T T (tri T B T))) (eTFB : K (tri T F (tri F F F)) (tri F F (tri F B F))) (eBFT : K (tri B F (tri F F F)) (tri F F (tri F T F))) (eTBF : K (tri T B (tri B B B)) (tri B B (tri B F B))) (eFBT : K (tri F B (tri B B B)) (tri B B (tri B T B)))
include tri F B T K pushM pullM sym nest tsen trans eBTF eFTB eTFB eBFT eTBF eFBT

theorem CubeClosings.atom_FBF :
    K (tri (tri F F F) (tri B B B) (tri F F F)) (tri T T (tri T T (tri T T (tri T T T)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _
  (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _)))))))))))))

theorem CubeClosings.atom_TBB :
    K (tri (tri T T T) (tri B B B) (tri B B B)) (tri T T (tri T T (tri T T (tri T T T)))) :=
  trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.atom_BTT :
    K (tri (tri B B B) (tri T T T) (tri T T T)) (tri B B (tri B B (tri B B (tri B B B)))) :=
  trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.lapx_FT (a : Word) (w : Word) :
    K (tri F T (tri T T (tri T T (tri T a w)))) (tri T T (tri T T (tri T T (tri F a w)))) :=
  @Tristar3.CubeClosings.lapx_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a w

theorem CubeClosings.lap_FT (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.CubeClosings.lap_FT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem CubeClosings.atom_BTB :
    K (tri (tri B B B) (tri T T T) (tri B B B)) (tri F F (tri F F (tri F F (tri F F F)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _
  (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _)))))))))))))

theorem CubeClosings.lap_BF (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri F F (tri F F (tri F F w))) :=
  @Tristar3.CubeClosings.lap_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem CubeClosings.atom_FBT :
    K (tri (tri F F F) (tri B B B) (tri T T T)) (tri B B (tri B B (tri B B (tri B B B)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _)))))))))

theorem CubeClosings.lapx_BT (a : Word) (w : Word) :
    K (tri B T (tri T T (tri T T (tri T a w)))) (tri T T (tri T T (tri T T (tri B a w)))) :=
  @Tristar3.CubeClosings.lapx_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a w

theorem CubeClosings.lapx_TB (a : Word) (w : Word) :
    K (tri T B (tri B B (tri B B (tri B a w)))) (tri B B (tri B B (tri B B (tri T a w)))) :=
  @Tristar3.CubeClosings.lapx_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a w

theorem CubeClosings.atom_BTF :
    K (tri (tri B B B) (tri T T T) (tri F F F)) (tri T T (tri T T (tri T T (tri T T T)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBTF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _)))))))))

theorem CubeClosings.lap_TB (w : Word) :
    K (tri T T (tri T T (tri T T w))) (tri B B (tri B B (tri B B w))) :=
  @Tristar3.CubeClosings.lap_TB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem CubeClosings.atom_TFT :
    K (tri (tri T T T) (tri F F F) (tri T T T)) (tri B B (tri B B (tri B B (tri B B B)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFBT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _
  (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _)))))))))))))

theorem CubeClosings.lapx_TF (a : Word) (w : Word) :
    K (tri T F (tri F F (tri F F (tri F a w)))) (tri F F (tri F F (tri F F (tri T a w)))) :=
  @Tristar3.CubeClosings.lapx_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a w

theorem CubeClosings.atom_BFF :
    K (tri (tri B B B) (tri F F F) (tri F F F)) (tri B B (tri B B (tri B B (tri B B B)))) :=
  trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.atom_BFT :
    K (tri (tri B B B) (tri F F F) (tri T T T)) (tri F F (tri F F (tri F F (tri F F F)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _)))))))))

theorem CubeClosings.lapx_BF (a : Word) (w : Word) :
    K (tri B F (tri F F (tri F F (tri F a w)))) (tri F F (tri F F (tri F F (tri B a w)))) :=
  @Tristar3.CubeClosings.lapx_BF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a w

theorem CubeClosings.lap_FB (w : Word) :
    K (tri F F (tri F F (tri F F w))) (tri B B (tri B B (tri B B w))) :=
  @Tristar3.CubeClosings.lap_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem CubeClosings.atom_TFF :
    K (tri (tri T T T) (tri F F F) (tri F F F)) (tri T T (tri T T (tri T T (tri T T T)))) :=
  trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.lap_TF (w : Word) :
    K (tri T T (tri T T (tri T T w))) (tri F F (tri F F (tri F F w))) :=
  @Tristar3.CubeClosings.lap_TF Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem CubeClosings.atom_FTB :
    K (tri (tri F F F) (tri T T T) (tri B B B)) (tri T T (tri T T (tri T T (tri T T T)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _)))))))))

theorem CubeClosings.atom_TTT :
    K (tri (tri T T T) (tri T T T) (tri T T T)) (tri T T (tri T T (tri T T (tri T T T)))) :=
    sym _ _ (Place.p020 pushM pullM sym nest tsen trans)

theorem CubeClosings.atom_BFB :
    K (tri (tri B B B) (tri F F F) (tri B B B)) (tri T T (tri T T (tri T T (tri T T T)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _
  (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _)))))))))))))

theorem CubeClosings.atom_FTT :
    K (tri (tri F F F) (tri T T T) (tri T T T)) (tri F F (tri F F (tri F F (tri F F F)))) :=
  trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.atom_FTF :
    K (tri (tri F F F) (tri T T T) (tri F F F)) (tri B B (tri B B (tri B B (tri B B B)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eFTB) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _
  (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _)))))))))))))

theorem CubeClosings.atom_TBT :
    K (tri (tri T T T) (tri B B B) (tri T T T)) (tri F F (tri F F (tri F F (tri F F F)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  have pf := @Core.pushF _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (tsen _ _ _ _ _))))) (trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (pf _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (gl _ _ _ _ _)))) _)) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eBFT) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _
  (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (pf _ _ (tsen _ _ _ _ _)))))))))))))

theorem CubeClosings.atom_TBF :
    K (tri (tri T T T) (tri B B B) (tri F F F)) (tri B B (tri B B (tri B B (tri B B B)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTBF) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _)))))))))

theorem CubeClosings.atom_TTF :
    K (tri (tri T T T) (tri T T T) (tri F F F)) (tri F F (tri F F (tri F F (tri F F F)))) :=
  trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFTB eBTF eFBT T) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.atom_BBF :
    K (tri (tri B B B) (tri B B B) (tri F F F)) (tri F F (tri F F (tri F F (tri F F F)))) :=
  trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.lapx_FB (a : Word) (w : Word) :
    K (tri F B (tri B B (tri B B (tri B a w)))) (tri B B (tri B B (tri B B (tri F a w)))) :=
  @Tristar3.CubeClosings.lapx_FB Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest a w

theorem CubeClosings.lap_BT (w : Word) :
    K (tri B B (tri B B (tri B B w))) (tri T T (tri T T (tri T T w))) :=
  @Tristar3.CubeClosings.lap_BT Word tri F B T K pushM (Tristar3.PreludeLines.pullF_of pushM pullM sym nest trans) (Tristar3.PreludeLines.pullB_of pushM pullM sym tsen trans) eBTF eFTB eTFB eBFT eTBF eFBT (Tristar3.PreludeLines.meet_of sym trans) nest w

theorem CubeClosings.atom_TTB :
    K (tri (tri T T T) (tri T T T) (tri B B B)) (tri B B (tri B B (tri B B (tri B B B)))) :=
  trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eBTF eFTB eBFT T) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.atom_FFB :
    K (tri (tri F F F) (tri F F F) (tri B B B)) (tri B B (tri B B (tri B B (tri B B B)))) :=
  trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eBFT eTFB eBTF F) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.atom_FFF :
    K (tri (tri F F F) (tri F F F) (tri F F F)) (tri F F (tri F F (tri F F (tri F F F)))) :=
    sym _ _ (Place.p020 pushM pullM sym nest tsen trans)

theorem CubeClosings.atom_FBB :
    K (tri (tri F F F) (tri B B B) (tri B B B)) (tri F F (tri F F (tri F F (tri F F F)))) :=
  trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.atom_BBB :
    K (tri (tri B B B) (tri B B B) (tri B B B)) (tri B B (tri B B (tri B B (tri B B B)))) :=
    sym _ _ (Place.p020 pushM pullM sym nest tsen trans)

theorem CubeClosings.atom_TFB :
    K (tri (tri T T T) (tri F F F) (tri B B B)) (tri F F (tri F F (tri F F (tri F F F)))) :=
  have gl := @Core.glue _ _ _ pushM pullM sym nest tsen trans
  trans _ _ _ (gl _ _ _ _ _) (trans _ _ _ (Core.pushF pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (trans _ _ _ (Core.pushB pushM pullM sym nest tsen trans _ _ (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (trans _ _ _ (sym _ _ (tsen _ _ _ _ _)) (trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (eTFB) (sym _ _ (tsen _ _ _ _ _)))) _) (sym _ _ (nest _ _ _ _ _)))))) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (Core.behind pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (gl _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eFBT eTBF eFTB B) (trans _ _ _ (sym _ _ (gl _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _)))))))))

theorem CubeClosings.atom_FFT :
    K (tri (tri F F F) (tri F F F) (tri T T T)) (tri T T (tri T T (tri T T (tri T T T)))) :=
  trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTFB eBFT eTBF F) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

theorem CubeClosings.atom_BBT :
    K (tri (tri B B B) (tri B B B) (tri T T T)) (tri T T (tri T T (tri T T (tri T T T)))) :=
  trans _ _ _ (Core.every pushM pullM sym nest tsen trans (trans _ _ _ (sym _ _ (sym _ _ (tsen _ _ _ _ _))) (trans _ _ _ (sym _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _))) (trans _ _ _ (Frame.lap6 pushM pullM sym nest tsen trans eTBF eFBT eTFB B) (trans _ _ _ (sym _ _ (Core.glue pushM pullM sym nest tsen trans _ _ _ _ _)) (sym _ _ (tsen _ _ _ _ _)))))) _) (trans _ _ _ (nest _ _ _ _ _) (trans _ _ _ (tsen _ _ _ _ _) (Core.pushF pushM pullM sym nest tsen trans _ _ (tsen _ _ _ _ _))))

end

end Restated
end Tristar3
